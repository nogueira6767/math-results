import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Log-concavity of q-Catalan coefficients: the parts checked in Lean

`IsQCatalan n C` says that the power series `C` satisfies
`C * ∏_{j=2}^n (1 - X^j) = ∏_{j=2}^n (1 - X^(n+j))`,
which is the usual formula `C_n(q) = ∏_{j=2}^n (1-q^(n+j))/(1-q^j)` for MacMahon's q-Catalan
number with the denominators cleared. It determines `C` uniquely.

Checked here:
* `cutoff_lower_bound`: for every `n ≥ 72` log-concavity FAILS at `k = 71`, so no cut-off `t < 71`
  works in Conjecture 4.2 of Chen, Wang and Wang.
* `logConcave_small`: for `21 ≤ n ≤ 26` log-concavity HOLDS at every `72 ≤ k ≤ n(n-1)/2`.
* `logConcave_of_midpoint`: the last algebraic step of the reduction lemma (Lemma 5 of the paper).
* `exists_isQCatalan`: a series `C` as above exists for every `n`.

NOT checked here: log-concavity for `n > 26`. That is the main theorem. It is proved in the
paper with integral estimates, interval arithmetic and exact computation up to `n = 2000`.
-/

open PowerSeries Finset

namespace QCatalan

/-- `C` is the q-Catalan number `C_n(q)`, as a power series with integer coefficients. -/
def IsQCatalan (n : ℕ) (C : ℤ⟦X⟧) : Prop :=
  C * ∏ j ∈ Icc 2 n, (1 - (X : ℤ⟦X⟧) ^ j) = ∏ j ∈ Icc 2 n, (1 - (X : ℤ⟦X⟧) ^ (n + j))

/-- Such a `C` exists, so the statements below are not empty. -/
theorem exists_isQCatalan (n : ℕ) : ∃ C, IsQCatalan n C := by
  have hu : IsUnit (∏ j ∈ Icc 2 n, (1 - (X : ℤ⟦X⟧) ^ j)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_prod]
    rw [Finset.prod_eq_one]
    · exact isUnit_one
    · intro j hj
      have : j ≠ 0 := by simp only [mem_Icc] at hj; omega
      simp [this]
  obtain ⟨u, hu⟩ := hu
  exact ⟨(∏ j ∈ Icc 2 n, (1 - (X : ℤ⟦X⟧) ^ (n + j))) * ↑u⁻¹, by
    rw [IsQCatalan, ← hu, mul_assoc, Units.inv_mul, mul_one]⟩

/-! ### Computing with initial segments of coefficients -/

/-- `l` lists the first coefficients of `f`. -/
def Rep (l : List ℤ) (f : ℤ⟦X⟧) : Prop := ∀ k, k < l.length → l.getD k 0 = coeff k f

/-- divide by `1 - X^j`; `acc` holds the output so far, reversed -/
def divGo (j : ℕ) : List ℤ → List ℤ → List ℤ
  | [], acc => acc.reverse
  | g :: gs, acc => divGo j gs ((g + acc.getD (j - 1) 0) :: acc)

def divStep (j : ℕ) (g : List ℤ) : List ℤ := divGo j g []

/-- multiply by `1 - X^j` -/
def mulStep (j : ℕ) (g : List ℤ) : List ℤ :=
  List.zipWith (· - ·) g (List.replicate j 0 ++ g)

theorem gD {l : List ℤ} {k : ℕ} (h : k < l.length) : l.getD k 0 = l[k] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem gD0 {l : List ℤ} {k : ℕ} (h : l.length ≤ k) : l.getD k 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem coeff_mul_one_sub (f : ℤ⟦X⟧) (j k : ℕ) :
    coeff k (f * (1 - X ^ j)) = coeff k f - if j ≤ k then coeff (k - j) f else 0 := by
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']

theorem divGo_spec (j : ℕ) (hj : 1 ≤ j) (h : ℤ⟦X⟧) :
    ∀ (gs acc : List ℤ),
      (∀ i, i < acc.length → acc.getD i 0 = coeff (acc.length - 1 - i) h) →
      (∀ i, i < gs.length → gs.getD i 0 = coeff (acc.length + i) (h * (1 - X ^ j))) →
      (divGo j gs acc).length = acc.length + gs.length ∧ Rep (divGo j gs acc) h := by
  intro gs
  induction gs with
  | nil =>
    intro acc ha _
    refine ⟨by simp [divGo], ?_⟩
    intro k hk
    simp only [divGo, List.length_reverse] at hk ⊢
    have h1 := ha (acc.length - 1 - k) (by omega)
    rw [show acc.length - 1 - (acc.length - 1 - k) = k by omega] at h1
    rw [← h1, gD (by simpa using hk),
      gD (by omega), List.getElem_reverse]
  | cons g gs ih =>
    intro acc ha hg
    have h0 := hg 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero, coeff_mul_one_sub] at h0
    have hnew : g + acc.getD (j - 1) 0 = coeff acc.length h := by
      by_cases hle : j ≤ acc.length
      · rw [ite_eq_left hle] at h0
        rw [ha (j - 1) (by omega), show acc.length - 1 - (j - 1) = acc.length - j by omega, h0]
        ring
      · rw [ite_eq_right hle] at h0
        rw [gD0 (by omega), h0]
        ring
    have := ih ((g + acc.getD (j - 1) 0) :: acc) ?_ ?_
    · refine ⟨?_, this.2⟩
      rw [divGo, this.1]; simp; omega
    · intro i hi
      cases i with
      | zero => simpa using hnew
      | succ i =>
        simp only [List.length_cons] at hi ⊢
        rw [List.getD_cons_succ, ha i (by omega)]
        exact congrArg (fun m => coeff m h) (by omega)
    · intro i hi
      have := hg (i + 1) (by simpa using hi)
      rw [List.getD_cons_succ] at this
      rw [this, List.length_cons]
      exact congrArg (fun m => coeff m (h * (1 - X ^ j))) (by omega)

theorem divStep_spec {j : ℕ} (hj : 1 ≤ j) {g : List ℤ} {h : ℤ⟦X⟧}
    (hg : Rep g (h * (1 - X ^ j))) :
    (divStep j g).length = g.length ∧ Rep (divStep j g) h := by
  have := divGo_spec j hj h g [] (by simp) (by intro i hi; simpa using hg i hi)
  simpa [divStep] using this

theorem mulStep_spec {j : ℕ} {g : List ℤ} {f : ℤ⟦X⟧} (hg : Rep g f) :
    (mulStep j g).length = g.length ∧ Rep (mulStep j g) (f * (1 - X ^ j)) := by
  have hl : (mulStep j g).length = g.length := by simp [mulStep]
  refine ⟨hl, ?_⟩
  intro k hk
  rw [hl] at hk
  rw [coeff_mul_one_sub, ← hg k hk, gD (by omega)]
  simp only [mulStep, List.getElem_zipWith]
  rw [gD hk]
  congr 1
  by_cases hle : j ≤ k
  · rw [ite_eq_left hle, ← hg (k - j) (by omega), List.getElem_append_right (by simpa using hle),
      gD (by omega)]
    simp
  · rw [ite_eq_right hle, List.getElem_append_left (by simpa using hle)]
    simp

/-- the list `[1, 0, 0, …]` of length `L` -/
def oneList (L : ℕ) : List ℤ := 1 :: List.replicate (L - 1) 0

theorem oneList_length {L : ℕ} (h : 1 ≤ L) : (oneList L).length = L := by
  simp [oneList]; omega

theorem oneList_spec (L : ℕ) : Rep (oneList L) (1 : ℤ⟦X⟧) := by
  intro k hk
  cases k with
  | zero => simp [oneList]
  | succ k =>
    simp only [oneList, List.length_cons, List.length_replicate] at hk
    rw [coeff_one, ite_eq_right (by omega), oneList, List.getD_cons_succ,
      gD (by simp; omega)]
    simp

/-- divide by `(1-X^2)(1-X^3)⋯(1-X^(m+1))` -/
def divAll : ℕ → List ℤ → List ℤ
  | 0, g => g
  | m + 1, g => divAll m (divStep (m + 2) g)

theorem prod_Icc_two_succ (F : ℕ → ℤ⟦X⟧) (m : ℕ) :
    ∏ j ∈ Icc 2 (m + 2), F j = (∏ j ∈ Icc 2 (m + 1), F j) * F (m + 2) :=
  Finset.prod_Icc_succ_top (by omega) _

theorem divAll_spec (m : ℕ) : ∀ (g : List ℤ) (h : ℤ⟦X⟧),
    Rep g (h * ∏ j ∈ Icc 2 (m + 1), (1 - (X : ℤ⟦X⟧) ^ j)) →
    (divAll m g).length = g.length ∧ Rep (divAll m g) h := by
  induction m with
  | zero => intro g h hg; refine ⟨rfl, ?_⟩; show Rep g h; simpa using hg
  | succ m ih =>
    intro g h hg
    rw [prod_Icc_two_succ, ← mul_assoc] at hg
    have h1 := divStep_spec (by omega) hg
    have h2 := ih _ _ h1.2
    exact ⟨h2.1.trans h1.1, h2.2⟩

/-- multiply by `(1-X^(n+2))⋯(1-X^(n+m+1))` -/
def mulAll (n : ℕ) : ℕ → List ℤ → List ℤ
  | 0, g => g
  | m + 1, g => mulStep (n + (m + 2)) (mulAll n m g)

theorem mulAll_spec (n m : ℕ) (g : List ℤ) (f : ℤ⟦X⟧) (hg : Rep g f) :
    (mulAll n m g).length = g.length ∧
      Rep (mulAll n m g) (f * ∏ j ∈ Icc 2 (m + 1), (1 - (X : ℤ⟦X⟧) ^ (n + j))) := by
  induction m with
  | zero => refine ⟨rfl, ?_⟩; show Rep g _; simpa using hg
  | succ m ih =>
    rw [prod_Icc_two_succ (fun j => 1 - (X : ℤ⟦X⟧) ^ (n + j)), ← mul_assoc]
    have h1 := mulStep_spec (j := n + (m + 2)) ih.2
    exact ⟨h1.1.trans ih.1, h1.2⟩

/-- the first `L` coefficients of `C_{m+1}(q)` -/
def cat (m L : ℕ) : List ℤ := divAll m (mulAll (m + 1) m (oneList L))

theorem cat_spec {m L : ℕ} (hL : 1 ≤ L) {C : ℤ⟦X⟧} (hC : IsQCatalan (m + 1) C) :
    (cat m L).length = L ∧ Rep (cat m L) C := by
  have h1 := mulAll_spec (m + 1) m _ _ (oneList_spec L)
  rw [one_mul, ← hC] at h1
  have h2 := divAll_spec m _ _ h1.2
  refine ⟨?_, h2.2⟩
  rw [cat, h2.1, h1.1]
  simp [oneList]; omega

attribute [irreducible] divAll mulAll cat oneList

/-! ### Failure at `k = 71` for every `n ≥ 72` -/

theorem coeff_mul_prod_high (f : ℤ⟦X⟧) (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ)
    (hs : ∀ j ∈ s, k < e j) :
    coeff k (f * ∏ j ∈ s, (1 - (X : ℤ⟦X⟧) ^ e j)) = coeff k f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm (1 - _) _, ← mul_assoc, coeff_mul_one_sub,
      ite_eq_right (by have := hs a (by simp); omega), sub_zero]
    exact ih fun j hj => hs j (by simp [hj])

theorem prod_split (F : ℕ → ℤ⟦X⟧) {a n : ℕ} (h2 : 1 ≤ a) (h : a ≤ n) :
    ∏ j ∈ Icc 2 n, F j = (∏ j ∈ Icc 2 a, F j) * ∏ j ∈ Icc (a + 1) n, F j := by
  rw [← Finset.prod_union]
  · congr 1; ext j; simp only [mem_union, mem_Icc]; omega
  · rw [Finset.disjoint_left]; intro j; simp only [mem_Icc]; omega

theorem low_rep_aux {n : ℕ} (hn : 72 ≤ n) {C : ℤ⟦X⟧} (hC : IsQCatalan n C) :
    Rep (oneList 73) (C * ∏ j ∈ Icc 2 72, (1 - (X : ℤ⟦X⟧) ^ j)) := by
  intro k hk
  have hk' : k < 73 := by rwa [oneList_length (by omega)] at hk
  rw [oneList_spec 73 k hk]
  have hsplit := prod_split (fun j => 1 - (X : ℤ⟦X⟧) ^ j) (a := 72) (by norm_num) hn
  have h1 := congrArg (coeff k) hC
  rw [hsplit, ← mul_assoc,
    coeff_mul_prod_high _ (Icc (72 + 1) n) (fun j => j) k
      (by intro j hj; simp only [mem_Icc] at hj; omega)] at h1
  have h2 := coeff_mul_prod_high 1 (Icc 2 n) (fun j => n + j) k
    (by intro j hj; simp only [mem_Icc] at hj; omega)
  rw [one_mul] at h2
  rw [h2] at h1
  exact h1.symm

theorem low_rep {n : ℕ} (hn : 72 ≤ n) {C : ℤ⟦X⟧} (hC : IsQCatalan n C) :
    Rep (divAll 71 (oneList 73)) C := by
  have key : Rep (oneList 73) (C * ∏ j ∈ Icc 2 72, (1 - (X : ℤ⟦X⟧) ^ j)) := by
    exact low_rep_aux hn hC
  exact (divAll_spec 71 _ _ key).2

/-- **The cut-off cannot be below 71.** For every `n ≥ 72` the coefficients of `C_n(q)` satisfy
`a_71 ^ 2 < a_70 * a_72`. -/
theorem cutoff_lower_bound {n : ℕ} (hn : 72 ≤ n) {C : ℤ⟦X⟧} (hC : IsQCatalan n C) :
    coeff 71 C ^ 2 < coeff 70 C * coeff 72 C := by
  have h := low_rep hn hC
  have hl : (divAll 71 (oneList 73)).length = 73 := by decide +kernel
  rw [← h 70 (by omega), ← h 71 (by omega), ← h 72 (by omega)]
  decide +kernel

/-! ### Log-concavity for `21 ≤ n ≤ 26` -/

/-- checks `b^2 ≥ a c` along consecutive entries -/
def lcCheck : List ℤ → Bool
  | a :: b :: c :: l => decide (a * c ≤ b * b) && lcCheck (b :: c :: l)
  | _ => true

theorem lcCheck_spec : ∀ (l : List ℤ), lcCheck l = true → ∀ i, i + 2 < l.length →
    l.getD i 0 * l.getD (i + 2) 0 ≤ l.getD (i + 1) 0 * l.getD (i + 1) 0
  | a :: b :: c :: l, h, i, hi => by
    simp only [lcCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := lcCheck_spec (b :: c :: l) h.2 i (by simpa using hi)
      simpa [List.getD_cons_succ] using this
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | [_, _], _, i, hi => by simp at hi

theorem logConcave_of_check {m L : ℕ} (hL : 1 ≤ L) {C : ℤ⟦X⟧} (hC : IsQCatalan (m + 1) C)
    (hc : lcCheck ((cat m L).drop 71) = true) {k : ℕ} (hk : 72 ≤ k) (hk2 : k + 1 < L) :
    coeff (k - 1) C * coeff (k + 1) C ≤ coeff k C ^ 2 := by
  obtain ⟨hl, hr⟩ := cat_spec hL hC
  have h := lcCheck_spec _ hc (k - 72) (by rw [List.length_drop, hl]; omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h
  simp only [← List.getD_eq_getElem?_getD] at h
  rw [show 71 + (k - 72) = k - 1 by omega, show 71 + (k - 72 + 2) = k + 1 by omega,
    show 71 + (k - 72 + 1) = k by omega, hr _ (by omega), hr _ (by omega), hr _ (by omega)] at h
  rw [sq]; exact h

theorem check21 : lcCheck ((cat 20 212).drop 71) = true := by decide +kernel
theorem check22 : lcCheck ((cat 21 233).drop 71) = true := by decide +kernel
theorem check23 : lcCheck ((cat 22 255).drop 71) = true := by decide +kernel
theorem check24 : lcCheck ((cat 23 278).drop 71) = true := by decide +kernel
theorem check25 : lcCheck ((cat 24 302).drop 71) = true := by decide +kernel
theorem check26 : lcCheck ((cat 25 327).drop 71) = true := by decide +kernel

/-- For `21 ≤ n ≤ 26`, `a_(k-1) a_(k+1) ≤ a_k ^ 2` whenever `72 ≤ k ≤ n(n-1)/2`. By the symmetry
`a_k = a_(n(n-1)-k)` (not formalised here) this is the whole range `72 ≤ k ≤ n(n-1) - 72`. -/
theorem logConcave_small {n : ℕ} (h1 : 21 ≤ n) (h2 : n ≤ 26) {C : ℤ⟦X⟧} (hC : IsQCatalan n C)
    {k : ℕ} (hk : 72 ≤ k) (hk2 : k ≤ n * (n - 1) / 2) :
    coeff (k - 1) C * coeff (k + 1) C ≤ coeff k C ^ 2 := by
  interval_cases n
  · exact logConcave_of_check (m := 20) (L := 212) (by norm_num) hC check21 hk (by norm_num at hk2; omega)
  · exact logConcave_of_check (m := 21) (L := 233) (by norm_num) hC check22 hk (by norm_num at hk2; omega)
  · exact logConcave_of_check (m := 22) (L := 255) (by norm_num) hC check23 hk (by norm_num at hk2; omega)
  · exact logConcave_of_check (m := 23) (L := 278) (by norm_num) hC check24 hk (by norm_num at hk2; omega)
  · exact logConcave_of_check (m := 24) (L := 302) (by norm_num) hC check25 hk (by norm_num at hk2; omega)
  · exact logConcave_of_check (m := 25) (L := 327) (by norm_num) hC check26 hk (by norm_num at hk2; omega)

/-! ### The algebraic step of the reduction lemma (Lemma 5 of the paper) -/

/-- If the tilted coefficients `p_j = a_j x^j` satisfy `2 p_k > p_(k-1) + p_(k+1)`, then
`a_k^2 > a_(k-1) a_(k+1)`. It is stated over any ordered field, so it covers the real `x = e^(-s)` of the paper. -/
theorem logConcave_of_midpoint {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c x : K) (k : ℕ) (hx : 0 < x) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a * x ^ k + c * x ^ (k + 2) < 2 * (b * x ^ (k + 1))) : a * c < b ^ 2 := by
  have hxk : 0 < x ^ k := pow_pos hx k
  have h1 : a + c * x ^ 2 < 2 * (b * x) := by
    have : x ^ k * (a + c * x ^ 2) < x ^ k * (2 * (b * x)) := by
      calc _ = a * x ^ k + c * x ^ (k + 2) := by ring
        _ < _ := h
        _ = _ := by ring
    exact lt_of_mul_lt_mul_left this hxk.le
  have h0 : 0 ≤ a + c * x ^ 2 := by positivity
  have h2 : 4 * (a * c * x ^ 2) ≤ (a + c * x ^ 2) ^ 2 := by nlinarith [sq_nonneg (a - c * x ^ 2)]
  have h3 : (a + c * x ^ 2) ^ 2 < (2 * (b * x)) ^ 2 := by nlinarith
  have h4 : a * c * x ^ 2 < b ^ 2 * x ^ 2 := by nlinarith
  exact lt_of_mul_lt_mul_right h4 (by positivity)

end QCatalan

#print axioms QCatalan.exists_isQCatalan
#print axioms QCatalan.cutoff_lower_bound
#print axioms QCatalan.logConcave_small
#print axioms QCatalan.logConcave_of_midpoint
