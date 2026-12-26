import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Conjecture D.38 (Matzke) is false

Source: B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, arXiv:1705.07444v2,
Section D.2.2 (printed page 189), Conjecture D.38:
"With the notations introduced above, we have `ρ±(Z_n, m, [0,s]) = u±(n, m, [0,s])`."

Here `ρ±(G,m,[0,s]) = min { |[0,s]± A| : A ⊆ G, |A| = m }`,
`D₁(n) = {d ∣ n : v(n) ≥ v(d⌈m/d⌉)}`, `D₂(n) = {d ∣ n : v(n) < v(d⌈m/d⌉)}`, with `v` the 2-adic
valuation (the book: "the highest power of 2 that is a divisor"; the comparisons are the same), and `u±(n,m,[0,s])` is the minimum of `f_d(m,s)` (`d ∈ D₁`) and `f_d(m+d,s)` (`d ∈ D₂`),
where `f_d(m,s) = (s⌈m/d⌉-s+1)d`. The book introduces the formula for `s ≥ 2`, `m ≥ 2`, so the
conjecture is stated below with these hypotheses (refuting it refutes the unrestricted wording).

COVERS (no extra hypotheses):
* `signedSums_A_ncard`: for `A = {0,1,11,21}` in `Z_22`, `|[0,2]± A| = 8`;
* `u_eq_nine`: `u±(22,4,[0,2]) = 9`;
* `not_conjecture_D38`: the conjecture is false;
* `family`: for every `s ≥ 1` and prime `p > 4s`, `ρ±(Z_{2p},4,[0,s]) ≤ 4s < 4s+1 = u±(2p,4,[0,s])`.

DOES NOT COVER: the corrected formula (see `D38Formula.lean`), the minimality of `n = 22`, or exact values
of `ρ±` (only the upper bounds `≤ 8`, `≤ 4s`; `D38Formula.lean` has the exact values).
-/

open Finset
open scoped Pointwise

namespace D38

/-- `[0,s]± A = { Σ_{a ∈ A} λ_a a : λ_a ∈ ℤ, Σ |λ_a| ≤ s }` (book, Notations). -/
def signedSums {G : Type*} [AddCommGroup G] (s : ℕ) (A : Finset G) : Set G :=
  {x | ∃ l : G → ℤ, ∑ a ∈ A, |l a| ≤ (s : ℤ) ∧ x = ∑ a ∈ A, l a • a}

/-- `ρ±(Z_n, m, [0,s]) = min { |[0,s]± A| : A ⊆ Z_n, |A| = m }`. -/
noncomputable def rho (n m s : ℕ) : ℕ :=
  sInf {c | ∃ A : Finset (ZMod n), A.card = m ∧ c = (signedSums s A).ncard}

/-- `v(k)`: the exponent of the highest power of 2 dividing `k`. -/
noncomputable def v (k : ℕ) : ℕ := multiplicity 2 k

/-- `cdiv m d = ⌈m/d⌉` (see `cdiv_eq`). -/
def cdiv (m d : ℕ) : ℕ := (m + d - 1) / d

/-- `f_d(m,s) = (s ⌈m/d⌉ - s + 1) d`. -/
def f (d m s : ℕ) : ℕ := (s * (cdiv m d) - s + 1) * d

/-- `D₁(n) = { d ∣ n : v(n) ≥ v(d⌈m/d⌉) }`. -/
noncomputable def D1 (n m : ℕ) : Finset ℕ := n.divisors.filter fun d => v (d * (cdiv m d)) ≤ v n

/-- `D₂(n) = { d ∣ n : v(n) < v(d⌈m/d⌉) }`. -/
noncomputable def D2 (n m : ℕ) : Finset ℕ := n.divisors.filter fun d => v n < v (d * (cdiv m d))

/-- `u±(n,m,[0,s])`: the minimum of `f_d(m,s)` over `D₁` and of `f_d(m+d,s)` over `D₂`. -/
noncomputable def u (n m s : ℕ) : ℕ :=
  sInf {c | (∃ d ∈ D1 n m, c = f d m s) ∨ (∃ d ∈ D2 n m, c = f d (m + d) s)}

/-- Conjecture D.38. -/
def Conjecture_D38 : Prop :=
  ∀ n m s : ℕ, 0 < n → 2 ≤ m → 2 ≤ s → m ≤ n → rho n m s = u n m s

/-- `[0,s]± A` is the `s`-fold sumset of `A ∪ -A ∪ {0}`. -/
theorem signedSums_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (s : ℕ) :
    signedSums s A = ((s • (A ∪ -A ∪ {0}) : Finset G) : Set G) := by
  induction s with
  | zero =>
    ext x
    simp only [signedSums, Set.mem_ofPred_eq, zero_nsmul, Finset.mem_coe, Finset.mem_zero]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine Finset.sum_eq_zero fun a ha => ?_
      have h1 : |l a| ≤ ∑ a ∈ A, |l a| :=
        Finset.single_le_sum (f := fun a => |l a|) (fun i _ => abs_nonneg _) ha
      have : l a = 0 := abs_eq_zero.1 (le_antisymm (by push_cast at hl; linarith) (abs_nonneg _))
      simp [this]
    · rintro rfl
      exact ⟨0, by simp⟩
  | succ s ih =>
    ext x
    rw [succ_nsmul, Finset.mem_coe, Finset.mem_add]
    -- adding `e` times the basis vector at `a`
    have key : ∀ (l : G → ℤ) (e : ℤ), ∀ a ∈ A,
        (∑ b ∈ A, (l b + if b = a then e else 0) • b = ∑ b ∈ A, l b • b + e • a) ∧
        (∑ b ∈ A, |l b + if b = a then e else 0| = ∑ b ∈ A, |l b| + (|l a + e| - |l a|)) := by
      intro l e a ha
      constructor
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
        simp [ha]
      · rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase A (fun b => |l b|) ha]
        have : ∑ b ∈ A.erase a, |l b + if b = a then e else 0| = ∑ b ∈ A.erase a, |l b| :=
          Finset.sum_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
        rw [this]; simp; ring
    constructor
    · rintro ⟨l, hl, rfl⟩
      by_cases h0 : ∀ a ∈ A, l a = 0
      · refine ⟨0, ?_, 0, by simp, ?_⟩
        · rw [← Finset.mem_coe, ← ih]; exact ⟨0, by simp⟩
        · rw [Finset.sum_eq_zero fun a ha => by simp [h0 a ha]]; simp
      · push Not at h0
        obtain ⟨a, ha, hne⟩ := h0
        push_cast at hl
        rcases lt_or_gt_of_ne hne with h | h
        · obtain ⟨k1, k2⟩ := key l 1 a ha
          refine ⟨∑ b ∈ A, (l b + if b = a then 1 else 0) • b, ?_, -a, by simp [ha], ?_⟩
          · rw [← Finset.mem_coe, ← ih]
            refine ⟨_, ?_, rfl⟩
            rw [k2, abs_of_neg h, abs_of_nonpos (by omega : l a + 1 ≤ 0)]; linarith
          · rw [k1]; simp
        · obtain ⟨k1, k2⟩ := key l (-1) a ha
          refine ⟨∑ b ∈ A, (l b + if b = a then -1 else 0) • b, ?_, a, by simp [ha], ?_⟩
          · rw [← Finset.mem_coe, ← ih]
            refine ⟨_, ?_, rfl⟩
            rw [k2, abs_of_pos h, abs_of_nonneg (by omega : 0 ≤ l a + -1)]; linarith
          · rw [k1]; simp
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [← Finset.mem_coe, ← ih] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      simp only [Finset.mem_union, Finset.mem_neg', Finset.mem_singleton] at hz
      rcases hz with (hz | hz) | hz
      · obtain ⟨k1, k2⟩ := key l 1 z hz
        refine ⟨_, ?_, by rw [k1]; simp⟩
        rw [k2]; push_cast
        have := abs_add_le (l z) 1
        rw [abs_one] at this; linarith
      · obtain ⟨k1, k2⟩ := key l (-1) (-z) hz
        refine ⟨_, ?_, by rw [k1]; simp⟩
        rw [k2]; push_cast
        have := abs_add_le (l (-z)) (-1)
        rw [abs_neg, abs_one] at this; linarith
      · exact ⟨l, by push_cast; linarith, by simp [hz]⟩

/-- The counterexample set. -/
def A : Finset (ZMod 22) := {0, 1, 11, 21}

theorem A_card : A.card = 4 := by decide

theorem signedSums_A :
    signedSums 2 A = (({0, 1, 2, 10, 11, 12, 20, 21} : Finset (ZMod 22)) : Set (ZMod 22)) := by
  rw [signedSums_eq, two_nsmul]
  have : (A ∪ -A ∪ {0} + (A ∪ -A ∪ {0}) : Finset (ZMod 22)) = {0, 1, 2, 10, 11, 12, 20, 21} := by
    decide +kernel
  rw [this]

theorem signedSums_A_ncard : (signedSums 2 A).ncard = 8 := by
  rw [signedSums_A, Set.ncard_coe_finset]; decide

theorem v_eq {k e : ℕ} (h : 2 ^ e ∣ k) (h' : ¬ 2 ^ (e + 1) ∣ k) : v k = e :=
  multiplicity_eq_of_dvd_of_not_dvd h h'
theorem v22 : v 22 = 1 := v_eq (by norm_num) (by norm_num)
theorem v11 : v 11 = 0 := v_eq (by norm_num) (by norm_num)
theorem v4 : v 4 = 2 := v_eq (by norm_num) (by norm_num)

/-- `cdiv` is the ceiling of the rational quotient. -/
theorem cdiv_eq (m d : ℕ) (hd : 0 < d) : cdiv m d = ⌈(m / d : ℚ)⌉₊ := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  apply eq_of_forall_ge_iff
  intro c
  rw [Nat.ceil_le, div_le_iff₀ hd', cdiv, Nat.div_le_iff_le_mul_add_pred hd]
  constructor
  · intro h; have : m ≤ c * d := by rw [mul_comm]; omega
    exact_mod_cast this
  · intro h; have : m ≤ c * d := by exact_mod_cast h
    rw [mul_comm] at this; omega

/-- The conjectured formula gives 9: `D₁ = {11,22}` contributes `11, 22` and
`D₂ = {1,2}` contributes `9, 10`. -/
theorem u_eq_nine : u 22 4 2 = 9 := by
  have hd : (22 : ℕ).divisors = {1, 2, 11, 22} := by decide
  have c1 : cdiv 4 1 = 4 := by decide
  have c2 : cdiv 4 2 = 2 := by decide
  have c3 : cdiv 4 11 = 1 := by decide
  have c4 : cdiv 4 22 = 1 := by decide
  have h1 : D1 22 4 = {11, 22} := by
    ext d
    simp only [D1, hd, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all [v22, v4]
    · rintro (rfl | rfl) <;> simp [c3, c4, v22, v11]
  have h2 : D2 22 4 = {1, 2} := by
    ext d
    simp only [D2, hd, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all [v22, v11]
    · rintro (rfl | rfl) <;> simp [c1, c2, v22, v4]
  have : {c | (∃ d ∈ D1 22 4, c = f d 4 2) ∨ (∃ d ∈ D2 22 4, c = f d (4 + d) 2)}
      = {11, 22, 9, 10} := by
    have e1 : f 11 4 2 = 11 := by decide
    have e2 : f 22 4 2 = 22 := by decide
    have e3 : f 1 (4 + 1) 2 = 9 := by decide
    have e4 : f 2 (4 + 2) 2 = 10 := by decide
    ext c
    simp [h1, h2, e1, e2, e3, e4, or_assoc]
  rw [u, this]
  apply le_antisymm
  · exact Nat.sInf_le (by simp)
  · refine le_csInf ⟨9, by simp⟩ ?_
    rintro b (rfl | rfl | rfl | rfl) <;> norm_num

theorem rho_le_eight : rho 22 4 2 ≤ 8 :=
  Nat.sInf_le ⟨A, A_card, signedSums_A_ncard.symm⟩

theorem not_conjecture_D38 : ¬ Conjecture_D38 := by
  intro h
  have := h 22 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rho_le_eight
  rw [this, u_eq_nine] at h8
  omega

/-! ### The family `n = 2p`, `m = 4`, `4s < p` -/

/-- `u±(2p,4,[0,s]) = 4s+1` for every prime `p > 4s`, `s ≥ 1`. -/
theorem u_family (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (h : 4 * s < p) :
    u (2 * p) 4 s = 4 * s + 1 := by
  have hodd : ¬ 2 ∣ p := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2; omega
  have hd : ∀ d, d ∈ (2 * p).divisors ↔ d = 1 ∨ d = 2 ∨ d = p ∨ d = 2 * p := by
    intro d
    rw [Nat.mem_divisors]
    constructor
    · rintro ⟨hd, -⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      rcases (Nat.dvd_prime Nat.prime_two).1 ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).1 hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨?_, by omega⟩ <;> simp
  have c1 : cdiv 4 1 = 4 := by decide
  have c2 : cdiv 4 2 = 2 := by decide
  have c3 : cdiv 4 p = 1 := by
    rw [cdiv, Nat.div_eq_iff (by omega)]; omega
  have c4 : cdiv 4 (2 * p) = 1 := by
    rw [cdiv, Nat.div_eq_iff (by omega)]; omega
  have vp : v p = 0 := v_eq (by simp) (by simpa using hodd)
  have v2p : v (2 * p) = 1 := v_eq (by simp) (by
    rintro ⟨c, hc⟩; exact hodd ⟨c, by omega⟩)
  have e1 : f 1 (4 + 1) s = 4 * s + 1 := by
    have : cdiv (4 + 1) 1 = 5 := by decide
    rw [f, this]; omega
  have e2 : f 2 (4 + 2) s = 4 * s + 2 := by
    have : cdiv (4 + 2) 2 = 3 := by decide
    rw [f, this]; omega
  have e3 : f p 4 s = p := by rw [f, c3]; simp
  have e4 : f (2 * p) 4 s = 2 * p := by rw [f, c4]; simp
  rw [u]
  apply le_antisymm
  · refine Nat.sInf_le (Or.inr ⟨1, ?_, e1.symm⟩)
    rw [D2, Finset.mem_filter, hd]
    exact ⟨Or.inl rfl, by rw [c1, v2p, one_mul, v4]; norm_num⟩
  · refine le_csInf ⟨_, Or.inr ⟨1, ?_, e1.symm⟩⟩ ?_
    · rw [D2, Finset.mem_filter, hd]
      exact ⟨Or.inl rfl, by rw [c1, v2p, one_mul, v4]; norm_num⟩
    · rintro b (⟨d, hd1, rfl⟩ | ⟨d, hd2, rfl⟩)
      · rw [D1, Finset.mem_filter, hd] at hd1
        obtain ⟨rfl | rfl | rfl | rfl, h'⟩ := hd1
        · rw [c1, v2p, one_mul, v4] at h'; omega
        · rw [c2, v2p, show 2 * 2 = 4 from rfl, v4] at h'; omega
        · omega
        · omega
      · rw [D2, Finset.mem_filter, hd] at hd2
        obtain ⟨rfl | rfl | rfl | rfl, h'⟩ := hd2
        · omega
        · omega
        · rw [c3, v2p, mul_one, vp] at h'; omega
        · rw [c4, v2p, mul_one, v2p] at h'; omega

/-- `|[0,s]± {0,1,p,-1}| ≤ 4s` in `Z_{2p}`; hence `ρ±(Z_{2p},4,[0,s]) ≤ 4s`
(any `p ≥ 2`, `s ≥ 1`). -/
theorem rho_family (p s : ℕ) (hp : 2 ≤ p) (hs : 1 ≤ s) : rho (2 * p) 4 s ≤ 4 * s := by
  have hz : ∀ k : ℤ, 0 < k → k < 2 * p → (k : ZMod (2 * p)) ≠ 0 := by
    intro k h0 h1 h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd h0 h
    push_cast at this; omega
  have n1 : (0 : ZMod (2 * p)) ≠ 1 := fun h =>
    hz 1 (by norm_num) (by omega) (by push_cast; exact h.symm)
  have n2 : (0 : ZMod (2 * p)) ≠ p := fun h => hz p (by omega) (by omega) (by push_cast; exact h.symm)
  have n3 : (0 : ZMod (2 * p)) ≠ -1 := fun h =>
    hz 1 (by norm_num) (by omega) (by push_cast; linear_combination h)
  have n4 : (1 : ZMod (2 * p)) ≠ p := fun h =>
    hz (p - 1) (by omega) (by omega) (by push_cast; linear_combination -h)
  have n5 : (1 : ZMod (2 * p)) ≠ -1 := fun h =>
    hz 2 (by norm_num) (by omega) (by push_cast; linear_combination h)
  have n6 : (p : ZMod (2 * p)) ≠ -1 := fun h =>
    hz (p + 1) (by omega) (by omega) (by push_cast; linear_combination h)
  let B : Finset (ZMod (2 * p)) := {0, 1, (p : ZMod (2 * p)), -1}
  have hB : B.card = 4 := by
    simp only [B]
    rw [Finset.card_insert_of_notMem (by simp [n1, n2, n3]),
      Finset.card_insert_of_notMem (by simp [n4, n5]),
      Finset.card_insert_of_notMem (by simp [n6]), Finset.card_singleton]
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : ZMod (2 * p) → M),
      ∑ a ∈ B, g a = g 0 + (g 1 + (g p + g (-1))) := by
    intro M _ g
    simp only [B]
    rw [Finset.sum_insert (by simp [n1, n2, n3]), Finset.sum_insert (by simp [n4, n5]),
      Finset.sum_insert (by simp [n6]), Finset.sum_singleton]
  let T : Finset (ZMod (2 * p)) := (Finset.Icc (-(s : ℤ)) s).image (fun j : ℤ => (j : ZMod (2 * p)))
    ∪ (Finset.Icc (-(s : ℤ) + 1) (s - 1)).image (fun j : ℤ => (p + j : ZMod (2 * p)))
  have hT : T.card ≤ 4 * s := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_
    rw [Int.card_Icc, Int.card_Icc]; omega
  have hsub : signedSums s B ⊆ (T : Set (ZMod (2 * p))) := by
    rintro x ⟨l, hl, rfl⟩
    rw [hsum] at hl ⊢
    have a0 := abs_nonneg (l 0)
    have a1 := abs_le.1 (le_refl |l 1|)
    have a2 := abs_le.1 (le_refl |l (-1)|)
    have pp : (2 : ZMod (2 * p)) * p = 0 := by
      have := ZMod.natCast_self (2 * p); push_cast at this; exact this
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases Int.even_or_odd' (l p) with ⟨c, hc | hc⟩
    · left
      refine ⟨l 1 - l (-1), ?_, ?_⟩
      · have := abs_nonneg (l p)
        rw [Finset.mem_Icc]; omega
      · simp only [hc, zsmul_eq_mul]; push_cast; linear_combination (-c : ZMod (2 * p)) * pp
    · right
      refine ⟨l 1 - l (-1), ?_, ?_⟩
      · have : 1 ≤ |l p| := Int.one_le_abs (by omega)
        rw [Finset.mem_Icc]; omega
      · simp only [hc, zsmul_eq_mul]; push_cast; linear_combination (-c : ZMod (2 * p)) * pp
  calc rho (2 * p) 4 s ≤ (signedSums s B).ncard := Nat.sInf_le ⟨B, hB, rfl⟩
    _ ≤ (T : Set (ZMod (2 * p))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
    _ ≤ 4 * s := by rw [Set.ncard_coe_finset]; exact hT

/-- Conjecture D.38 fails for `n = 2p`, `m = 4`, for every prime `p > 4s`. -/
theorem family (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (h : 4 * s < p) :
    rho (2 * p) 4 s < u (2 * p) 4 s := by
  have := rho_family p s hp.two_le hs
  rw [u_family p s hp hs h]; omega

end D38

#print axioms D38.signedSums_A_ncard
#print axioms D38.u_eq_nine
#print axioms D38.not_conjecture_D38
#print axioms D38.family
