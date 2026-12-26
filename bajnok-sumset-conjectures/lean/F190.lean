import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log

/-!
# Conjecture F.190 is false (infinite family)

Source: B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, arXiv:1705.07444v2,
Section F.4.3 (printed page 324), Conjecture F.190:
"For all positive integers `n` and `m ≤ n`, we have `dim(Z_n, m) = ⌊log₂ m⌋`."
Here `A` is dissociated if `0 ∉ ⋃_{h ≥ 1} h±^ A`, `dim A` is the largest size of a dissociated
subset of `A`, and `dim(G,m)` is the least `dim A` over `m`-subsets `A` of `G`.

COVERS: for every `k ≥ 4`, `n = 2^k+1` and `m ∈ {2^k-2, 2^k-1}`: every `m`-subset of `Z_n`
contains a dissociated `k`-subset, so `dim(Z_n,m) ≥ k`, while `⌊log₂ m⌋ = k-1`.
The case `k = 4` is `n = 17`, `m = 14, 15`. Hence the conjecture is false.

DOES NOT COVER: the exact value of `dim(Z_n,m)` (only `≥ k`), or minimality of `n = 17`.
The proof uses the class of the unit 7.
-/

open Finset

namespace F190

/-- `A` is dissociated: no signed sum `Σ λ_a a` with `λ_a ∈ {-1,0,1}`, not all zero on `A`,
vanishes. -/
def Dissociated {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ l : G → ℤ, (∀ a ∈ A, l a = -1 ∨ l a = 0 ∨ l a = 1) → ∑ a ∈ A, l a • a = 0 → ∀ a ∈ A, l a = 0

/-- `dim A = max { |B| : B ⊆ A, B dissociated }`. -/
noncomputable def dim {G : Type*} [AddCommGroup G] (A : Finset G) : ℕ :=
  sSup {c | ∃ B ⊆ A, Dissociated B ∧ c = B.card}

/-- `dim(G,m) = min { dim A : A ⊆ G, |A| = m }`. -/
noncomputable def dimMin (G : Type*) [AddCommGroup G] (m : ℕ) : ℕ :=
  sInf {c | ∃ A : Finset G, A.card = m ∧ c = dim A}

/-- Conjecture F.190. -/
def Conjecture_F190 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → m ≤ n → dimMin (ZMod n) m = Nat.log 2 m

theorem card_le_dim {G : Type*} [AddCommGroup G] {A B : Finset G} (h : B ⊆ A)
    (hB : Dissociated B) : B.card ≤ dim A :=
  le_csSup ⟨A.card, by rintro c ⟨C, hC, -, rfl⟩; exact Finset.card_le_card hC⟩ ⟨B, h, hB, rfl⟩

/-- Signed binary sums: size bound. -/
theorem abs_sum_lt (c : ℕ → ℤ) (hc : ∀ i, |c i| ≤ 1) (k : ℕ) :
    |∑ i ∈ range k, c i * 2 ^ i| < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := abs_add_le (∑ i ∈ range k, c i * 2 ^ i) (c k * 2 ^ k)
    have h2 : |c k * 2 ^ k| ≤ 2 ^ k := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k)]
      nlinarith [hc k, (by positivity : (0 : ℤ) < 2 ^ k)]
    linarith

/-- Signed binary sums: uniqueness. -/
theorem sum_eq_zero (k : ℕ) : ∀ c : ℕ → ℤ, (∀ i, |c i| ≤ 1) →
    ∑ i ∈ range k, c i * 2 ^ i = 0 → ∀ i < k, c i = 0 := by
  induction k with
  | zero => intro c _ _ i hi; omega
  | succ k ih =>
    intro c hc h
    rw [Finset.sum_range_succ'] at h
    have e : ∑ i ∈ range k, c (i + 1) * 2 ^ (i + 1) = 2 * ∑ i ∈ range k, c (i + 1) * 2 ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h
    have h0 := abs_le.1 (hc 0)
    simp only [pow_zero, mul_one] at h
    have c0 : c 0 = 0 := by omega
    have := ih (fun i => c (i + 1)) (fun i => hc _) (by omega)
    rintro (_ | i) hi
    · exact c0
    · exact this i (by omega)

/-- The same uniqueness modulo `2^k+1`, after scaling by a unit `u`. -/
theorem zmod_unique (k u : ℕ) (hu : Nat.Coprime u (2 ^ k + 1)) (c : ℕ → ℤ) (hc : ∀ i, |c i| ≤ 1)
    (h : ∑ i ∈ range k, (c i : ZMod (2 ^ k + 1)) * (u * 2 ^ i) = 0) : ∀ i < k, c i = 0 := by
  apply sum_eq_zero k c hc
  have h1 : ((u * ∑ i ∈ range k, c i * 2 ^ i : ℤ) : ZMod (2 ^ k + 1)) = 0 := by
    rw [← h]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 : ((2 ^ k + 1 : ℕ) : ℤ) ∣ ∑ i ∈ range k, c i * 2 ^ i :=
    IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.2 hu.symm) h1
  apply Int.eq_zero_of_abs_lt_dvd h2
  have := abs_sum_lt c hc k
  push_cast; linarith

/-- One choice of sign from each pair `±u 2^i`, `i < k`, is a dissociated `k`-set in
`Z_{2^k+1}`. -/
theorem class_dissociated (k u : ℕ) (hu : Nat.Coprime u (2 ^ k + 1)) (e : ℕ → ℤ)
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    let F : ℕ → ZMod (2 ^ k + 1) := fun i => (e i : ZMod (2 ^ k + 1)) * (u * 2 ^ i)
    Dissociated ((range k).image F) ∧ ((range k).image F).card = k := by
  intro F
  have hinj : Set.InjOn F (range k : Set ℕ) := by
    intro i hi j hj hij
    by_contra hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    let c : ℕ → ℤ := fun t => if t = i then e i else if t = j then - e j else 0
    have hc : ∀ t, |c t| ≤ 1 := by
      intro t
      simp only [c]
      split_ifs
      · rcases he i with h | h <;> simp [h]
      · rcases he j with h | h <;> simp [h]
      · simp
    have hs : ∑ t ∈ range k, (c t : ZMod (2 ^ k + 1)) * (u * 2 ^ t) = 0 := by
      rw [Finset.sum_eq_add i j hne]
      · simp only [c, ite_true, ite_eq_right (Ne.symm hne)]
        have : F i = F j := hij
        simp only [F] at this
        push_cast
        rw [this]; ring
      · intro t _ ht; simp [c, ht.1, ht.2]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
      · intro h; exact absurd (Finset.mem_range.2 hj) h
    have := zmod_unique k u hu c hc hs i hi
    simp only [c, ite_true] at this
    rcases he i with h | h <;> omega
  refine ⟨?_, by rw [Finset.card_image_of_injOn hinj, Finset.card_range]⟩
  intro l hl hsum a ha
  rw [Finset.sum_image hinj] at hsum
  let c : ℕ → ℤ := fun t => if t < k then l (F t) * e t else 0
  have hc : ∀ t, |c t| ≤ 1 := by
    intro t
    simp only [c]
    split_ifs with ht
    · have := hl (F t) (Finset.mem_image_of_mem F (Finset.mem_range.2 ht))
      rcases this with h | h | h <;> rcases he t with h' | h' <;> simp [h, h']
    · simp
  have hs : ∑ t ∈ range k, (c t : ZMod (2 ^ k + 1)) * (u * 2 ^ t) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [c, ite_eq_left (Finset.mem_range.1 ht), F, zsmul_eq_mul]
    push_cast; ring
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  have hi' := Finset.mem_range.1 hi
  have := zmod_unique k u hu c hc hs i hi'
  simp only [c, ite_eq_left hi'] at this
  rcases he i with h | h <;> rw [h] at this <;> omega

/-- If `A` meets every pair `±u 2^i`, `i < k`, it contains a dissociated `k`-set. -/
theorem exists_of_meets (k u : ℕ) (hu : Nat.Coprime u (2 ^ k + 1))
    (A : Finset (ZMod (2 ^ k + 1)))
    (h : ∀ i < k, (u * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A ∨ -(u * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A) :
    ∃ B ⊆ A, Dissociated B ∧ B.card = k := by
  classical
  let e : ℕ → ℤ := fun i => if (u * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A then 1 else -1
  have he : ∀ i, e i = 1 ∨ e i = -1 := by intro i; simp only [e]; split_ifs <;> simp
  obtain ⟨h1, h2⟩ := class_dissociated k u hu e he
  refine ⟨_, ?_, h1, h2⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  simp only [e]
  split_ifs with h'
  · simpa using h'
  · simpa using (h i (Finset.mem_range.1 hi)).resolve_left h'

/-- 7 never divides `2^k+1`. -/
theorem coprime_seven (k : ℕ) : Nat.Coprime 7 (2 ^ k + 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd (by norm_num)]
  have h : 2 ^ k % 7 = 1 ∨ 2 ^ k % 7 = 2 ∨ 2 ^ k % 7 = 4 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  omega

/-- The classes `{±2^i}` and `{±7·2^i}` (`i < k`) in `Z_{2^k+1}` are disjoint for `k ≥ 4`. -/
theorem classes_disjoint (k : ℕ) (hk : 4 ≤ k) (i j : ℕ) (hi : i < k) (hj : j < k) :
    (2 ^ i : ZMod (2 ^ k + 1)) ≠ 7 * 2 ^ j ∧ (2 ^ i : ZMod (2 ^ k + 1)) ≠ -(7 * 2 ^ j) := by
  have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hodd : (2 ^ k) % 2 = 0 := by
    rw [← Nat.even_iff]; exact (Nat.even_pow.2 ⟨by norm_num, by omega⟩)
  have cop : ∀ t, IsCoprime ((2 ^ k + 1 : ℕ) : ℤ) ((2 : ℤ) ^ t) := by
    intro t
    have : Nat.Coprime (2 ^ k + 1) (2 ^ t) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    exact_mod_cast Nat.isCoprime_iff_coprime.2 this
  -- `e = 1` or `-1`
  have main : ∀ e : ℤ, (e = 1 ∨ e = -1) →
      ¬ ((2 ^ k + 1 : ℕ) : ℤ) ∣ (2 : ℤ) ^ i - e * (7 * 2 ^ j) := by
    intro e he hdvd
    rcases le_or_gt j i with hij | hij
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
      have h1 : ((2 ^ k + 1 : ℕ) : ℤ) ∣ 2 ^ t - e * 7 :=
        (cop j).dvd_of_dvd_mul_left (by convert hdvd using 1; ring)
      have h2 : 2 * 2 ^ t ≤ 2 ^ k := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : 2 ^ t ≠ 7 := by
        intro h
        rcases t with _ | t
        · simp at h
        · rw [pow_succ] at h; omega
      have h3 : 0 < 2 ^ t := by positivity
      have h0 := Int.eq_zero_of_abs_lt_dvd h1 (by
        push_cast
        have h2' : (2 : ℤ) * 2 ^ t ≤ 2 ^ k := by exact_mod_cast h2
        have h16' : (2 : ℤ) ^ 4 ≤ 2 ^ k := by exact_mod_cast h16
        have h3' : (0 : ℤ) < 2 ^ t := by positivity
        rw [abs_lt]; rcases he with rfl | rfl <;> constructor <;> linarith)
      rcases he with rfl | rfl
      · apply h7; have : (2 : ℤ) ^ t = 7 := by linarith
        exact_mod_cast this
      · have h3' : (0 : ℤ) < 2 ^ t := by positivity
        linarith
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      have h1 : ((2 ^ k + 1 : ℕ) : ℤ) ∣ 1 - e * (7 * 2 ^ t) :=
        (cop i).dvd_of_dvd_mul_left (by convert hdvd using 1; ring)
      have h3 : 0 < 2 ^ t := by positivity
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt (show t < k by omega)
      obtain ⟨c, hc⟩ := h1
      push_cast at hc
      have h16' : (2 : ℤ) ^ 4 ≤ 2 ^ k := by exact_mod_cast h16
      have hx : (0 : ℤ) < 2 ^ t := by positivity
      have key : ∀ d : ℤ, d * ((2 : ℤ) ^ k + 1) = 7 * 2 ^ t - 1 ∨
          d * ((2 : ℤ) ^ k + 1) = 7 * 2 ^ t + 1 → False := by
        intro d hd
        have dpos : 0 < d := by
          by_contra hneg
          have : d * ((2 : ℤ) ^ k + 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
          omega
        have hb : d * ((2 : ℤ) ^ k + 1) ≤ 7 * 2 ^ t + 1 := by rcases hd with h | h <;> linarith
        rcases r with _ | _ | r
        · have e2 : (2 : ℤ) ^ k = 2 * 2 ^ t := by rw [hr]; ring
          rw [e2] at hd hb h16'
          have : d < 4 := by by_contra h4; push Not at h4; nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℤ) ≤ 2 * 2 ^ t + 1)]
          interval_cases d <;> omega
        · have e2 : (2 : ℤ) ^ k = 4 * 2 ^ t := by rw [hr]; ring
          rw [e2] at hd hb h16'
          have : d < 2 := by by_contra h4; push Not at h4; nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℤ) ≤ 4 * 2 ^ t + 1)]
          interval_cases d <;> omega
        · have e2 : (8 : ℤ) * 2 ^ t ≤ 2 ^ k := by
            have : (2 : ℤ) ^ (t + 3) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            rw [pow_add] at this; linarith
          nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ d by omega)
            (by positivity : (0 : ℤ) ≤ 2 ^ k + 1)]
      rcases he with rfl | rfl
      · exact key (-c) (Or.inl (by linarith))
      · exact key c (Or.inr (by linarith))
  constructor
  · intro h
    apply main 1 (Or.inl rfl)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h]; ring
  · intro h
    apply main (-1) (Or.inr rfl)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [h]; ring

/-- Main theorem: for `k ≥ 4`, every subset of `Z_{2^k+1}` missing at most three elements
contains a dissociated `k`-subset. -/
theorem exists_dissociated (k : ℕ) (hk : 4 ≤ k) (A : Finset (ZMod (2 ^ k + 1)))
    (hA : 2 ^ k - 2 ≤ A.card) : ∃ B ⊆ A, Dissociated B ∧ B.card = k := by
  classical
  by_contra hno
  have h1 : ¬ ∀ i < k, ((1 : ℕ) * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A ∨
      -((1 : ℕ) * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A :=
    fun h => hno (exists_of_meets k 1 (Nat.coprime_one_left _) A h)
  have h7 : ¬ ∀ i < k, ((7 : ℕ) * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A ∨
      -((7 : ℕ) * 2 ^ i : ZMod (2 ^ k + 1)) ∈ A :=
    fun h => hno (exists_of_meets k 7 (coprime_seven k) A h)
  push Not at h1 h7
  obtain ⟨i, hi, hi1, hi2⟩ := h1
  obtain ⟨j, hj, hj1, hj2⟩ := h7
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hi1 hi2 hj1 hj2
  obtain ⟨d1, d2⟩ := classes_disjoint k hk i j hi hj
  -- nonzero elements differ from their negatives, `2^k+1` being odd
  have ne_neg : ∀ u t : ℕ, Nat.Coprime u (2 ^ k + 1) → t < k →
      (u * 2 ^ t : ZMod (2 ^ k + 1)) ≠ -(u * 2 ^ t) := by
    intro u t hu ht h
    have h2 : ((u * 2 ^ (t + 1) : ℕ) : ZMod (2 ^ k + 1)) = 0 := by
      push_cast; rw [pow_succ]; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have h3 := Nat.Coprime.dvd_of_dvd_mul_left hu.symm h2
    have := Nat.le_of_dvd (by positivity) h3
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show t + 1 ≤ k by omega)
    omega
  have n1 := ne_neg 1 i (Nat.coprime_one_left _) hi
  have n7 := ne_neg 7 j (coprime_seven k) hj
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at n1 n7
  have hsub : ({2 ^ i, -2 ^ i, 7 * 2 ^ j, -(7 * 2 ^ j)} : Finset (ZMod (2 ^ k + 1))) ⊆ Aᶜ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_compl]
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hc : ({2 ^ i, -2 ^ i, 7 * 2 ^ j, -(7 * 2 ^ j)} : Finset (ZMod (2 ^ k + 1))).card = 4 := by
    have d3 : -(2 ^ i : ZMod (2 ^ k + 1)) ≠ 7 * 2 ^ j := fun h => d2 (by rw [← h, neg_neg])
    have d4 : -(2 ^ i : ZMod (2 ^ k + 1)) ≠ -(7 * 2 ^ j) := fun h => d1 (neg_injective h)
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n1, d1, d2⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨d3, d4⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact n7), Finset.card_singleton]
  have := Finset.card_le_card hsub
  rw [hc, Finset.card_compl, ZMod.card] at this
  omega

theorem dimMin_ge (k m : ℕ) (hk : 4 ≤ k) (hm : 2 ^ k - 2 ≤ m) (hm' : m ≤ 2 ^ k + 1) :
    k ≤ dimMin (ZMod (2 ^ k + 1)) m := by
  refine le_csInf ?_ ?_
  · obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (ZMod (2 ^ k + 1)))) (n := m)
      (by rw [Finset.card_univ, ZMod.card]; exact hm')
    exact ⟨_, A, hA, rfl⟩
  · rintro c ⟨A, hA, rfl⟩
    obtain ⟨B, hB, hd, hcard⟩ := exists_dissociated k hk A (by omega)
    exact hcard.symm.le.trans (card_le_dim hB hd)

theorem log_eq (k m : ℕ) (hk : 4 ≤ k) (hm : 2 ^ k - 2 ≤ m) (hm' : m ≤ 2 ^ k - 1) :
    Nat.log 2 m = k - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.add_sub_cancel]
  rw [pow_succ] at hm hm'
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

/-- The infinite family of failures. -/
theorem family (k m : ℕ) (hk : 4 ≤ k) (hm : m = 2 ^ k - 2 ∨ m = 2 ^ k - 1) :
    Nat.log 2 m < dimMin (ZMod (2 ^ k + 1)) m := by
  have h0 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h1 := dimMin_ge k m hk (by omega) (by omega)
  have h2 := log_eq k m hk (by omega) (by omega)
  omega

/-- `Z_17`: every subset with 14 or more elements contains a dissociated 4-subset. -/
theorem zmod17 (A : Finset (ZMod 17)) (hA : 14 ≤ A.card) :
    ∃ B ⊆ A, Dissociated B ∧ B.card = 4 :=
  exists_dissociated 4 le_rfl A hA

theorem zmod17_14 : Nat.log 2 14 = 3 ∧ 4 ≤ dimMin (ZMod 17) 14 :=
  ⟨log_eq 4 14 le_rfl (by norm_num) (by norm_num),
    dimMin_ge 4 14 le_rfl (by norm_num) (by norm_num)⟩

theorem zmod17_15 : Nat.log 2 15 = 3 ∧ 4 ≤ dimMin (ZMod 17) 15 :=
  ⟨log_eq 4 15 le_rfl (by norm_num) (by norm_num),
    dimMin_ge 4 15 le_rfl (by norm_num) (by norm_num)⟩

theorem not_conjecture_F190 : ¬ Conjecture_F190 := by
  intro h
  have h1 := h 17 14 (by norm_num) (by norm_num) (by norm_num)
  have h2 := zmod17_14
  omega

end F190

#print axioms F190.exists_dissociated
#print axioms F190.family
#print axioms F190.zmod17_14
#print axioms F190.zmod17_15
#print axioms F190.not_conjecture_F190
