import QC.Uniq
import QC.Alg

/-! # Expansion of the whole product near the centre -/

open Finset

namespace QCat

/-- mean -/
noncomputable def Kf (m : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range m,
  (((j + 2 : ℕ) : ℝ) * c1 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) * c1 ((m + 3 + j : ℕ) * s))
/-- half the variance -/
noncomputable def Xf (m : ℕ) (s : ℝ) : ℝ := (1 / 2) * ∑ j ∈ range m,
  (((j + 2 : ℕ) : ℝ) ^ 2 * c2 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) ^ 2 * c2 ((m + 3 + j : ℕ) * s))

/-- the normalised generating function on the circle of radius `e^{-s}` -/
noncomputable def gf (m : ℕ) (s : ℝ) (t : ℝ) : ℂ :=
  Polynomial.aeval (((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) (P m) *
    Complex.exp (-(Kf m s * t : ℝ) * Complex.I) / ((Polynomial.aeval (Real.exp (-s)) (P m) : ℝ) : ℂ)

lemma aeval_F {R : Type*} [CommRing R] (z : R) (a r : ℕ) :
    Polynomial.aeval z (F a r) = ∏ j ∈ range r, (1 - z ^ (a + (j + 1))) := by
  rw [F, map_prod]; exact prod_congr rfl fun j _ => by simp

lemma aeval_P_mul {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    Polynomial.aeval z (P m) * ∏ j ∈ range m, (1 - z ^ (j + 2)) = ∏ j ∈ range m, (1 - z ^ (m + 3 + j)) := by
  have h := congrArg (Polynomial.aeval z) (P_mul m)
  rw [map_mul, aeval_F, aeval_F] at h
  convert h using 1
  · congr 1; exact prod_congr rfl fun j _ => by rw [show 1 + (j + 1) = j + 2 by omega]
  · exact prod_congr rfl fun j _ => by rw [show m + 2 + (j + 1) = m + 3 + j by omega]

lemma one_sub_exp_pos {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : k ≠ 0) : 0 < 1 - Real.exp (-s) ^ k := by
  have := pow_lt_one₀ (Real.exp_pos (-s)).le (exp_neg_lt hs) hk
  linarith

lemma P_exp_pos (m : ℕ) {s : ℝ} (hs : 0 < s) : 0 < Polynomial.aeval (Real.exp (-s)) (P m) := by
  have h := aeval_P_mul (Real.exp (-s)) m
  have h1 : 0 < ∏ j ∈ range m, (1 - Real.exp (-s) ^ (j + 2)) := prod_pos fun j _ => one_sub_exp_pos hs (by omega)
  have h2 : 0 < ∏ j ∈ range m, (1 - Real.exp (-s) ^ (m + 3 + j)) := prod_pos fun j _ => one_sub_exp_pos hs (by omega)
  rw [← h] at h2
  exact (pos_iff_pos_of_mul_pos h2).2 h1

lemma zpow_eq (s t : ℝ) (k : ℕ) : (((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) ^ k =
    Complex.exp (-((k * s : ℝ) : ℂ) + (k * t : ℝ) * Complex.I) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma xpow_eq (s : ℝ) (k : ℕ) : Real.exp (-s) ^ k = Real.exp (-(k * s)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- multiply all factors together -/
lemma gf_prod {m : ℕ} {s t : ℝ} (hs : 0 < s) {q : ℂ} (hq : q ≠ 0) {e : ℕ → ℂ}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m + 2 → 1 - Complex.exp (-((k * s : ℝ) : ℂ) + (k * t : ℝ) * Complex.I) =
      ((1 - Real.exp (-(k * s)) : ℝ) : ℂ) * q * Complex.exp (e k)) :
    gf m s t = Complex.exp (∑ j ∈ range m, (e (m + 3 + j) - e (j + 2)) - (Kf m s * t : ℝ) * Complex.I) := by
  set z := ((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I) with hz
  have h1 := aeval_P_mul z m
  have h2 := aeval_P_mul (Real.exp (-s)) m
  have hf : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m + 2 → 1 - z ^ k = ((1 - Real.exp (-s) ^ k : ℝ) : ℂ) * q * Complex.exp (e k) := by
    intro k a b; rw [hz, zpow_eq, h k a b, xpow_eq]
  rw [prod_congr rfl fun j hj => hf (j + 2) (by omega) (by have := mem_range.1 hj; omega),
    prod_congr rfl fun j hj => hf (m + 3 + j) (by omega) (by have := mem_range.1 hj; omega)] at h1
  simp only [prod_mul_distrib, ← Complex.exp_sum, prod_const, card_range] at h1
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← h2] at h1
  have hD : ((∏ j ∈ range m, (1 - Real.exp (-s) ^ (j + 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (prod_pos fun j _ => one_sub_exp_pos hs (by omega)).ne'
  have hP : ((Polynomial.aeval (Real.exp (-s)) (P m) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (P_exp_pos m hs).ne'
  have hqm : q ^ m ≠ 0 := pow_ne_zero _ hq
  have hz2 : Polynomial.aeval z (P m) = ((Polynomial.aeval (Real.exp (-s)) (P m) : ℝ) : ℂ) *
      Complex.exp (∑ j ∈ range m, (e (m + 3 + j) - e (j + 2))) := by
    rw [sum_sub_distrib, Complex.exp_sub]
    have hE := Complex.exp_ne_zero (∑ j ∈ range m, e (j + 2))
    rw [mul_div_assoc', eq_div_iff hE]
    apply mul_right_cancel₀ (mul_ne_zero hD hqm)
    rw [Complex.ofReal_mul] at h1
    linear_combination h1
  rw [gf, ← hz, hz2, Complex.exp_sub, neg_mul, Complex.exp_neg]
  field_simp

/-- expansion good for `s` large compared to `1/n` -/
lemma nearA (m : ℕ) {s : ℝ} (hs : 0 < s) : ∀ t, 0 ≤ t → ∃ δ : ℂ,
    ‖δ‖ ≤ ((1 / 24) * ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * c4 ((m + 3 + j : ℕ) * s) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * c4 ((j + 2 : ℕ) * s))) * t ^ 4 ∧
    gf m s t = Complex.exp (((-Xf m s * t ^ 2 : ℝ) : ℂ) + (((1 / 6) * ∑ j ∈ range m,
      (((m + 3 + j : ℕ) : ℝ) ^ 3 * c3 ((m + 3 + j : ℕ) * s) - ((j + 2 : ℕ) : ℝ) ^ 3 * c3 ((j + 2 : ℕ) * s))) * t ^ 3 : ℝ) * Complex.I + δ) := by
  intro t ht
  have hk : ∀ k : ℕ, ∃ ρ : ℂ, ‖ρ‖ ≤ (k * t) ^ 4 / 24 * c4 (k * s) ∧ (1 ≤ k →
      1 - Complex.exp (-((k * s : ℝ) : ℂ) + (k * t : ℝ) * Complex.I) = ((1 - Real.exp (-(k * s)) : ℝ) : ℂ) * 1 *
      Complex.exp (-((k * t) * c1 (k * s) : ℝ) * Complex.I + ((k * t) ^ 2 / 2 * c2 (k * s) : ℝ) +
        ((k * t) ^ 3 / 6 * c3 (k * s) : ℝ) * Complex.I + ρ)) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, by simp, fun h => by omega⟩
    · have : (0:ℝ) < k := by exact_mod_cast hk
      obtain ⟨ρ, h1, h2⟩ := facA (v := k * s) (φ := k * t) (by positivity) (by positivity)
      exact ⟨ρ, h1, fun _ => by rw [mul_one]; exact h2⟩
  choose ρ h1 h2 using hk
  refine ⟨∑ j ∈ range m, (ρ (m + 3 + j) - ρ (j + 2)), ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun j _ => (norm_sub_le _ _).trans ((add_le_add (h1 _) (h1 _)).trans (le_of_eq ?_))
    ring
  · rw [gf_prod hs one_ne_zero fun k a _ => h2 k a]
    congr 1
    rw [Xf, Kf]
    push_cast
    simp only [sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

/-- expansion good for `s` of size `1/n`; `Φ k`, `W k` are the parameters used for the factor `1 - z^k` -/
lemma nearB (m : ℕ) {s r : ℝ} (hs : 0 < s) {W : ℕ → ℝ} (hr : (2 * m + 2 : ℕ) * r < 4 * Real.pi)
    (hW0 : ∀ k, 0 ≤ W k)
    (hW : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m + 2 → 1 ≤ W k ^ 2 * ((k * s) ^ 2 + 4 * Real.pi ^ 2) ∧ k * r * W k < 1) :
    ∀ t, 0 ≤ t → t ≤ r → ∃ δ : ℂ,
    ‖δ‖ ≤ (∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * DB (W (m + 3 + j)) ((m + 3 + j : ℕ) * r) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * DB (W (j + 2)) ((j + 2 : ℕ) * r))) * t ^ 4 ∧
    gf m s t = Complex.exp (((-Xf m s * t ^ 2 : ℝ) : ℂ) + (((1 / 6) * ∑ j ∈ range m,
      (((m + 3 + j : ℕ) : ℝ) ^ 3 * B3 ((m + 3 + j : ℕ) * s) - ((j + 2 : ℕ) : ℝ) ^ 3 * B3 ((j + 2 : ℕ) * s))) * t ^ 3 : ℝ) * Complex.I + δ) := by
  intro t ht htr
  have hr0 : 0 ≤ r := ht.trans htr
  have hq : (1 - t / s * Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    have e : (t / s * Complex.I : ℂ) = ((t / s : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [e] at this
    simp at this
  have hk : ∀ k : ℕ, ∃ ρ : ℂ, (1 ≤ k → k ≤ 2 * m + 2 → ‖ρ‖ ≤ (k * t) ^ 4 * DB (W k) (k * r) ∧
      1 - Complex.exp (-((k * s : ℝ) : ℂ) + (k * t : ℝ) * Complex.I) = ((1 - Real.exp (-(k * s)) : ℝ) : ℂ) *
        (1 - t / s * Complex.I) *
      Complex.exp (-((k * t) * (c1 (k * s) - 1 / (k * s)) : ℝ) * Complex.I + ((k * t) ^ 2 * ((c2 (k * s) - 1 / (k * s) ^ 2) / 2) : ℝ) +
        ((k * t) ^ 3 / 6 * B3 (k * s) : ℝ) * Complex.I + ρ)) := by
    intro k
    by_cases h : 1 ≤ k ∧ k ≤ 2 * m + 2
    · have hk0 : (0:ℝ) < k := by exact_mod_cast h.1
      have hv : 0 < k * s := by positivity
      obtain ⟨w1, w2⟩ := hW k h.1 h.2
      obtain ⟨ρ, h1, h2⟩ := facB_raw (v := k * s) (φ := k * t) (Φ := k * r) (W := W k) hv (by positivity)
        (by gcongr) (lt_of_le_of_lt (by have : (k:ℝ) ≤ (2 * m + 2 : ℕ) := by exact_mod_cast h.2
                                        gcongr) hr) (hW0 k) w1 w2
      refine ⟨ρ, fun _ _ => ⟨h1, ?_⟩⟩
      rw [← (coeffs_eq hv).1, ← (coeffs_eq hv).2, h2]
      congr 2
      have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      push_cast
      rw [mul_div_mul_left _ _ hkC]
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose ρ h1 using hk
  refine ⟨∑ j ∈ range m, (ρ (m + 3 + j) - ρ (j + 2)), ?_, ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    refine (norm_sub_le _ _).trans ((add_le_add (h1 _ (by omega) (by omega)).1 (h1 _ (by omega) (by omega)).1).trans (le_of_eq ?_))
    ring
  · rw [gf_prod hs hq fun k a b => (h1 k a b).2]
    congr 1
    rw [Xf, Kf]
    push_cast
    simp only [sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have a1 : (m : ℂ) + 3 + j ≠ 0 := by exact_mod_cast (by omega : m + 3 + j ≠ 0)
    have a2 : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : j + 2 ≠ 0)
    field_simp
    ring

end QCat
