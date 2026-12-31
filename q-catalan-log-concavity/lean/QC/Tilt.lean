import QC.CaseB
import QC.Coeff

/-! # From the integral to the coefficients -/

open Set Finset MeasureTheory

namespace QCat

lemma B1_bounds {v : ℝ} (hv : 0 < v) : 0 ≤ B1 v ∧ B1 v ≤ v / 12 := by
  have hp := Real.pi_pos
  constructor
  · rw [B1]
    refine tsum_nonneg fun r => ?_
    rw [re_w]; positivity
  · have h := (sum_inv_sq.mul_left ((1 / (2 * Real.pi)) ^ 2)).mul_left (2 * v)
    rw [show 2 * v * ((1 / (2 * Real.pi)) ^ 2 * (Real.pi ^ 2 / 6)) = v / 12 by field_simp; norm_num] at h
    rw [B1, ← h.tsum_eq]
    refine (summable_B1 v).tsum_le_tsum (fun r => ?_) h.summable
    rw [re_w, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_w_le v r) 2).trans (le_of_eq ?_)
    rw [mul_pow]

/-- the mean is close to the middle for small `s` -/
lemma K_near (m : ℕ) {s : ℝ} (hs : 0 < s) :
    |Kf m s - (m * (m + 1) : ℝ) / 2| ≤ m * (2 * (m + 1) : ℝ) ^ 2 / 12 * s := by
  have e : Kf m s - (m * (m + 1) : ℝ) / 2 = ∑ j ∈ range m,
      (((j + 2 : ℕ) : ℝ) * B1 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) * B1 ((m + 3 + j : ℕ) * s)) := by
    have h : ∀ j ∈ range m, ((j + 2 : ℕ) : ℝ) * c1 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) * c1 ((m + 3 + j : ℕ) * s) =
        (((j + 2 : ℕ) : ℝ) * B1 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) * B1 ((m + 3 + j : ℕ) * s)) + (m + 1 : ℝ) / 2 := by
      intro j _
      have h1 := (coeffs_eq (v := ((j + 2 : ℕ) : ℝ) * s) (by positivity)).1
      have h2 := (coeffs_eq (v := ((m + 3 + j : ℕ) : ℝ) * s) (by positivity)).1
      have h3 : c1 (((j + 2 : ℕ) : ℝ) * s) = B1 (((j + 2 : ℕ) : ℝ) * s) - 1 / 2 + 1 / (((j + 2 : ℕ) : ℝ) * s) := by linarith
      have h4 : c1 (((m + 3 + j : ℕ) : ℝ) * s) = B1 (((m + 3 + j : ℕ) : ℝ) * s) - 1 / 2 + 1 / (((m + 3 + j : ℕ) : ℝ) * s) := by linarith
      have a0 : ((j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have b0 : ((m + 3 + j : ℕ) : ℝ) ≠ 0 := by positivity
      rw [h3, h4, mul_add, mul_add, mul_sub, mul_sub, show ((j + 2 : ℕ) : ℝ) * (1 / (((j + 2 : ℕ) : ℝ) * s)) = 1 / s by field_simp,
        show ((m + 3 + j : ℕ) : ℝ) * (1 / (((m + 3 + j : ℕ) : ℝ) * s)) = 1 / s by field_simp]
      push_cast; ring
    rw [Kf, sum_congr rfl h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  rw [e]
  have h : ∀ j ∈ range m, |((j + 2 : ℕ) : ℝ) * B1 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) * B1 ((m + 3 + j : ℕ) * s)| ≤
      (2 * (m + 1) : ℝ) ^ 2 / 12 * s := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have h0 : ∀ k : ℕ, 0 < k → k ≤ 2 * (m + 1) → 0 ≤ (k:ℝ) * B1 (k * s) ∧ (k:ℝ) * B1 (k * s) ≤ (2 * (m + 1) : ℝ) ^ 2 / 12 * s := by
      intro k hk hk2
      have k0 : (0:ℝ) < k := by exact_mod_cast hk
      have k2 : (k:ℝ) ≤ 2 * (m + 1) := by exact_mod_cast hk2
      obtain ⟨b1, b2⟩ := B1_bounds (v := k * s) (by positivity)
      refine ⟨by positivity, ?_⟩
      calc (k:ℝ) * B1 (k * s) ≤ k * (k * s / 12) := by gcongr
        _ = (k:ℝ) ^ 2 / 12 * s := by ring
        _ ≤ _ := by gcongr
    have h1 := h0 (j + 2) (by omega) (by omega)
    have h2 := h0 (m + 3 + j) (by omega) (by omega)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- every target strictly between `0` and the middle is a mean -/
lemma exists_tilt (m : ℕ) {y : ℝ} (h0 : 0 < y) (h1 : y < (m * (m + 1) : ℝ) / 2) : ∃ s, 0 < s ∧ Kf m s = y := by
  set C := (m * (2 * (m + 1) : ℝ) ^ 2 / 12 : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  set d := (m * (m + 1) : ℝ) / 2 - y with hd
  have hd0 : 0 < d := by linarith
  set s1 := d / (C + 1) with hs1
  have p1 : 0 < s1 := by positivity
  have k1 : y ≤ Kf m s1 := by
    have := (abs_le.1 (K_near m p1)).1
    rw [← hC] at this
    have h2 : C * s1 ≤ d := by
      rw [hs1, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  set s2 := 2 / y + 2 with hs2
  have p2 : 0 < s2 := by positivity
  have k2 : Kf m s2 ≤ y := by
    refine (Kf_le m p2).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have a1 : 2 / y * y = 2 := by field_simp
    have a2 : 0 < 2 / y := by positivity
    have : y * s2 ^ 2 = 2 / y * (2 / y * y) + 8 * (2 / y * y) / 2 + 4 * y := by rw [hs2]; ring
    rw [this, a1]; linarith [pi_sq_lt]
  have hc : ContinuousOn (Kf m) (uIcc s2 s1) := fun s hs => by
    have : 0 < s := lt_of_lt_of_le (lt_min p2 p1) hs.1
    exact (hd_K m this).continuousAt.continuousWithinAt
  obtain ⟨s, hs, h⟩ := intermediate_value_uIcc hc (show y ∈ uIcc (Kf m s2) (Kf m s1) from ⟨(min_le_left _ _).trans k2, k1.trans (le_max_right _ _)⟩)
  exact ⟨s, lt_of_lt_of_le (lt_min p2 p1) hs.1, h⟩

lemma s_small {m : ℕ} {s y : ℝ} (hs : 0 < s) (hy : 2632 ≤ y) (h : Kf m s = y) : s ≤ 1 / 40 := by
  have h1 := Kf_le m hs
  rw [h, le_div_iff₀ (by positivity)] at h1
  by_contra hc
  have h2 : (1 / 40 : ℝ) ^ 2 < s ^ 2 := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (by norm_num)
  have h3 := pi_sq_lt
  nlinarith

/-- positivity of the integral for all tilts in use -/
lemma int_pos {m : ℕ} (hm : 500 ≤ m) {s : ℝ} (hs : 0 < s) (h40 : s ≤ 1 / 40) :
    0 < ∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t) := by
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  rcases le_total (((m + 1 : ℕ) : ℝ) * s) 3.5 with h | h
  · exact lt_trans (by positivity) (caseB hm hs h)
  rcases le_total (((m + 1 : ℕ) : ℝ) * s) 5 with h2 | h2
  · refine caseA2 hs h ?_
    have : 501 * s ≤ 5 := le_trans (by gcongr) h2
    linarith
  · exact caseA1 hs h2 h40

/-- the second difference at `k`, tilted by `x` -/
noncomputable def SD (m k : ℕ) (x : ℝ) : ℝ :=
  2 * ((a m k : ℝ) * x ^ k) - (a m (k - 1) : ℝ) * x ^ (k - 1) - (a m (k + 1) : ℝ) * x ^ (k + 1)

lemma int_eq (m : ℕ) {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0:ℝ)..Real.pi, (gf m s t * Complex.exp (((Kf m s - k) * t : ℝ) * Complex.I)).re * (1 - Real.cos t) =
      Real.pi / 2 * SD m k (Real.exp (-s)) / Polynomial.aeval (Real.exp (-s)) (P m) := by
  have hP := P_exp_pos m hs
  have h := second_diff (P m) (Real.exp (-s)) hk
  rw [SD]
  simp only [a]
  rw [← h, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have e : gf m s t * Complex.exp (((Kf m s - k) * t : ℝ) * Complex.I) =
      Polynomial.aeval (((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) (P m) * Complex.exp (-(k * t : ℝ) * Complex.I) /
        ((Polynomial.aeval (Real.exp (-s)) (P m) : ℝ) : ℂ) := by
    rw [gf, div_mul_eq_mul_div, mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  rw [e, Complex.div_ofReal_re]; ring

/-- the key inequality away from the middle -/
lemma tilt_pos {m : ℕ} (hm : 500 ≤ m) {k : ℕ} (hk : 2632 ≤ k) {s : ℝ} (hs : 0 < s) (hK : Kf m s = k) :
    0 < SD m k (Real.exp (-s)) := by
  have h1 := int_pos hm hs (s_small hs (by exact_mod_cast hk) hK)
  have h2 := int_eq m hs (k := k) (by omega)
  have e : ∀ t : ℝ, gf m s t * Complex.exp (((Kf m s - k) * t : ℝ) * Complex.I) = gf m s t := fun t => by
    rw [hK]; simp
  simp_rw [e] at h2
  rw [h2] at h1
  have hP := P_exp_pos m hs
  rw [div_pos_iff_of_pos_right hP] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 (by positivity)

lemma norm_gf_le_one {m : ℕ} (hm : 500 ≤ m) {s : ℝ} (hs : 0 < s) (t : ℝ) : ‖gf m s t‖ ≤ 4 * ((m + 1 : ℕ) + 1 : ℝ) ^ 2 := by
  have h := gf_farB (m := m) (t := t) (E := 0) hs fun η => by
    rw [Ex]
    refine sum_nonneg fun j _ => mul_nonneg ?_ ?_
    · have : 0 < pj (m + 1) s j := Real.exp_pos _
      positivity
    · linarith [Real.cos_le_one (η + (j + 1 : ℕ) * t)]
  simp only [neg_zero, Real.exp_zero, mul_one] at h
  refine h.trans ?_
  have : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- the key inequality in the middle -/
lemma centre {m : ℕ} (hm : 500 ≤ m) {c : ℕ} (hc : 2 * c = m * (m + 1)) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s, 0 < s → s < s0 → 0 < SD m c (Real.exp (-s)) := by
  have hp := Real.pi_pos
  have hn0 : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hcc : (c:ℝ) = (m * (m + 1) : ℝ) / 2 := by
    have : (2:ℝ) * c = m * (m + 1) := by exact_mod_cast hc
    linarith
  set C := (m * (2 * (m + 1) : ℝ) ^ 2 / 12 : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  set M := 4 * ((m + 1 : ℕ) + 1 : ℝ) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set ε := 0.1 / ((m + 1 : ℕ) : ℝ) ^ 5 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨min (3.5 / ((m + 1 : ℕ) : ℝ)) (ε / (M * C * Real.pi * 2 * Real.pi + 1)), by positivity, fun s hs hs0 => ?_⟩
  have s1 : ((m + 1 : ℕ) : ℝ) * s ≤ 3.5 := by
    have := hs0.le.trans (min_le_left _ _)
    rw [le_div_iff₀ hn0] at this; linarith
  have s2 : M * C * Real.pi * 2 * Real.pi * s < ε := by
    have := hs0.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have h1 := caseB hm hs s1
  have h2 := int_eq m hs (k := c) (by have : 0 < m * (m + 1) := by positivity
                                      omega)
  have cg := gf_cont m s
  have cE : Continuous fun t : ℝ => Complex.exp (((Kf m s - c) * t : ℝ) * Complex.I) := by fun_prop
  have i1 : IntervalIntegrable (fun t => (gf m s t).re * (1 - Real.cos t)) volume 0 Real.pi :=
    ((Complex.continuous_re.comp cg).mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => (gf m s t * Complex.exp (((Kf m s - c) * t : ℝ) * Complex.I)).re * (1 - Real.cos t)) volume 0 Real.pi :=
    ((Complex.continuous_re.comp (cg.mul cE)).mul (by fun_prop)).intervalIntegrable _ _
  have h3 : (∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t)) -
      ∫ t in (0:ℝ)..Real.pi, (gf m s t * Complex.exp (((Kf m s - c) * t : ℝ) * Complex.I)).re * (1 - Real.cos t) ≤
      M * C * Real.pi * 2 * Real.pi * s := by
    rw [← intervalIntegral.integral_sub i1 i2]
    have := intervalIntegral.integral_mono_on hp.le (i1.sub i2) (intervalIntegrable_const (c := M * (C * s * Real.pi) * 2)) fun t ht => ?_
    · refine this.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [← sub_mul, ← Complex.sub_re]
      have b1 : ‖gf m s t - gf m s t * Complex.exp (((Kf m s - c) * t : ℝ) * Complex.I)‖ ≤ M * (C * s * Real.pi) := by
        rw [show ∀ A B : ℂ, A - A * B = -(A * (B - 1)) by intros; ring, norm_neg, norm_mul]
        refine mul_le_mul (norm_gf_le_one hm hs t) ?_ (norm_nonneg _) hM0.le
        rw [mul_comm _ Complex.I]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1, hcc]
        exact mul_le_mul (K_near m hs) ht.2 ht.1 (by positivity)
      have b2 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans b1)
      have b3 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      have b4 : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
      exact mul_le_mul b2 b4 b3 (by positivity)
  have h4 : 0 < Real.pi / 2 * SD m c (Real.exp (-s)) / Polynomial.aeval (Real.exp (-s)) (P m) := by rw [← h2]; linarith
  rw [div_pos_iff_of_pos_right (P_exp_pos m hs)] at h4
  exact (pos_iff_pos_of_mul_pos h4).1 (by positivity)

end QCat
