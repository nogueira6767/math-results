import QC.Var

/-! # Far from the centre, for `s` large compared with `1/n` -/

open Set Finset

namespace QCat

lemma log_norm_factor {y φ : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    (1 - y) * Real.exp (y * (1 - Real.cos φ)) ≤ ‖1 - (y : ℂ) * Complex.exp (φ * Complex.I)‖ := by
  set z : ℂ := (y : ℂ) * Complex.exp (φ * Complex.I) with hz
  have nz : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h0.le]; exact h1
  have ny : ‖(y : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg h0.le]; exact h1
  have hz1 : 1 - z ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at nz; exact lt_irrefl _ nz
  have s1 := (Complex.hasSum_taylorSeries_neg_log' ny).sub (Complex.hasSum_taylorSeries_neg_log' nz)
  have s2 := Complex.hasSum_re s1
  have zre : ∀ l : ℕ, (z ^ (l + 1)).re ≤ y ^ (l + 1) := fun l => by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_pow, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h0.le]
  have term : ∀ l : ℕ, ((y : ℂ) ^ (l + 1) / (l + 1) - z ^ (l + 1) / (l + 1)).re = (y ^ (l + 1) - (z ^ (l + 1)).re) / (l + 1) := by
    intro l
    have : ((l : ℂ) + 1) = ((l + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.sub_re, this, Complex.div_ofReal_re, Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  have h := le_hasSum s2 0 fun l _ => by
    rw [term]; exact div_nonneg (sub_nonneg.2 (zre l)) (by positivity)
  rw [term] at h
  have hre : z.re = y * Real.cos φ := by rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [zero_add, pow_one, Nat.cast_zero, div_one, hre] at h
  have e1 : (-Complex.log (1 - (y : ℂ)) - -Complex.log (1 - z)).re = Real.log ‖1 - z‖ - Real.log (1 - y) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.neg_re, Complex.log_re, Complex.log_re,
      show (1 : ℂ) - y = ((1 - y : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by linarith)]; ring
  rw [e1] at h
  have hy : 0 < 1 - y := by linarith
  calc (1 - y) * Real.exp (y * (1 - Real.cos φ)) ≤ (1 - y) * Real.exp (Real.log ‖1 - z‖ - Real.log (1 - y)) := by
        gcongr; linarith
    _ = _ := by rw [Real.exp_sub, Real.exp_log hy, Real.exp_log (norm_pos_iff.2 hz1)]; field_simp

lemma num_factor {y φ : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    ‖1 - (y : ℂ) * Complex.exp (φ * Complex.I)‖ ≤ (1 - y) * Real.exp (2 * y / (1 - y)) := by
  have hy : 0 < 1 - y := by linarith
  have a : ‖1 - (y : ℂ) * Complex.exp (φ * Complex.I)‖ ≤ 1 + y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h0.le]
  have b := Real.add_one_le_exp (2 * y / (1 - y))
  have c : 1 + y = (1 - y) * (2 * y / (1 - y) + 1) := by field_simp; ring
  rw [c] at a
  exact a.trans (by gcongr)

lemma zpow_eq2 (s t : ℝ) (k : ℕ) : (((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) ^ k =
    ((Real.exp (-s) ^ k : ℝ) : ℂ) * Complex.exp ((k * t : ℝ) * Complex.I) := by
  rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; congr 2; ring

lemma norm_gf (m : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : ‖gf m s t‖ =
    ‖Polynomial.aeval (((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) (P m)‖ / Polynomial.aeval (Real.exp (-s)) (P m) := by
  rw [gf, norm_div, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (P_exp_pos m hs).le]

lemma gf_far1 (m : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : ‖gf m s t‖ ≤
    Real.exp (∑ j ∈ range m, 2 * Real.exp (-s) ^ (m + 3 + j) / (1 - Real.exp (-s) ^ (m + 3 + j)) -
      ∑ j ∈ range m, Real.exp (-s) ^ (j + 2) * (1 - Real.cos ((j + 2 : ℕ) * t))) := by
  set x := Real.exp (-s) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := exp_neg_lt hs
  have pw : ∀ k : ℕ, k ≠ 0 → 0 < x ^ k ∧ x ^ k < 1 := fun k hk => ⟨pow_pos x0 k, pow_lt_one₀ x0.le x1 hk⟩
  rw [norm_gf m hs, div_le_iff₀ (P_exp_pos m hs), ← hx]
  set z : ℂ := (x : ℂ) * Complex.exp (t * Complex.I) with hz
  have h1 := congrArg norm (aeval_P_mul z m)
  have h2 := aeval_P_mul x m
  rw [norm_mul, norm_prod, norm_prod] at h1
  have hzk : ∀ k : ℕ, z ^ k = ((x ^ k : ℝ) : ℂ) * Complex.exp ((k * t : ℝ) * Complex.I) := zpow_eq2 s t
  have d1 : (∏ j ∈ range m, (1 - x ^ (j + 2))) * Real.exp (∑ j ∈ range m, x ^ (j + 2) * (1 - Real.cos ((j + 2 : ℕ) * t))) ≤
      ∏ j ∈ range m, ‖1 - z ^ (j + 2)‖ := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => mul_nonneg (by linarith [(pw (j + 2) (by omega)).2]) (Real.exp_pos _).le) fun j _ => ?_
    rw [hzk]; exact log_norm_factor (pw _ (by omega)).1 (pw _ (by omega)).2
  have d2 : ∏ j ∈ range m, ‖1 - z ^ (m + 3 + j)‖ ≤
      (∏ j ∈ range m, (1 - x ^ (m + 3 + j))) * Real.exp (∑ j ∈ range m, 2 * x ^ (m + 3 + j) / (1 - x ^ (m + 3 + j))) := by
    rw [Real.exp_sum, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
    rw [hzk]; exact num_factor (pw _ (by omega)).1 (pw _ (by omega)).2
  have p1 : 0 < ∏ j ∈ range m, (1 - x ^ (j + 2)) := prod_pos fun j _ => by linarith [(pw (j + 2) (by omega)).2]
  rw [← h1, ← h2] at d2
  have d3 := (mul_le_mul_of_nonneg_left d1 (norm_nonneg (Polynomial.aeval z (P m)))).trans d2
  rw [Real.exp_sub]
  set A := Real.exp (∑ j ∈ range m, x ^ (j + 2) * (1 - Real.cos ((j + 2 : ℕ) * t)))
  have hA : 0 < A := Real.exp_pos _
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  refine le_of_mul_le_mul_right ?_ p1
  linarith

/-- the full sum `∑_{k≥1} x^k (1 - cos kt)` -/
lemma cos_sum {x t : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasSum (fun k : ℕ => x ^ (k + 1) * (1 - Real.cos ((k + 1 : ℕ) * t)))
      ((1 + x) / (2 * (1 - x)) * (2 * x * (1 - Real.cos t) / (1 - x) ^ 2 / (1 + 2 * x * (1 - Real.cos t) / (1 - x) ^ 2))) := by
  set z : ℂ := (x : ℂ) * Complex.exp (t * Complex.I) with hz
  have nz : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h0.le]; exact h1
  have s1 := Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one nz).mul_left z)
  have s2 := (sum0 h0 h1).sub s1
  have hy : 0 < 1 - x := by linarith
  have hc := Real.cos_le_one t
  convert s2 using 1
  · ext k
    have : z * z ^ k = ((x ^ (k + 1) : ℝ) : ℂ) * Complex.exp (((k + 1 : ℕ) * t : ℝ) * Complex.I) := by
      rw [← pow_succ', hz, mul_pow, ← Complex.exp_natCast_mul]; push_cast; congr 2; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
  · have e : (z * (1 - z)⁻¹).re = (x * Real.cos t - x ^ 2) / (1 - 2 * x * Real.cos t + x ^ 2) := by
      have zr : z.re = x * Real.cos t := by rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have zi : z.im = x * Real.sin t := by rw [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have ns : Complex.normSq (1 - z) = 1 - 2 * x * Real.cos t + x ^ 2 := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, zr, zi, Complex.one_re, Complex.one_im]
        linear_combination x ^ 2 * Real.sin_sq_add_cos_sq t
      rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, ns, Complex.sub_re, Complex.sub_im, zr, zi, Complex.one_re, Complex.one_im]
      rw [mul_div_assoc', mul_div_assoc', ← sub_div]
      congr 1
      linear_combination (-(x ^ 2)) * Real.sin_sq_add_cos_sq t
    rw [e]
    have hD : 0 < 1 - 2 * x * Real.cos t + x ^ 2 := by nlinarith [sq_nonneg (1 - x), mul_pos h0 hy, mul_nonneg h0.le (sub_nonneg.2 hc)]
    have hD2 : 0 < (1 - x) ^ 2 + 2 * x * (1 - Real.cos t) := by nlinarith
    have e2 : 1 + 2 * x * (1 - Real.cos t) / (1 - x) ^ 2 = ((1 - x) ^ 2 + 2 * x * (1 - Real.cos t)) / (1 - x) ^ 2 := by field_simp
    rw [e2, show 1 - 2 * x * Real.cos t + x ^ 2 = (1 - x) ^ 2 + 2 * x * (1 - Real.cos t) by ring]
    field_simp
    ring

/-- bound far from the centre -/
lemma gf_farA {m : ℕ} {s t Y : ℝ} (hs : 0 < s) (hY0 : 0 ≤ Y) (hY : Y ≤ 2 * c2 s * (1 - Real.cos t)) :
    ‖gf m s t‖ ≤ Real.exp (4 / (Real.exp (((m + 1 : ℕ) : ℝ) * s) - 1) / s - Y / (1 + Y) / s + (1 - Real.cos t)) := by
  refine (gf_far1 m hs t).trans (Real.exp_le_exp.2 ?_)
  set x := Real.exp (-s) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := exp_neg_lt hs
  have hy : 0 < 1 - x := by linarith
  have hc := Real.cos_le_one t
  have cs := cos_sum (t := t) x0 x1
  set S := (1 + x) / (2 * (1 - x)) * (2 * x * (1 - Real.cos t) / (1 - x) ^ 2 / (1 + 2 * x * (1 - Real.cos t) / (1 - x) ^ 2)) with hS
  have geo : ∀ N : ℕ, HasSum (fun k : ℕ => x ^ (N + k)) (x ^ N / (1 - x)) := fun N => by
    have := (hasSum_geometric_of_lt_one x0.le x1).mul_left (x ^ N)
    simpa [pow_add, div_eq_mul_inv] using this
  have nn : ∀ k : ℕ, 0 ≤ x ^ k := fun k => by positivity
  -- the denominators
  have l1 : S - (1 - Real.cos t) - 2 * (x ^ (m + 2) / (1 - x)) ≤ ∑ j ∈ range m, x ^ (j + 2) * (1 - Real.cos ((j + 2 : ℕ) * t)) := by
    have h1 := (hasSum_nat_add_iff' (m + 1)).2 cs
    have h2 := hasSum_le (fun k => by
      have : x ^ (k + (m + 1) + 1) * (1 - Real.cos ((k + (m + 1) + 1 : ℕ) * t)) ≤ 2 * x ^ (m + 2 + k) := by
        rw [show k + (m + 1) + 1 = m + 2 + k by omega]
        have := Real.neg_one_le_cos (((m + 2 + k : ℕ) : ℝ) * t)
        nlinarith [nn (m + 2 + k)]
      exact this) h1 ((geo (m + 2)).mul_left 2)
    rw [sum_range_succ'] at h2
    have h3 : x ^ (0 + 1) * (1 - Real.cos ((0 + 1 : ℕ) * t)) ≤ 1 - Real.cos t := by
      simp only [zero_add, pow_one, Nat.cast_one, one_mul]; nlinarith
    have h5 : S - (∑ j ∈ range m, x ^ (j + 2) * (1 - Real.cos ((j + 2 : ℕ) * t)) +
      x ^ (0 + 1) * (1 - Real.cos ((0 + 1 : ℕ) * t))) ≤ 2 * (x ^ (m + 2) / (1 - x)) := h2
    clear_value S
    generalize ∑ j ∈ range m, x ^ (j + 2) * (1 - Real.cos ((j + 2 : ℕ) * t)) = S1 at *
    generalize x ^ (0 + 1) * (1 - Real.cos ((0 + 1 : ℕ) * t)) = S2 at *
    linarith
  -- the numerators
  have l2 : ∑ j ∈ range m, 2 * x ^ (m + 3 + j) / (1 - x ^ (m + 3 + j)) ≤ 2 * (x ^ (m + 2) / (1 - x)) / (1 - x ^ (m + 1)) := by
    have hq : 0 < 1 - x ^ (m + 1) := one_sub_exp_pos hs (by omega)
    have h1 : ∀ j ∈ range m, 2 * x ^ (m + 3 + j) / (1 - x ^ (m + 3 + j)) ≤ 2 / (1 - x ^ (m + 1)) * x ^ (m + 2 + j) := by
      intro j _
      have a1 : x ^ (m + 3 + j) ≤ x ^ (m + 1) := pow_le_pow_of_le_one x0.le x1.le (by omega)
      have a2 : x ^ (m + 3 + j) ≤ x ^ (m + 2 + j) := pow_le_pow_of_le_one x0.le x1.le (by omega)
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (by linarith) hq (by linarith)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    have h2 := sum_le_hasSum (range m) (fun k _ => nn _) (geo (m + 2))
    calc _ ≤ 2 / (1 - x ^ (m + 1)) * (x ^ (m + 2) / (1 - x)) := by gcongr
      _ = _ := by ring
  -- the main term
  have l3 : Y / (1 + Y) / s ≤ S := by
    have e : 2 * x * (1 - Real.cos t) / (1 - x) ^ 2 = 2 * c2 s * (1 - Real.cos t) := by rw [c2, ← hx]; ring
    rw [hS, e]
    set Y' := 2 * c2 s * (1 - Real.cos t)
    have hY' : 0 ≤ Y' := hY0.trans hY
    have h1 : Y / (1 + Y) ≤ Y' / (1 + Y') := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 : 1 / s ≤ (1 + x) / (2 * (1 - x)) := by
      rw [div_le_div_iff₀ hs (by linarith)]; linarith [aux2 hs.le]
    calc Y / (1 + Y) / s = 1 / s * (Y / (1 + Y)) := by ring
      _ ≤ _ := mul_le_mul h2 h1 (by positivity) (by positivity)
  -- the error terms
  have l4 : 2 * (x ^ (m + 2) / (1 - x)) / (1 - x ^ (m + 1)) + 2 * (x ^ (m + 2) / (1 - x)) ≤
      4 / (Real.exp (((m + 1 : ℕ) : ℝ) * s) - 1) / s := by
    have hq : 0 < 1 - x ^ (m + 1) := one_sub_exp_pos hs (by omega)
    have e1 : Real.exp (((m + 1 : ℕ) : ℝ) * s) = 1 / x ^ (m + 1) := by
      rw [hx, xpow_eq, one_div, ← Real.exp_neg, neg_neg]
    have pq : 0 < x ^ (m + 1) := pow_pos x0 _
    have e2 : 4 / (Real.exp (((m + 1 : ℕ) : ℝ) * s) - 1) / s = 4 * x ^ (m + 1) / (1 - x ^ (m + 1)) * (1 / s) := by
      rw [e1]; field_simp
    have e3 : x / (1 - x) ≤ 1 / s := by
      rw [div_le_div_iff₀ hy hs, one_mul]; linarith [aux1 hs.le]
    have e4 : x ^ (m + 2) / (1 - x) = x ^ (m + 1) * (x / (1 - x)) := by rw [pow_succ]; ring
    rw [e2, e4]
    set q := x ^ (m + 1)
    have e5 : q * (x / (1 - x)) ≤ q * (1 / s) := by gcongr
    have e6 : 0 ≤ q * (x / (1 - x)) := by positivity
    have e7 : 2 * (q * (x / (1 - x))) ≤ 2 * (q * (x / (1 - x))) / (1 - q) := by
      rw [le_div_iff₀ hq]; nlinarith
    have e8 : 2 * (q * (x / (1 - x))) / (1 - q) ≤ 2 * (q * (1 / s)) / (1 - q) := by gcongr
    calc _ ≤ 2 * (q * (1 / s)) / (1 - q) + 2 * (q * (1 / s)) / (1 - q) := by linarith
      _ = _ := by ring
  linarith

end QCat
