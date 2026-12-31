import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The Gaussian comparison -/

open MeasureTheory Set Real

namespace QCat

/-- `∫_0^∞ t^(2k) e^{-X t^2}` for `k = 1,2,3,4` in terms of `J = √π/(4 X^{3/2})` -/
lemma gauss_moment {X : ℝ} (hX : 0 < X) (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (2 * k) * exp (-X * t ^ 2)) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), t ^ (2 * k) * exp (-X * t ^ 2) =
      X ^ (-(k + 1 / 2) : ℝ) * (1 / 2) * Real.Gamma (k + 1 / 2) := by
  have h2 : ∀ t ∈ Ioi (0:ℝ), t ^ ((2 * k : ℕ) : ℝ) * exp (-X * t ^ (2:ℝ)) = t ^ (2 * k) * exp (-X * t ^ 2) := by
    intro t _; rw [rpow_natCast, rpow_two]
  constructor
  · have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := ((2 * k : ℕ) : ℝ)) (b := X)
      (by have : (0:ℝ) ≤ ((2 * k : ℕ) : ℝ) := by positivity
          linarith) (by norm_num) hX
    exact this.congr_fun h2 measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi h2,
      integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by
        have : (0:ℝ) ≤ ((2 * k : ℕ) : ℝ) := by positivity
        linarith) hX]
    push_cast
    congr 2
    · congr 2; ring
    · congr 1; ring

/-- the moments in closed form -/
noncomputable def mom (k : ℕ) (X : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), t ^ (2 * k) * exp (-X * t ^ 2)

lemma mom_eq {X : ℝ} (hX : 0 < X) (k : ℕ) :
    mom k X = (√(π / X) / 2) * (((2 * k - 1).doubleFactorial : ℕ) / (2 ^ k * X ^ k)) := by
  rw [mom, (gauss_moment hX k).2, Real.Gamma_nat_add_half, neg_add, rpow_add hX, rpow_neg hX.le,
    rpow_neg hX.le, rpow_natCast, ← sqrt_eq_rpow, sqrt_div pi_pos.le]
  field_simp

lemma mom1 {X : ℝ} (hX : 0 < X) : mom 1 X = √(π / X) / 2 * (1 / (2 * X)) := by
  rw [mom_eq hX]; norm_num [Nat.doubleFactorial]
lemma mom2 {X : ℝ} (hX : 0 < X) : mom 2 X = √(π / X) / 2 * (3 / (4 * X ^ 2)) := by
  rw [mom_eq hX]; norm_num [Nat.doubleFactorial]
lemma mom3 {X : ℝ} (hX : 0 < X) : mom 3 X = √(π / X) / 2 * (15 / (8 * X ^ 3)) := by
  rw [mom_eq hX]; norm_num [Nat.doubleFactorial]
lemma mom4 {X : ℝ} (hX : 0 < X) : mom 4 X = √(π / X) / 2 * (105 / (16 * X ^ 4)) := by
  rw [mom_eq hX]; norm_num [Nat.doubleFactorial]

/-- lower bound of the integral near 0 -/
lemma near_lower {X Y2 Δ X' r : ℝ} (hX : 0 < X) (hX' : 0 < X') (hY : 0 ≤ Y2) (hΔ : 0 ≤ Δ) (hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 r))
    (h : ∀ t ∈ Ioc 0 r, exp (-X * t ^ 2) * (1 - Y2 * t ^ 6 / 2) - Δ * t ^ 4 * exp (-X' * t ^ 2) ≤ g t) :
    mom 1 X / 2 - mom 2 X / 24 - Y2 / 4 * mom 4 X - Δ / 2 * mom 3 X' - mom 4 X / (2 * r ^ 6) ≤
      ∫ t in Ioc 0 r, g t * (1 - cos t) := by
  set φ : ℝ → ℝ := fun t => (1 / 2) * (t ^ (2 * 1) * exp (-X * t ^ 2)) - (1 / 24) * (t ^ (2 * 2) * exp (-X * t ^ 2))
    - (Y2 / 4) * (t ^ (2 * 4) * exp (-X * t ^ 2)) - (Δ / 2) * (t ^ (2 * 3) * exp (-X' * t ^ 2))
    - (1 / (2 * r ^ 6)) * (t ^ (2 * 4) * exp (-X * t ^ 2)) with hφ
  have i1 := (gauss_moment hX 1).1.const_mul (1 / 2)
  have i2 := (gauss_moment hX 2).1.const_mul (1 / 24)
  have i3 := (gauss_moment hX 4).1.const_mul (Y2 / 4)
  have i4 := (gauss_moment hX' 3).1.const_mul (Δ / 2)
  have i5 := (gauss_moment hX 4).1.const_mul (1 / (2 * r ^ 6))
  have iφ : IntegrableOn φ (Ioi 0) := (((i1.sub i2).sub i3).sub i4).sub i5
  have eφ : ∫ t in Ioi (0:ℝ), φ t = mom 1 X / 2 - mom 2 X / 24 - Y2 / 4 * mom 4 X - Δ / 2 * mom 3 X'
      - mom 4 X / (2 * r ^ 6) := by
    have e5 := integral_sub (((i1.sub i2).sub i3).sub i4) i5
    have e4 := integral_sub ((i1.sub i2).sub i3) i4
    have e3 := integral_sub (i1.sub i2) i3
    have e2 := integral_sub i1 i2
    simp only [Pi.sub_apply, integral_const_mul] at e5 e4 e3 e2
    rw [hφ, e5, e4, e3, e2]
    simp only [mom]; ring
  rw [← eφ, ← Ioc_union_Ioi_eq_Ioi hr.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (iφ.mono_set Ioc_subset_Ioi_self) (iφ.mono_set (Ioi_subset_Ioi hr.le))]
  have hneg : ∫ t in Ioi r, φ t ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun t ht => ?_
    have ht : r < t := ht
    have ht0 : 0 < t := hr.trans ht
    have hr6 : r ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ hr.le ht.le 6
    have e1 : (1 / 2) * (t ^ (2 * 1) * exp (-X * t ^ 2)) ≤ (1 / (2 * r ^ 6)) * (t ^ (2 * 4) * exp (-X * t ^ 2)) := by
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_left hr6 (sq_nonneg t)
      rw [show t ^ (2 * 4) = t ^ 2 * t ^ 6 by ring, show t ^ (2 * 1) = t ^ 2 by ring]
      linarith
    have e2 : 0 ≤ (1 / 24) * (t ^ (2 * 2) * exp (-X * t ^ 2)) := by positivity
    have e3 : 0 ≤ (Y2 / 4) * (t ^ (2 * 4) * exp (-X * t ^ 2)) := by positivity
    have e4 : 0 ≤ (Δ / 2) * (t ^ (2 * 3) * exp (-X' * t ^ 2)) := by positivity
    simp only [hφ]; linarith
  have hmain : ∫ t in Ioc 0 r, φ t ≤ ∫ t in Ioc 0 r, g t * (1 - cos t) := by
    refine setIntegral_mono_on (iφ.mono_set Ioc_subset_Ioi_self) ?_ measurableSet_Ioc fun t ht => ?_
    · exact ((hg.mul (by fun_prop)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · have c1 : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
      have c2 : 1 - cos t ≤ t ^ 2 / 2 := by linarith [one_sub_sq_div_two_le_cos (x := t)]
      have c3 : t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - cos t := by
        have := cos_le_one_sub_sq_div_two_add_pow_four t
        linarith
      have h1 := mul_le_mul_of_nonneg_right (h t ht) c1
      refine le_trans ?_ h1
      have p1 := (exp_pos (-X * t ^ 2)).le
      have p2 := (exp_pos (-X' * t ^ 2)).le
      have ht0 := ht.1
      have q1 := mul_le_mul_of_nonneg_left c3 p1
      have q2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ exp (-X * t ^ 2) * (Y2 * t ^ 6 / 2) by positivity)
      have q3 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ Δ * t ^ 4 * exp (-X' * t ^ 2) by positivity)
      have q4 : 0 ≤ (1 / (2 * r ^ 6)) * (t ^ (2 * 4) * exp (-X * t ^ 2)) := by positivity
      simp only [hφ]
      nlinarith
  linarith

end QCat

namespace QCat

/-- from an expansion of the exponent to the hypothesis of `near_lower` -/
lemma re_exp_lower {X Y Δ r t : ℝ} {δ : ℂ} (ht : 0 ≤ t) (htr : t ≤ r) (hδ : ‖δ‖ ≤ Δ * t ^ 4) (hΔ : 0 ≤ Δ) :
    exp (-X * t ^ 2) * (1 - Y ^ 2 * t ^ 6 / 2) - Δ * t ^ 4 * exp (-(X - Δ * r ^ 2) * t ^ 2) ≤
      (Complex.exp (((-X * t ^ 2 : ℝ) : ℂ) + (Y * t ^ 3 : ℝ) * Complex.I + δ)).re := by
  have e1 : Complex.exp (((-X * t ^ 2 : ℝ) : ℂ) + (Y * t ^ 3 : ℝ) * Complex.I + δ) =
      (exp (-X * t ^ 2) : ℝ) * (Complex.exp ((Y * t ^ 3 : ℝ) * Complex.I) +
        Complex.exp ((Y * t ^ 3 : ℝ) * Complex.I) * (Complex.exp δ - 1)) := by
    rw [Complex.exp_add, Complex.exp_add, Complex.ofReal_exp]; ring
  rw [e1, Complex.re_ofReal_mul, Complex.add_re, Complex.exp_ofReal_mul_I_re]
  have h1 : 1 - (Y * t ^ 3) ^ 2 / 2 ≤ cos (Y * t ^ 3) := one_sub_sq_div_two_le_cos
  have h2 : ‖Complex.exp ((Y * t ^ 3 : ℝ) * Complex.I) * (Complex.exp δ - 1)‖ ≤ Δ * t ^ 4 * exp (Δ * r ^ 2 * t ^ 2) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h3 : ‖Complex.exp δ - 1‖ ≤ ‖δ‖ * exp ‖δ‖ := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp δ 1
      simpa using this
    refine h3.trans (mul_le_mul hδ (exp_le_exp.2 (hδ.trans ?_)) (exp_pos _).le (by positivity))
    have : t ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ht htr 2
    calc Δ * t ^ 4 = Δ * t ^ 2 * t ^ 2 := by ring
      _ ≤ Δ * r ^ 2 * t ^ 2 := by gcongr
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  have e2 : exp (-(X - Δ * r ^ 2) * t ^ 2) = exp (-X * t ^ 2) * exp (Δ * r ^ 2 * t ^ 2) := by
    rw [← exp_add]; congr 1; ring
  rw [e2]
  have hp := (exp_pos (-X * t ^ 2)).le
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h4) hp
  calc _ = exp (-X * t ^ 2) * (1 - (Y * t ^ 3) ^ 2 / 2 + -(Δ * t ^ 4 * exp (Δ * r ^ 2 * t ^ 2))) := by ring
    _ ≤ _ := this

/-- near part minus far part is a lower bound -/
lemma gt_of_near_far {X Y Δ r Far ε : ℝ} (hX : 0 < X) (hX' : 0 < X - Δ * r ^ 2) (hΔ : 0 ≤ Δ) (hr : 0 < r)
    (hrπ : r ≤ π) {g : ℝ → ℂ} (hg : Continuous g)
    (hnear : ∀ t ∈ Ioc 0 r, ∃ δ : ℂ, ‖δ‖ ≤ Δ * t ^ 4 ∧
      g t = Complex.exp (((-X * t ^ 2 : ℝ) : ℂ) + (Y * t ^ 3 : ℝ) * Complex.I + δ))
    (hfar : ∫ t in r..π, ‖g t‖ * (1 - cos t) ≤ Far)
    (hF : Far + ε < mom 1 X / 2 - mom 2 X / 24 - Y ^ 2 / 4 * mom 4 X - Δ / 2 * mom 3 (X - Δ * r ^ 2)
      - mom 4 X / (2 * r ^ 6)) :
    ε < ∫ t in (0:ℝ)..π, (g t).re * (1 - cos t) := by
  have hc : Continuous fun t => (g t).re * (1 - cos t) := by
    have := Complex.continuous_re.comp hg
    exact this.mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r π)]
  have h1 := near_lower hX hX' (sq_nonneg Y) hΔ hr (g := fun t => (g t).re)
    (Complex.continuous_re.comp hg).continuousOn (fun t ht => by
      obtain ⟨δ, h1, h2⟩ := hnear t ht
      rw [h2]; exact re_exp_lower ht.1.le ht.2 h1 hΔ)
  rw [← intervalIntegral.integral_of_le hr.le] at h1
  have h2 : -(∫ t in r..π, ‖g t‖ * (1 - cos t)) ≤ ∫ t in r..π, (g t).re * (1 - cos t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hrπ ?_ (hc.intervalIntegrable _ _) fun t _ => ?_
    · exact ((hg.norm.mul (by fun_prop)).neg).intervalIntegrable _ _
    · have c1 : 0 ≤ 1 - cos t := by linarith [cos_le_one t]
      have := (abs_le.1 (Complex.abs_re_le_norm (g t))).1
      nlinarith
  linarith

/-- near part minus far part is positive -/
lemma pos_of_near_far {X Y Δ r Far : ℝ} (hX : 0 < X) (hX' : 0 < X - Δ * r ^ 2) (hΔ : 0 ≤ Δ) (hr : 0 < r)
    (hrπ : r ≤ π) {g : ℝ → ℂ} (hg : Continuous g)
    (hnear : ∀ t ∈ Ioc 0 r, ∃ δ : ℂ, ‖δ‖ ≤ Δ * t ^ 4 ∧
      g t = Complex.exp (((-X * t ^ 2 : ℝ) : ℂ) + (Y * t ^ 3 : ℝ) * Complex.I + δ))
    (hfar : ∫ t in r..π, ‖g t‖ * (1 - cos t) ≤ Far)
    (hF : Far < mom 1 X / 2 - mom 2 X / 24 - Y ^ 2 / 4 * mom 4 X - Δ / 2 * mom 3 (X - Δ * r ^ 2)
      - mom 4 X / (2 * r ^ 6)) :
    0 < ∫ t in (0:ℝ)..π, (g t).re * (1 - cos t) :=
  gt_of_near_far hX hX' hΔ hr hrπ hg hnear hfar (by rwa [add_zero])

end QCat
