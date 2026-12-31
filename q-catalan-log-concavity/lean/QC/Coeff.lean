import QC.Core
import QC.Alg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Coefficients as integrals -/

open MeasureTheory Set Real Finset

namespace QCat

lemma int_cos_int {d : ℤ} (hd : d ≠ 0) : ∫ t in (0:ℝ)..π, cos (d * t) = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) hd', integral_cos]
  simp [Real.sin_int_mul_pi]

lemma int_cos_mul (d : ℤ) : ∫ t in (0:ℝ)..π, cos (d * t) * (1 - cos t) =
    if d = 0 then π else if d = 1 ∨ d = -1 then -(π / 2) else 0 := by
  have h : ∀ t : ℝ, cos (d * t) * (1 - cos t) =
      cos (d * t) - (cos ((d + 1 : ℤ) * t) / 2 + cos ((d - 1 : ℤ) * t) / 2) := by
    intro t
    push_cast
    rw [add_mul, sub_mul, one_mul, cos_add, cos_sub]; ring
  have hi : ∀ e : ℤ, IntervalIntegrable (fun t : ℝ => cos (e * t)) volume 0 π := fun e =>
    (by fun_prop : Continuous fun t : ℝ => cos (e * t)).intervalIntegrable _ _
  simp_rw [h]
  rw [intervalIntegral.integral_sub (hi d) (((hi _).div_const 2).add ((hi _).div_const 2)),
    intervalIntegral.integral_add ((hi _).div_const 2) ((hi _).div_const 2),
    intervalIntegral.integral_div, intervalIntegral.integral_div]
  have h0 : ∀ e : ℤ, ∫ t in (0:ℝ)..π, cos (e * t) = if e = 0 then π else 0 := by
    intro e
    split_ifs with he
    · subst he; simp
    · exact int_cos_int he
  rw [h0, h0, h0]
  by_cases h1 : d = 0
  · subst h1; norm_num
  · by_cases h2 : d = 1
    · subst h2; norm_num
    · by_cases h3 : d = -1
      · subst h3; norm_num
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        ring

/-- the second difference of the tilted coefficients as an integral -/
lemma second_diff (p : Polynomial ℤ) (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0:ℝ)..π, (Polynomial.aeval ((x : ℂ) * Complex.exp (t * Complex.I)) p *
        Complex.exp (-(k * t : ℝ) * Complex.I)).re * (1 - cos t) =
      π / 2 * (2 * (p.coeff k * x ^ k) - p.coeff (k - 1) * x ^ (k - 1) - p.coeff (k + 1) * x ^ (k + 1)) := by
  set M := max (p.natDegree + 1) (k + 2) with hM
  have h1 : ∀ t : ℝ, (Polynomial.aeval ((x : ℂ) * Complex.exp (t * Complex.I)) p *
        Complex.exp (-(k * t : ℝ) * Complex.I)).re * (1 - cos t) =
      ∑ j ∈ range M, (p.coeff j * x ^ j) * (cos (((j : ℤ) - k : ℤ) * t) * (1 - cos t)) := by
    intro t
    rw [Polynomial.aeval_eq_sum_range' (n := M) (by omega), Finset.sum_mul, Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [mul_pow, ← Complex.exp_natCast_mul, zsmul_eq_mul, mul_assoc, mul_assoc, ← Complex.exp_add]
    rw [show (j : ℂ) * (t * Complex.I) + -(k * t : ℝ) * Complex.I = ((((j : ℤ) - k : ℤ) * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [show ((p.coeff j : ℤ) : ℂ) * ((x : ℂ) ^ j * Complex.exp ((((j : ℤ) - k : ℤ) * t : ℝ) * Complex.I)) =
      ((p.coeff j * x ^ j : ℝ) : ℂ) * Complex.exp ((((j : ℤ) - k : ℤ) * t : ℝ) * Complex.I) by push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum fun j _ =>
    (by fun_prop : Continuous fun t : ℝ => (p.coeff j * x ^ j) *
      (cos (((j : ℤ) - k : ℤ) * t) * (1 - cos t))).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, int_cos_mul]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsub : ({k, k + 1, k + 2} : Finset ℕ) ⊆ range M := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj; simp only [Finset.mem_range]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [Nat.add_sub_cancel]
    rw [ite_eq_right (by push_cast; omega), ite_eq_left (by push_cast; omega), ite_eq_left (by push_cast; omega),
      ite_eq_right (by push_cast; omega), ite_eq_left (by push_cast; omega)]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [ite_eq_right (by push_cast; omega), ite_eq_right (by push_cast; omega), mul_zero]

end QCat
