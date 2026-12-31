import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # One factor `1 - e^{-v + iφ}` near `φ = 0` -/

open Finset

namespace QCat

lemma step_bound {f f' : ℝ → ℂ} {C : ℝ} {k : ℕ} (h0 : f 0 = 0) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C * t ^ k) {u : ℝ} (hu : 0 ≤ u) : ‖f u‖ ≤ C / (k + 1) * u ^ (k + 1) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u)
    (B := fun t => C / (k + 1) * t ^ (k + 1)) (B' := fun t => C * t ^ k)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (by simp [h0]) (fun t => ?_) (fun t ht => hb t ht.1) ⟨hu, le_rfl⟩
  have := (hasDerivAt_pow (k + 1) t).const_mul (C / (k + 1))
  convert this using 1
  push_cast; field_simp

/-- third order Taylor bound for `e^{iu}` -/
lemma exp_I_taylor {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.exp (u * Complex.I) - 1 - u * Complex.I + u ^ 2 / 2 + u ^ 3 / 6 * Complex.I‖ ≤ u ^ 4 / 24 := by
  have hid : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => Complex.ofRealCLM.hasDerivAt
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) (Complex.exp (t * Complex.I) * Complex.I) t :=
    fun t => by simpa using ((hid t).mul_const Complex.I).cexp
  have b0 : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (t * Complex.I) - 1‖ ≤ 1 * t ^ 1 := by
    intro t ht
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
    rw [Real.norm_of_nonneg ht, mul_comm Complex.I] at this
    simpa using this
  have b1 : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (t * Complex.I) - 1 - t * Complex.I‖ ≤ 1 / 2 * t ^ 2 := by
    intro t ht
    have := step_bound (f := fun t : ℝ => Complex.exp (t * Complex.I) - 1 - t * Complex.I)
      (f' := fun t => (Complex.exp (t * Complex.I) - 1) * Complex.I) (C := 1) (k := 1) (by simp)
      (fun t => by
        convert ((he t).sub_const 1).sub ((hid t).mul_const Complex.I) using 1; ring)
      (fun t ht => by rw [norm_mul, Complex.norm_I, mul_one]; exact b0 t ht) ht
    norm_num at this ⊢; exact this
  have b2 : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (t * Complex.I) - 1 - t * Complex.I + t ^ 2 / 2‖ ≤ 1 / 6 * t ^ 3 := by
    intro t ht
    have := step_bound (f := fun t : ℝ => Complex.exp (t * Complex.I) - 1 - t * Complex.I + t ^ 2 / 2)
      (f' := fun t => (Complex.exp (t * Complex.I) - 1 - t * Complex.I) * Complex.I) (C := 1 / 2) (k := 2) (by simp)
      (fun t => by
        convert (((he t).sub_const 1).sub ((hid t).mul_const Complex.I)).add (((hid t).pow 2).div_const 2) using 1
        push_cast; linear_combination (-(t : ℂ)) * Complex.I_sq)
      (fun t ht => by rw [norm_mul, Complex.norm_I, mul_one]; exact b1 t ht) ht
    norm_num at this ⊢; exact this
  have := step_bound (f := fun t : ℝ => Complex.exp (t * Complex.I) - 1 - t * Complex.I + t ^ 2 / 2 + t ^ 3 / 6 * Complex.I)
      (f' := fun t => (Complex.exp (t * Complex.I) - 1 - t * Complex.I + t ^ 2 / 2) * Complex.I) (C := 1 / 6) (k := 3) (by simp)
      (fun t => by
        convert ((((he t).sub_const 1).sub ((hid t).mul_const Complex.I)).add (((hid t).pow 2).div_const 2)).add
          ((((hid t).pow 3).div_const 6).mul_const Complex.I) using 1
        push_cast; linear_combination (-(t : ℂ)) * Complex.I_sq)
      (fun t ht => by rw [norm_mul, Complex.norm_I, mul_one]; exact b2 t ht) hu
  norm_num at this ⊢
  linarith

/-- `∑ l^(p-1) e^{-lv}` for `p = 1,2,3,4` -/
noncomputable def c1 (v : ℝ) : ℝ := Real.exp (-v) / (1 - Real.exp (-v))
noncomputable def c2 (v : ℝ) : ℝ := Real.exp (-v) / (1 - Real.exp (-v)) ^ 2
noncomputable def c3 (v : ℝ) : ℝ := Real.exp (-v) * (1 + Real.exp (-v)) / (1 - Real.exp (-v)) ^ 3
noncomputable def c4 (v : ℝ) : ℝ :=
  Real.exp (-v) * (1 + 4 * Real.exp (-v) + Real.exp (-v) ^ 2) / (1 - Real.exp (-v)) ^ 4

lemma exp_neg_lt {v : ℝ} (hv : 0 < v) : Real.exp (-v) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith

lemma choose_two_cast (l : ℕ) : (((l + 2).choose 2 : ℕ) : ℝ) * 2 = (l + 2) * (l + 1) := by
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (l + 2) 2
  simp [Nat.descFactorial, Nat.factorial] at h3
  have h2 : (l + 2).choose 2 * 2 = (l + 2) * (l + 1) := by nlinarith
  exact_mod_cast h2

section sums
variable {y : ℝ} (h0 : 0 < y) (h1 : y < 1)
include h0 h1

lemma sum0 : HasSum (fun l : ℕ => y ^ (l + 1)) (y / (1 - y)) := by
  have := (hasSum_geometric_of_lt_one h0.le h1).mul_left y
  simpa [pow_succ', div_eq_mul_inv] using this

lemma sumC (k : ℕ) : HasSum (fun l : ℕ => ((l + k).choose k : ℝ) * y ^ l) (1 / (1 - y) ^ (k + 1)) :=
  hasSum_choose_mul_geometric_of_norm_lt_one k (by rw [Real.norm_of_nonneg h0.le]; exact h1)

lemma sum1 : HasSum (fun l : ℕ => ((l : ℝ) + 1) * y ^ (l + 1)) (y / (1 - y) ^ 2) := by
  have := (sumC h0 h1 1).mul_left y
  convert this using 1
  · ext l; rw [Nat.choose_one_right]; push_cast; ring
  · ring

lemma sum2 : HasSum (fun l : ℕ => ((l : ℝ) + 1) ^ 2 * y ^ (l + 1)) (y * (1 + y) / (1 - y) ^ 3) := by
  have := ((sumC h0 h1 2).mul_left (2 * y)).sub ((sumC h0 h1 1).mul_left y)
  convert this using 1
  · ext l; rw [Nat.choose_one_right]; push_cast
    linear_combination (-(y * y ^ l)) * choose_two_cast l
  · have : (1 - y) ≠ 0 := by linarith
    field_simp; ring

lemma sum3 : HasSum (fun l : ℕ => ((l : ℝ) + 1) ^ 3 * y ^ (l + 1)) (y * (1 + 4 * y + y ^ 2) / (1 - y) ^ 4) := by
  have := (((sumC h0 h1 3).mul_left (6 * y)).sub ((sumC h0 h1 2).mul_left (6 * y))).add ((sumC h0 h1 1).mul_left y)
  convert this using 1
  · ext l
    have e3 : (((l + 3).choose 3 : ℕ) : ℝ) * 6 = (l + 3) * (l + 2) * (l + 1) := by
      have := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ l + 3 by omega)
      have h2 : (l + 3).choose 3 * 6 = (l + 3) * (l + 2) * (l + 1) := by
        have h3 := Nat.descFactorial_eq_factorial_mul_choose (l + 3) 3
        simp [Nat.descFactorial, Nat.factorial] at h3
        nlinarith
      exact_mod_cast h2
    have e2 := choose_two_cast l
    rw [Nat.choose_one_right]
    push_cast
    linear_combination (-(y * y ^ l)) * e3 + (3 * (y * y ^ l)) * e2
  · have : (1 - y) ≠ 0 := by linarith
    field_simp; ring
end sums

/-- expansion of one factor -/
lemma facA {v φ : ℝ} (hv : 0 < v) (hφ : 0 ≤ φ) : ∃ ρ : ℂ, ‖ρ‖ ≤ φ ^ 4 / 24 * c4 v ∧
    1 - Complex.exp (-v + φ * Complex.I) = ((1 - Real.exp (-v) : ℝ) : ℂ) *
      Complex.exp (-(φ * c1 v : ℝ) * Complex.I + (φ ^ 2 / 2 * c2 v : ℝ) + (φ ^ 3 / 6 * c3 v : ℝ) * Complex.I + ρ) := by
  set y := Real.exp (-v) with hy
  have h0 : 0 < y := Real.exp_pos _
  have h1 : y < 1 := exp_neg_lt hv
  have ez : Complex.exp (-v + φ * Complex.I) = y * Complex.exp (φ * Complex.I) := by
    rw [Complex.exp_add, hy]; push_cast; rfl
  set z : ℂ := y * Complex.exp (φ * Complex.I) with hz
  have nz : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg h0.le]; exact h1
  have ny : ‖(y : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg h0.le]; exact h1
  have s1 := (Complex.hasSum_taylorSeries_neg_log' nz).sub (Complex.hasSum_taylorSeries_neg_log' ny)
  have t0 := (Complex.hasSum_ofReal.2 (sum0 h0 h1)).mul_left (φ * Complex.I)
  have t1 := (Complex.hasSum_ofReal.2 (sum1 h0 h1)).mul_left ((φ : ℂ) ^ 2 / 2)
  have t2 := (Complex.hasSum_ofReal.2 (sum2 h0 h1)).mul_left ((φ : ℂ) ^ 3 / 6 * Complex.I)
  have s2 := ((s1.sub t0).add t1).add t2
  have t3 := (sum3 h0 h1).mul_left (φ ^ 4 / 24)
  set R : ℂ := -Complex.log (1 - z) - -Complex.log (1 - y) - φ * Complex.I * ((y / (1 - y) : ℝ) : ℂ) +
    (φ : ℂ) ^ 2 / 2 * ((y / (1 - y) ^ 2 : ℝ) : ℂ) + (φ : ℂ) ^ 3 / 6 * Complex.I * ((y * (1 + y) / (1 - y) ^ 3 : ℝ) : ℂ) with hR
  have hb : ‖R‖ ≤ φ ^ 4 / 24 * c4 v := by
    refine s2.norm_le_of_bounded t3 fun l => ?_
    have hu : 0 ≤ ((l : ℝ) + 1) * φ := by positivity
    have key := exp_I_taylor hu
    have e : z ^ (l + 1) / (l + 1) - (y : ℂ) ^ (l + 1) / (l + 1) - φ * Complex.I * ((y ^ (l + 1) : ℝ) : ℂ) +
        (φ : ℂ) ^ 2 / 2 * ((((l : ℝ) + 1) * y ^ (l + 1) : ℝ) : ℂ) +
        (φ : ℂ) ^ 3 / 6 * Complex.I * ((((l : ℝ) + 1) ^ 2 * y ^ (l + 1) : ℝ) : ℂ) =
        ((y ^ (l + 1) / (l + 1) : ℝ) : ℂ) * (Complex.exp ((((l : ℝ) + 1) * φ : ℝ) * Complex.I) - 1 -
          (((l : ℝ) + 1) * φ : ℝ) * Complex.I + ((((l : ℝ) + 1) * φ : ℝ) : ℂ) ^ 2 / 2 +
          ((((l : ℝ) + 1) * φ : ℝ) : ℂ) ^ 3 / 6 * Complex.I) := by
      have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
      have hp : z ^ (l + 1) = (y : ℂ) ^ (l + 1) * Complex.exp ((((l : ℝ) + 1) * φ : ℝ) * Complex.I) := by
        rw [hz, mul_pow, ← Complex.exp_natCast_mul]; congr 2; push_cast; ring
      rw [hp]; push_cast; field_simp
    rw [e, norm_mul, Complex.norm_of_nonneg (by positivity)]
    calc _ ≤ y ^ (l + 1) / (l + 1) * ((((l : ℝ) + 1) * φ) ^ 4 / 24) := by gcongr
      _ = _ := by field_simp
  refine ⟨-R, by rwa [norm_neg], ?_⟩
  have hz1 : 1 - z ≠ 0 := fun h => by
    rw [sub_eq_zero] at h; rw [← h, norm_one] at nz; exact lt_irrefl _ nz
  have hy1 : (1 - y : ℂ) ≠ 0 := by
    have : (1 - y : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  rw [ez, show -(φ * c1 v : ℝ) * Complex.I + (φ ^ 2 / 2 * c2 v : ℝ) + (φ ^ 3 / 6 * c3 v : ℝ) * Complex.I + -R =
    Complex.log (1 - z) - Complex.log (1 - y) by
      rw [hR, c1, c2, c3, ← hy]; push_cast; ring, Complex.exp_sub, Complex.exp_log hz1, Complex.exp_log hy1]
  push_cast
  field_simp

end QCat
