import QC.Fac
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The functions `v^p c_p(v)` decrease -/

open Set

namespace QCat

lemma hd_exp (v : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-v)) v := by
  simpa using (hasDerivAt_neg v).exp

lemma den_ne {v : ℝ} (hv : 0 < v) : 1 - Real.exp (-v) ≠ 0 := by linarith [exp_neg_lt hv]

lemma hd_c1 {v : ℝ} (hv : 0 < v) : HasDerivAt c1 (-c2 v) v := by
  have := (hd_exp v).div ((hd_exp v).const_sub 1) (den_ne hv)
  have h := den_ne hv
  refine HasDerivAt.congr_deriv this ?_
  rw [c2]; try simp only [Pi.pow_apply, Pi.mul_apply]
  try push_cast
  field_simp; ring
lemma hd_c2 {v : ℝ} (hv : 0 < v) : HasDerivAt c2 (-c3 v) v := by
  have h := den_ne hv
  have := (hd_exp v).div (((hd_exp v).const_sub 1).pow 2) (pow_ne_zero 2 h)
  refine HasDerivAt.congr_deriv this ?_
  rw [c3]; try simp only [Pi.pow_apply, Pi.mul_apply]
  try push_cast
  field_simp; ring
lemma hd_c3 {v : ℝ} (hv : 0 < v) : HasDerivAt c3 (-c4 v) v := by
  have h := den_ne hv
  have := ((hd_exp v).mul ((hd_exp v).const_add 1)).div (((hd_exp v).const_sub 1).pow 3) (pow_ne_zero 3 h)
  refine HasDerivAt.congr_deriv this ?_
  rw [c4]; try simp only [Pi.pow_apply, Pi.mul_apply]
  try push_cast
  field_simp; ring

macro "dv" : tactic => `(tactic| (
  try simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, id, show (2-1:ℕ) = 1 from rfl, show (3-1:ℕ) = 2 from rfl,
    show (1-1:ℕ) = 0 from rfl]
  try push_cast
  ring))

lemma mono_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hf x).deriv]; rw [interior_Ici] at hx; exact h x (le_of_lt hx))
  have := this (self_mem_Ici) hx hx
  rwa [h0] at this

lemma aux1 {v : ℝ} (hv : 0 ≤ v) : v * Real.exp (-v) ≤ 1 - Real.exp (-v) := by
  have h := Real.add_one_le_exp v
  have h2 : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-v)]

lemma aux2 {v : ℝ} (hv : 0 ≤ v) : 0 ≤ v * (1 + Real.exp (-v)) - 2 * (1 - Real.exp (-v)) := by
  refine mono_nonneg (f := fun v => v * (1 + Real.exp (-v)) - 2 * (1 - Real.exp (-v)))
    (f' := fun v => 1 - Real.exp (-v) - v * Real.exp (-v)) (fun x => ?_) (by simp)
    (fun x hx => by linarith [aux1 hx]) hv
  refine HasDerivAt.congr_deriv (((hasDerivAt_id x).mul ((hd_exp x).const_add 1)).sub (((hd_exp x).const_sub 1).const_mul 2)) ?_
  dv

lemma aux3 {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v * (1 + 4 * Real.exp (-v) + Real.exp (-v) ^ 2) - 3 * (1 - Real.exp (-v) ^ 2) := by
  have h1 : ∀ x, 0 ≤ x → 0 ≤ 1 + 4 * Real.exp (-x) - 5 * Real.exp (-x) ^ 2 - 4 * (x * Real.exp (-x)) - 2 * (x * Real.exp (-x) ^ 2) := by
    intro x hx
    refine mono_nonneg (f := fun x => 1 + 4 * Real.exp (-x) - 5 * Real.exp (-x) ^ 2 - 4 * (x * Real.exp (-x)) - 2 * (x * Real.exp (-x) ^ 2))
      (f' := fun v => 4 * Real.exp (-v) * (v * (1 + Real.exp (-v)) - 2 * (1 - Real.exp (-v)))) (fun x => ?_) (by norm_num)
      (fun x hx => mul_nonneg (by positivity) (aux2 hx)) hx
    refine HasDerivAt.congr_deriv ((((((hd_exp x).const_mul 4).const_add 1).sub (((hd_exp x).pow 2).const_mul 5)).sub
      (((hasDerivAt_id x).mul (hd_exp x)).const_mul 4)).sub (((hasDerivAt_id x).mul ((hd_exp x).pow 2)).const_mul 2)) ?_
    dv
  refine mono_nonneg (f := fun v => v * (1 + 4 * Real.exp (-v) + Real.exp (-v) ^ 2) - 3 * (1 - Real.exp (-v) ^ 2))
    (f' := fun x => 1 + 4 * Real.exp (-x) - 5 * Real.exp (-x) ^ 2 - 4 * (x * Real.exp (-x)) - 2 * (x * Real.exp (-x) ^ 2))
    (fun x => ?_) (by simp) h1 hv
  refine HasDerivAt.congr_deriv (((hasDerivAt_id x).mul ((((hd_exp x).const_mul 4).const_add 1).add ((hd_exp x).pow 2))).sub
    ((((hd_exp x).pow 2).const_sub 1).const_mul 3)) ?_
  dv

lemma anti_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (h : ∀ x, 0 < x → f' x ≤ 0) :
    AntitoneOn f (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => by rw [interior_Ioi] at hx; exact (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [interior_Ioi] at hx; rw [(hf x hx).deriv]; exact h x hx)

lemma k1_anti : AntitoneOn (fun v => v ^ 1 * c1 v) (Ioi 0) := by
  refine anti_of_deriv (f' := fun v => c1 v - v * c2 v) (fun x hx => ?_) fun x hx => ?_
  · refine HasDerivAt.congr_deriv (((hasDerivAt_id x).pow 1).mul (hd_c1 hx)) ?_
    dv
  · have h := den_ne hx
    have h2 := exp_neg_lt hx
    have h3 : 0 < 1 - Real.exp (-x) := by linarith
    have e : c1 x - x * c2 x = -(Real.exp (-x) * (x - (1 - Real.exp (-x))) / (1 - Real.exp (-x)) ^ 2) := by
      rw [c1, c2]; field_simp; ring
    have h4 : 0 ≤ x - (1 - Real.exp (-x)) := by linarith [Real.add_one_le_exp (-x)]
    rw [e]; simp only [Left.neg_nonpos_iff]; positivity

lemma k2_anti : AntitoneOn (fun v => v ^ 2 * c2 v) (Ioi 0) := by
  refine anti_of_deriv (f' := fun v => 2 * v * c2 v - v ^ 2 * c3 v) (fun x hx => ?_) fun x hx => ?_
  · refine HasDerivAt.congr_deriv (((hasDerivAt_id x).pow 2).mul (hd_c2 hx)) ?_
    dv
  · have h := den_ne hx
    have h2 := exp_neg_lt hx
    have h3 : 0 < 1 - Real.exp (-x) := by linarith
    have hx' : 0 < x := hx
    have e : 2 * x * c2 x - x ^ 2 * c3 x = -(x * Real.exp (-x) * (x * (1 + Real.exp (-x)) - 2 * (1 - Real.exp (-x))) / (1 - Real.exp (-x)) ^ 3) := by
      rw [c2, c3]; field_simp; ring
    have h4 := aux2 hx'.le
    rw [e]; simp only [Left.neg_nonpos_iff]; positivity

lemma k3_anti : AntitoneOn (fun v => v ^ 3 * c3 v) (Ioi 0) := by
  refine anti_of_deriv (f' := fun v => 3 * v ^ 2 * c3 v - v ^ 3 * c4 v) (fun x hx => ?_) fun x hx => ?_
  · refine HasDerivAt.congr_deriv (((hasDerivAt_id x).pow 3).mul (hd_c3 hx)) ?_
    dv
  · have h := den_ne hx
    have h2 := exp_neg_lt hx
    have h3 : 0 < 1 - Real.exp (-x) := by linarith
    have hx' : 0 < x := hx
    have e : 3 * x ^ 2 * c3 x - x ^ 3 * c4 x = -(x ^ 2 * Real.exp (-x) * (x * (1 + 4 * Real.exp (-x) + Real.exp (-x) ^ 2) - 3 * (1 - Real.exp (-x) ^ 2)) / (1 - Real.exp (-x)) ^ 4) := by
      rw [c3, c4]; field_simp; ring
    have h4 := aux3 hx'.le
    rw [e]; simp only [Left.neg_nonpos_iff]; positivity

lemma c_pos {v : ℝ} (hv : 0 < v) : 0 < c1 v ∧ 0 < c2 v ∧ 0 < c3 v ∧ 0 < c4 v := by
  have h0 := Real.exp_pos (-v)
  have h3 : 0 < 1 - Real.exp (-v) := by linarith [exp_neg_lt hv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [c1, c2, c3, c4] <;> positivity

lemma c4_eq {v : ℝ} (hv : 0 < v) : c4 v = c2 v + 6 * c2 v ^ 2 := by
  have h := den_ne hv
  rw [c4, c2]; field_simp; ring

/-- `v^2 c_2(v) ≤ 1` -/
lemma k2_le_one {v : ℝ} (hv : 0 < v) : v ^ 2 * c2 v ≤ 1 := by
  -- `v e^{-v/2} ≤ 1 - e^{-v}`
  have h3 : 0 < 1 - Real.exp (-v) := by linarith [exp_neg_lt hv]
  have key : v * Real.exp (-(v / 2)) ≤ 1 - Real.exp (-v) := by
    have h1 := Real.self_le_sinh_iff.2 (by positivity : (0:ℝ) ≤ v / 2)
    rw [Real.sinh_eq] at h1
    have e1 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(v / 2)) * Real.exp (-(v / 2)) = Real.exp (-v) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-(v / 2))]
  have e2 : Real.exp (-(v / 2)) ^ 2 = Real.exp (-v) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [c2, mul_div_assoc', div_le_one (by positivity), ← e2, ← mul_pow, e2]
  exact pow_le_pow_left₀ (by positivity) key 2

end QCat
