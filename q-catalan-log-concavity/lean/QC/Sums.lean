import QC.Mono
import QC.FacB
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sums over the factors, compared with integrals -/

open Set MeasureTheory Finset

namespace QCat

lemma int_pow_exp (p : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => v ^ p * Real.exp (-(a * v))) (Ioi 0) ∧
    ∫ v in Ioi (0:ℝ), v ^ p * Real.exp (-(a * v)) = p.factorial / a ^ (p + 1) := by
  have h2 : ∀ t ∈ Ioi (0:ℝ), t ^ ((p : ℕ) : ℝ) * Real.exp (-a * t ^ (1:ℝ)) = t ^ p * Real.exp (-(a * t)) := by
    intro t _; rw [Real.rpow_natCast, Real.rpow_one, neg_mul]
  have hp : (-1 : ℝ) < (p : ℝ) := by have : (0:ℝ) ≤ p := by positivity
                                     linarith
  constructor
  · exact (integrableOn_rpow_mul_exp_neg_mul_rpow hp one_pos ha).congr_fun h2 measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi h2, integral_rpow_mul_exp_neg_mul_rpow one_pos hp ha]
    rw [neg_div, div_one, div_one, Real.Gamma_nat_eq_factorial, Real.rpow_neg ha.le]
    rw [show (p : ℝ) + 1 = ((p + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    ring

/-- `∫_0^∞ v^p ∑ (l+1)^(p-1) e^{-(l+1)v} dv = p! π²/6` -/
lemma int_c {f : ℝ → ℝ} (p : ℕ) (hp : 1 ≤ p)
    (hf : ∀ v : ℝ, 0 < v → HasSum (fun l : ℕ => ((l : ℝ) + 1) ^ (p - 1) * Real.exp (-v) ^ (l + 1)) (f v)) :
    IntegrableOn (fun v => v ^ p * f v) (Ioi 0) ∧ ∫ v in Ioi (0:ℝ), v ^ p * f v = p.factorial * (Real.pi ^ 2 / 6) := by
  set Fl : ℕ → ℝ → ℝ := fun l v => ((l : ℝ) + 1) ^ (p - 1) * (v ^ p * Real.exp (-(((l : ℝ) + 1) * v))) with hFl
  have i1 : ∀ l, IntegrableOn (Fl l) (Ioi 0) := fun l => (int_pow_exp p (by positivity)).1.const_mul _
  have i2 : ∀ l, ∫ v in Ioi (0:ℝ), Fl l v = p.factorial * (1 / ((l : ℝ) + 1)) ^ 2 := by
    intro l
    rw [hFl]; simp only
    rw [integral_const_mul, (int_pow_exp p (by positivity)).2]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have : (l : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have i3 : ∀ l, ∫ v in Ioi (0:ℝ), ‖Fl l v‖ = p.factorial * (1 / ((l : ℝ) + 1)) ^ 2 := by
    intro l
    rw [← i2 l]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv : 0 < v := hv
    exact Real.norm_of_nonneg (by positivity)
  have hs := sum_inv_sq.mul_left (p.factorial : ℝ)
  have H := hasSum_integral_of_summable_integral_norm i1 (by simp_rw [i3]; exact hs.summable)
  simp_rw [i2] at H
  have e := H.unique hs
  have e2 : ∀ v ∈ Ioi (0:ℝ), ∑' l, Fl l v = v ^ p * f v := by
    intro v hv
    have := (hf v hv).mul_left (v ^ p)
    rw [← this.tsum_eq]
    refine tsum_congr fun l => ?_
    rw [hFl]; simp only
    rw [← Real.exp_natCast_mul, show ((l + 1 : ℕ) : ℝ) * -v = -(((l : ℝ) + 1) * v) by push_cast; ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2] at e
  refine ⟨?_, e⟩
  by_contra hc
  rw [integral_undef hc] at e
  have : (0:ℝ) < p.factorial * (Real.pi ^ 2 / 6) := by have := Real.pi_pos; positivity
  linarith

lemma y01 {v : ℝ} (hv : 0 < v) : 0 < Real.exp (-v) ∧ Real.exp (-v) < 1 := ⟨Real.exp_pos _, exp_neg_lt hv⟩

lemma int1 : IntegrableOn (fun v => v ^ 1 * c1 v) (Ioi 0) ∧
    ∫ v in Ioi (0:ℝ), v ^ 1 * c1 v = (1).factorial * (Real.pi ^ 2 / 6) := int_c (f := c1) 1 le_rfl fun v hv => by simpa [c1] using sum0 (y01 hv).1 (y01 hv).2
lemma int2 : IntegrableOn (fun v => v ^ 2 * c2 v) (Ioi 0) ∧
    ∫ v in Ioi (0:ℝ), v ^ 2 * c2 v = (2).factorial * (Real.pi ^ 2 / 6) := int_c (f := c2) 2 (by norm_num) fun v hv => by simpa [c2] using sum1 (y01 hv).1 (y01 hv).2
lemma int3 : IntegrableOn (fun v => v ^ 3 * c3 v) (Ioi 0) ∧
    ∫ v in Ioi (0:ℝ), v ^ 3 * c3 v = (3).factorial * (Real.pi ^ 2 / 6) := int_c (f := c3) 3 (by norm_num) fun v hv => sum2 (y01 hv).1 (y01 hv).2
lemma int4 : IntegrableOn (fun v => v ^ 4 * c4 v) (Ioi 0) ∧
    ∫ v in Ioi (0:ℝ), v ^ 4 * c4 v = (4).factorial * (Real.pi ^ 2 / 6) := int_c (f := c4) 4 (by norm_num) fun v hv => sum3 (y01 hv).1 (y01 hv).2

/-- a sum below an integral -/
lemma sum_le_int {h : ℝ → ℝ} {b : ℕ → ℝ} {s : ℝ} (hs : 0 < s) (hi : IntegrableOn h (Ioi 0)) (h0 : ∀ v, 0 < v → 0 ≤ h v)
    (hb : ∀ k : ℕ, ∀ v, k * s < v → v ≤ (k + 1) * s → b k ≤ h v) (N : ℕ) :
    s * ∑ k ∈ range N, b k ≤ ∫ v in Ioi 0, h v := by
  have key : ∀ N : ℕ, s * ∑ k ∈ range N, b k ≤ ∫ v in Ioc 0 (N * s), h v := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hN : (0:ℝ) ≤ N * s := by positivity
      have hle : (N : ℝ) * s ≤ (N + 1) * s := by nlinarith
      have hsub : Ioc ((N : ℝ) * s) ((N + 1) * s) ⊆ Ioi 0 := fun v hv => lt_of_le_of_lt hN hv.1
      rw [sum_range_succ, mul_add]
      push_cast
      rw [← Ioc_union_Ioc_eq_Ioc hN hle, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set hsub)]
      refine add_le_add ih ?_
      have h2 : ∫ v in Ioc ((N : ℝ) * s) ((N + 1) * s), b N = s * b N := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul]; ring
      rw [← h2]
      exact setIntegral_mono_on (by simp) (hi.mono_set hsub) measurableSet_Ioc fun v hv => hb N v hv.1 hv.2
  refine (key N).trans (setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall fun v hv => hv.1))
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv => h0 v hv)

end QCat
