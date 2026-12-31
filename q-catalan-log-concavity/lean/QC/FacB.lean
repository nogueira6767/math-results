import QC.Fac
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.ZetaValues

/-! # One factor again, with the pole at `v = 0` taken out -/

open Finset Filter Topology

namespace QCat

/-- `1/(v + 2πi(r+1))` -/
noncomputable def w (v : ℝ) (r : ℕ) : ℂ := ((v : ℂ) + (2 * Real.pi * (r + 1) : ℝ) * Complex.I)⁻¹

lemma normSq_den (v : ℝ) (r : ℕ) : ‖(v : ℂ) + (2 * Real.pi * (r + 1) : ℝ) * Complex.I‖ ^ 2 =
    v ^ 2 + (2 * Real.pi * (r + 1)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

lemma den_pos (v : ℝ) (r : ℕ) : 0 < ‖(v : ℂ) + (2 * Real.pi * (r + 1) : ℝ) * Complex.I‖ := by
  have h := normSq_den v r
  have : 0 < (2 * Real.pi * (r + 1)) ^ 2 := by have := Real.pi_pos; positivity
  by_contra hc
  have h0 : ‖(v : ℂ) + (2 * Real.pi * (r + 1) : ℝ) * Complex.I‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
  rw [h0] at h; nlinarith [sq_nonneg v]

lemma norm_w_sq (v : ℝ) (r : ℕ) : ‖w v r‖ ^ 2 = 1 / (v ^ 2 + (2 * Real.pi * (r + 1)) ^ 2) := by
  rw [w, norm_inv, inv_pow, normSq_den, one_div]

lemma norm_w_le (v : ℝ) (r : ℕ) : ‖w v r‖ ≤ 1 / (2 * Real.pi) * (1 / (r + 1)) := by
  have hp := Real.pi_pos
  have h1 : 0 < 2 * Real.pi * ((r : ℝ) + 1) := by positivity
  rw [show 1 / (2 * Real.pi) * (1 / ((r : ℝ) + 1)) = 1 / (2 * Real.pi * (r + 1)) by field_simp]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_w_sq, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg v])

lemma sum_inv_sq : HasSum (fun r : ℕ => (1 / ((r : ℝ) + 1)) ^ 2) (Real.pi ^ 2 / 6) := by
  have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using this
lemma sum_inv_four : HasSum (fun r : ℕ => (1 / ((r : ℝ) + 1)) ^ 4) (Real.pi ^ 4 / 90) := by
  have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa using this

lemma summable_w (v : ℝ) (k : ℕ) (hk : 2 ≤ k) : Summable fun r => ‖w v r‖ ^ k := by
  have hp := Real.pi_pos
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (sum_inv_sq.summable.mul_left ((1 / (2 * Real.pi)) ^ k))
  have h1 : 1 / ((r : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  calc ‖w v r‖ ^ k ≤ (1 / (2 * Real.pi) * (1 / (r + 1))) ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_w_le v r) k
    _ = (1 / (2 * Real.pi)) ^ k * (1 / ((r : ℝ) + 1)) ^ k := mul_pow _ _ _
    _ ≤ _ := by gcongr ?_ * ?_; exact pow_le_pow_of_le_one (by positivity) h1 hk

lemma re_w (v : ℝ) (r : ℕ) : (w v r).re = v * ‖w v r‖ ^ 2 := by
  rw [w, Complex.inv_re, norm_inv, inv_pow, Complex.sq_norm]; simp [div_eq_mul_inv]

/-- one term of the logarithm -/
lemma log_pair {φ : ℝ} (hφ : 0 ≤ φ) {u : ℂ} (hu : φ * ‖u‖ < 1) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ φ ^ 4 * (‖u‖ ^ 4 / (2 * (1 - φ * ‖u‖))) ∧
    (1 - φ * Complex.I * u) * (1 - φ * Complex.I * (starRingEnd ℂ) u) =
      Complex.exp (-(φ * (2 * u.re) : ℝ) * Complex.I + (φ ^ 2 * (u ^ 2).re : ℝ) +
        (φ ^ 3 / 6 * (4 * (u ^ 3).re) : ℝ) * Complex.I + ρ) := by
  set z1 : ℂ := -(φ * Complex.I * u) with h1
  set z2 : ℂ := -(φ * Complex.I * (starRingEnd ℂ) u) with h2
  have n1 : ‖z1‖ = φ * ‖u‖ := by
    rw [h1, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg hφ, mul_one]
  have n2 : ‖z2‖ = φ * ‖u‖ := by
    rw [h2, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg hφ, mul_one, RCLike.norm_conj]
  have T : ∀ z : ℂ, Complex.logTaylor 4 z = z - z ^ 2 / 2 + z ^ 3 / 3 := by
    intro z; simp [Complex.logTaylor, sum_range_succ]; ring
  have b1 := Complex.norm_log_sub_logTaylor_le 3 (z := z1) (by rw [n1]; exact hu)
  have b2 := Complex.norm_log_sub_logTaylor_le 3 (z := z2) (by rw [n2]; exact hu)
  norm_num at b1 b2
  rw [T, n1] at b1
  rw [T, n2] at b2
  refine ⟨(Complex.log (1 + z1) - (z1 - z1 ^ 2 / 2 + z1 ^ 3 / 3)) +
    (Complex.log (1 + z2) - (z2 - z2 ^ 2 / 2 + z2 ^ 3 / 3)), ?_, ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    have : 1 - φ * ‖u‖ ≠ 0 := by linarith
    field_simp; ring
  · have e1 : ((u.re : ℝ) : ℂ) = (u + (starRingEnd ℂ) u) / 2 := by rw [Complex.add_conj]; push_cast; ring
    have e2 : (((u ^ 2).re : ℝ) : ℂ) = (u ^ 2 + (starRingEnd ℂ) u ^ 2) / 2 := by
      rw [← map_pow, Complex.add_conj]; push_cast; ring
    have e3 : (((u ^ 3).re : ℝ) : ℂ) = (u ^ 3 + (starRingEnd ℂ) u ^ 3) / 2 := by
      rw [← map_pow, Complex.add_conj]; push_cast; ring
    have key : (-(φ * (2 * u.re) : ℝ) * Complex.I + (φ ^ 2 * (u ^ 2).re : ℝ) +
        (φ ^ 3 / 6 * (4 * (u ^ 3).re) : ℝ) * Complex.I : ℂ) =
        (z1 - z1 ^ 2 / 2 + z1 ^ 3 / 3) + (z2 - z2 ^ 2 / 2 + z2 ^ 3 / 3) := by
      push_cast
      rw [e1, e2, e3, h1, h2]
      have I3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      ring_nf
      rw [I3, Complex.I_sq]; ring
    rw [key]
    have ne : ∀ z : ℂ, ‖z‖ < 1 → 1 + z ≠ 0 := fun z hz h => by
      have : z = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at hz; exact lt_irrefl _ hz
    rw [show ∀ A B C D : ℂ, A + B + (C - A + (D - B)) = C + D by intros; ring, Complex.exp_add,
      Complex.exp_log (ne _ (by rw [n1]; exact hu)), Complex.exp_log (ne _ (by rw [n2]; exact hu))]
    rw [h1, h2]; ring

lemma conj_den (v c : ℝ) : (starRingEnd ℂ) ((v : ℂ) + (c : ℂ) * Complex.I) = (v : ℂ) - (c : ℂ) * Complex.I := by
  simp [sub_eq_add_neg]

/-- the partial products of `sinh(z/2)/(z/2)` -/
noncomputable def T (z : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, (1 + z ^ 2 / ((2 * Real.pi * (j + 1) : ℝ) : ℂ) ^ 2)

lemma T_lim (z : ℂ) : Tendsto (fun n => z / 2 * T z n) atTop (𝓝 (Complex.sinh (z / 2))) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := (Complex.tendsto_euler_sin_prod (z * Complex.I / (2 * Real.pi))).mul_const (-Complex.I)
  have e : (Real.pi : ℂ) * (z * Complex.I / (2 * Real.pi)) = z / 2 * Complex.I := by field_simp
  rw [e, Complex.sin_mul_I] at h
  have e2 : Complex.sinh (z / 2) * Complex.I * -Complex.I = Complex.sinh (z / 2) := by
    linear_combination (-Complex.sinh (z / 2)) * Complex.I_sq
  rw [e2] at h
  refine h.congr fun n => ?_
  have e3 : ∏ j ∈ range n, ((1 : ℂ) - (z * Complex.I / (2 * Real.pi)) ^ 2 / ((j : ℂ) + 1) ^ 2) = T z n := by
    refine prod_congr rfl fun j _ => ?_
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    push_cast
    rw [div_pow, mul_pow z, Complex.I_sq]
    field_simp; ring
  rw [e3]
  linear_combination (-(z / 2) * T z n) * Complex.I_sq

lemma T_ratio {v φ : ℝ} (n : ℕ) : T (v - φ * Complex.I) n = T v n *
    ∏ r ∈ range n, ((1 - φ * Complex.I * w v r) * (1 - φ * Complex.I * (starRingEnd ℂ) (w v r))) := by
  rw [T, T, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  have hA : (v : ℂ) + (2 * Real.pi * (r + 1) : ℝ) * Complex.I ≠ 0 := norm_pos_iff.1 (den_pos v r)
  have hA' : (v : ℂ) - (2 * Real.pi * (r + 1) : ℝ) * Complex.I ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).2 hA
    rwa [conj_den] at this
  have ew : (starRingEnd ℂ) (w v r) = ((v : ℂ) - (2 * Real.pi * (r + 1) : ℝ) * Complex.I)⁻¹ := by
    rw [w, map_inv₀, conj_den]
  have hc : ((2 * Real.pi * (r + 1) : ℝ) : ℂ) ≠ 0 := by
    have : (2 * Real.pi * ((r : ℝ) + 1)) ≠ 0 := by have := Real.pi_pos; positivity
    exact_mod_cast this
  rw [ew, w]
  generalize ((2 * Real.pi * (r + 1) : ℝ) : ℂ) = c at *
  have hAA : ((v : ℂ) + c * Complex.I) * (v - c * Complex.I) = v ^ 2 + c ^ 2 := by
    linear_combination (-c ^ 2) * Complex.I_sq
  have e1 : (1 - φ * Complex.I * ((v : ℂ) + c * Complex.I)⁻¹) * (1 - φ * Complex.I * ((v : ℂ) - c * Complex.I)⁻¹) =
      ((v + c * Complex.I - φ * Complex.I) * (v - c * Complex.I - φ * Complex.I)) / (v ^ 2 + c ^ 2) := by
    have h1 : 1 - φ * Complex.I * ((v : ℂ) + c * Complex.I)⁻¹ = (v + c * Complex.I - φ * Complex.I) / (v + c * Complex.I) := by
      rw [sub_div, div_self hA]; rfl
    have h2 : 1 - φ * Complex.I * ((v : ℂ) - c * Complex.I)⁻¹ = (v - c * Complex.I - φ * Complex.I) / (v - c * Complex.I) := by
      rw [sub_div, div_self hA']; rfl
    rw [← hAA, h1, h2, div_mul_div_comm]
  have hne : (v : ℂ) ^ 2 + c ^ 2 ≠ 0 := by rw [← hAA]; exact mul_ne_zero hA hA'
  have e2 : ((v : ℂ) + c * Complex.I - φ * Complex.I) * (v - c * Complex.I - φ * Complex.I) =
      (v - φ * Complex.I) ^ 2 + c ^ 2 := by
    linear_combination (-c ^ 2) * Complex.I_sq
  rw [e1, e2]
  field_simp
  ring

/-- coefficients of the regular part -/
noncomputable def B1 (v : ℝ) : ℝ := ∑' r, 2 * (w v r).re
noncomputable def B2 (v : ℝ) : ℝ := ∑' r, ((w v r) ^ 2).re
noncomputable def B3 (v : ℝ) : ℝ := ∑' r, 4 * ((w v r) ^ 3).re

lemma summable_B1 (v : ℝ) : Summable fun r => 2 * (w v r).re := by
  simp_rw [re_w]
  exact ((summable_w v 2 le_rfl).mul_left v).mul_left 2
lemma summable_Bk (v : ℝ) {k : ℕ} (hk : 2 ≤ k) : Summable fun r => ((w v r) ^ k).re :=
  Summable.of_norm_bounded (summable_w v k hk) fun r => by
    rw [← norm_pow]; exact Complex.abs_re_le_norm _

/-- bound of the cubic coefficient -/
lemma abs_B3_le (v : ℝ) : |B3 v| ≤ 4 * ((1 / (2 * Real.pi)) ^ 3 * ((Real.pi ^ 2 / 6 + Real.pi ^ 4 / 90) / 2)) := by
  have hp := Real.pi_pos
  have h := (((sum_inv_sq.add sum_inv_four).div_const 2).mul_left ((1 / (2 * Real.pi)) ^ 3)).mul_left 4
  rw [B3, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h fun r => ?_
  rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 : ‖((w v r) ^ 3).re‖ ≤ ‖w v r‖ ^ 3 := by rw [← norm_pow]; exact Complex.abs_re_le_norm _
  refine h1.trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_w_le v r) 3).trans ?_)
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
  nlinarith [mul_nonneg (sq_nonneg (1 / ((r : ℝ) + 1))) (sq_nonneg (1 / ((r : ℝ) + 1) - 1))]

/-- the size of the remainder -/
noncomputable def DB (W Φ : ℝ) : ℝ := W ^ 4 / (2 * (1 - Φ * W)) +
  (1 / (2 * Real.pi)) ^ 4 * (Real.pi ^ 4 / 90 - 1) / (2 * (1 - Φ / (4 * Real.pi)))

lemma facB_raw {v φ Φ W : ℝ} (hv : 0 < v) (hφ : 0 ≤ φ) (hΦ : φ ≤ Φ) (hΦ4 : Φ < 4 * Real.pi) (hW0 : 0 ≤ W)
    (hW : 1 ≤ W ^ 2 * (v ^ 2 + 4 * Real.pi ^ 2)) (hΦW : Φ * W < 1) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ φ ^ 4 * DB W Φ ∧
    1 - Complex.exp (-v + φ * Complex.I) = ((1 - Real.exp (-v) : ℝ) : ℂ) * (1 - φ / v * Complex.I) *
      Complex.exp (-(φ * (B1 v - 1 / 2) : ℝ) * Complex.I + (φ ^ 2 * B2 v : ℝ) + (φ ^ 3 / 6 * B3 v : ℝ) * Complex.I + ρ) := by
  have hp := Real.pi_pos
  have w0 : ‖w v 0‖ ≤ W := by
    refine abs_le_of_sq_le_sq' ?_ hW0 |>.2
    rw [norm_w_sq]
    norm_num
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    linarith
  have wr : ∀ r, ‖w v (r + 1)‖ ≤ 1 / (2 * Real.pi) * (1 / ((r + 1 : ℕ) + 1)) := fun r => norm_w_le v (r + 1)
  have wr2 : ∀ r, ‖w v (r + 1)‖ ≤ 1 / (4 * Real.pi) := fun r => by
    refine (wr r).trans ?_
    rw [show 1 / (2 * Real.pi) * (1 / (((r + 1 : ℕ) : ℝ) + 1)) = 1 / (2 * Real.pi * (((r + 1 : ℕ) : ℝ) + 1)) by field_simp]
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    nlinarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  have hΦ0 : 0 ≤ Φ := hφ.trans hΦ
  have hq : 0 < 1 - Φ / (4 * Real.pi) := by
    have : Φ / (4 * Real.pi) < 1 := by rw [div_lt_one (by positivity)]; exact hΦ4
    linarith
  have lt1 : ∀ r, φ * ‖w v r‖ < 1 := by
    intro r
    rcases r with _ | r
    · exact lt_of_le_of_lt (mul_le_mul hΦ w0 (norm_nonneg _) hΦ0) hΦW
    · refine lt_of_le_of_lt (mul_le_mul hΦ (wr2 r) (norm_nonneg _) hΦ0) ?_
      rw [mul_one_div]; linarith
  choose ρ hρ1 hρ2 using fun r => log_pair hφ (lt1 r)
  set M : ℕ → ℝ := fun r => φ ^ 4 * (if r = 0 then W ^ 4 / (2 * (1 - Φ * W)) else
    (1 / (2 * Real.pi)) ^ 4 * (1 / ((r : ℝ) + 1)) ^ 4 / (2 * (1 - Φ / (4 * Real.pi)))) with hM
  have hMb : ∀ r, ‖ρ r‖ ≤ M r := by
    intro r
    refine (hρ1 r).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases r with _ | r
    · simp only [ite_true]
      have := mul_le_mul hΦ w0 (norm_nonneg _) hΦ0
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) w0 4) (by linarith) (by linarith)
    · simp only [Nat.succ_ne_zero, ite_false]
      have := mul_le_mul hΦ (wr2 r) (norm_nonneg _) hΦ0
      rw [mul_one_div] at this
      refine div_le_div₀ (by positivity) ?_ (by linarith) (by linarith)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (wr r) 4
  have hMs : HasSum M (φ ^ 4 * DB W Φ) := by
    refine HasSum.mul_left _ ?_
    rw [← hasSum_nat_add_iff' 1]
    have h4 := (hasSum_nat_add_iff' 1).2 sum_inv_four
    have h5 := (h4.mul_left ((1 / (2 * Real.pi)) ^ 4)).div_const (2 * (1 - Φ / (4 * Real.pi)))
    simp only [sum_range_one, Nat.succ_ne_zero, ite_false, ite_true, DB] at h5 ⊢
    convert h5 using 1
    norm_num
  have sρ : Summable ρ := Summable.of_norm_bounded hMs.summable hMb
  refine ⟨∑' r, ρ r, tsum_of_norm_bounded hMs hMb, ?_⟩
  have hs1 := ((Complex.hasSum_ofReal.2 ((summable_B1 v).hasSum.mul_left φ)).neg).mul_right Complex.I
  have hs2 := Complex.hasSum_ofReal.2 ((summable_Bk v le_rfl).hasSum.mul_left (φ ^ 2))
  have hs3 := (Complex.hasSum_ofReal.2 (((summable_Bk v (show 2 ≤ 3 by norm_num)).mul_left 4).hasSum.mul_left (φ ^ 3 / 6))).mul_right Complex.I
  have hs := ((hs1.add hs2).add hs3).add sρ.hasSum
  have hlim := (Complex.continuous_exp.tendsto _).comp hs.tendsto_sum_nat
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have l1 := T_lim (v - φ * Complex.I)
  have l2 := ((T_lim v).mul hlim).const_mul ((v - φ * Complex.I) / v)
  have hEq := tendsto_nhds_unique l1 (l2.congr fun n => by
    rw [T_ratio, Function.comp_apply, Complex.exp_sum, prod_congr rfl fun r _ => hρ2 r]
    field_simp)
  have hexp : ∀ z : ℂ, 1 - Complex.exp (-z) = 2 * Complex.exp (-(z / 2)) * Complex.sinh (z / 2) := by
    intro z
    rw [Complex.sinh, mul_div_assoc', mul_sub, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    rw [show -(z / 2) + z / 2 = 0 by ring, show -(z / 2) + -(z / 2) = -z by ring, Complex.exp_zero]; ring
  have h1 : (1 - Real.exp (-v) : ℝ) = 1 - Complex.exp (-(v : ℂ)) := by push_cast; rfl
  rw [show -(v : ℂ) + φ * Complex.I = -(v - φ * Complex.I) by ring, hexp, hEq, h1, hexp v]
  have e4 : Complex.exp (-((v - φ * Complex.I) / 2)) = Complex.exp (-(v / 2 : ℂ)) * Complex.exp (φ / 2 * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e4]
  have e5 : ∀ a b : ℂ, -(φ * (B1 v - 1 / 2) : ℝ) * Complex.I + a + b + ∑' r, ρ r =
      φ / 2 * Complex.I + (-((φ * B1 v : ℝ) : ℂ) * Complex.I + a + b + ∑' r, ρ r) := by
    intro a b; push_cast; ring
  rw [e5, Complex.exp_add ((φ : ℂ) / 2 * Complex.I)]
  have e6 : ((v : ℂ) - φ * Complex.I) / v = 1 - φ / v * Complex.I := by field_simp
  rw [e6]
  simp only [B1, B2, B3]
  ring

end QCat
