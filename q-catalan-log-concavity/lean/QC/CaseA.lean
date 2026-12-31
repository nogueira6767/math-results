import QC.FarA
import QC.Core

/-! # Positivity of the integral when `n s ≥ 3.5` -/

open Set Finset MeasureTheory

namespace QCat

/-- the near bound as a multiple of the main term -/
lemma near_ratio {X X' κ q Y2 Δ r : ℝ} (hX : 0 < X) (hκ : 0 < κ) (hX' : κ * X ≤ X') (hq : 0 ≤ q) (hqκ : 1 ≤ q ^ 2 * κ)
    (hΔ : 0 ≤ Δ) (hr : 0 < r) :
    √(Real.pi / X) / (8 * X) * (1 - (1 / (8 * X) + 105 / (8 * X ^ 3) * (Y2 / 2 + 1 / r ^ 6) + 15 * Δ * q / (4 * X ^ 2 * κ ^ 3))) ≤
    mom 1 X / 2 - mom 2 X / 24 - Y2 / 4 * mom 4 X - Δ / 2 * mom 3 X' - mom 4 X / (2 * r ^ 6) := by
  have hX'0 : 0 < X' := lt_of_lt_of_le (by positivity) hX'
  rw [mom1 hX, mom2 hX, mom4 hX, mom3 hX'0]
  have hs : √(Real.pi / X') ≤ q * √(Real.pi / X) := by
    rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg q)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hX'0]
    have hp := Real.pi_pos
    calc Real.pi ≤ (q ^ 2 * κ) * Real.pi := by nlinarith
      _ = q ^ 2 * (Real.pi / X) * (κ * X) := by field_simp
      _ ≤ _ := by gcongr
  have h3 : √(Real.pi / X') / 2 * (15 / (8 * X' ^ 3)) ≤ q * √(Real.pi / X) / 2 * (15 / (8 * (κ * X) ^ 3)) := by
    gcongr
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Δ / 2 by positivity)
  refine le_trans (le_of_eq ?_) (sub_le_sub_right (sub_le_sub_left h4 _) _)
  field_simp
  ring

/-- `y^p e^{-c y}` decreases once `c y ≥ p` -/
lemma pow_exp_le {s s0 c : ℝ} {p : ℕ} (hs : 0 < s) (h : s ≤ s0) (hc : p * s0 ≤ c) :
    (1 / s) ^ p * Real.exp (-c / s) ≤ (1 / s0) ^ p * Real.exp (-c / s0) := by
  have h0 : 0 < s0 := hs.trans_le h
  set r := s0 / s with hr
  have r1 : 1 ≤ r := by rw [hr, le_div_iff₀ hs]; linarith
  have e1 : r ^ p ≤ Real.exp (p * (r - 1)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (r - 1)]) p
  have e2 : (p : ℝ) * (r - 1) ≤ c / s0 * (r - 1) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rwa [le_div_iff₀ h0]
  have e3 : -c / s = -c / s0 - c / s0 * (r - 1) := by rw [hr]; field_simp; ring
  have e4 : 1 / s = 1 / s0 * r := by rw [hr]; field_simp
  rw [e3, e4, mul_pow, Real.exp_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_left (e1.trans (Real.exp_le_exp.2 e2)) (Real.exp_pos _).le

lemma gf_cont (m : ℕ) (s : ℝ) : Continuous (gf m s) := by
  unfold gf
  refine Continuous.div_const (Continuous.mul ?_ (by fun_prop)) _
  exact (Polynomial.continuous_aeval _).comp (by fun_prop)

lemma far_piece {g : ℝ → ℂ} (hg : Continuous g) {a b E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hE : ∀ t, a ≤ t → t ≤ b → ‖g t‖ ≤ E) :
    ∫ t in a..b, ‖g t‖ * (1 - Real.cos t) ≤ E * ((b ^ 3 - a ^ 3) / 6) := by
  have h : ∫ t in a..b, ‖g t‖ * (1 - Real.cos t) ≤ ∫ t in a..b, E / 2 * t ^ 2 := by
    refine intervalIntegral.integral_mono_on hab ((hg.norm.mul (by fun_prop)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => E / 2 * t ^ 2).intervalIntegrable _ _) fun t ht => ?_
    have h1 := hE t ht.1 ht.2
    have h2 : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
    have h3 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
    calc _ ≤ E * (t ^ 2 / 2) := mul_le_mul h1 h2 h3 ((norm_nonneg _).trans h1)
      _ = _ := by ring
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

/-- pointwise bound from `t ≥ α s` on -/
lemma gA_pt {m : ℕ} {s α ν ε : ℝ} (hs : 0 < s) (hs40 : s ≤ 1 / 40) (hα : 0 < α) (hα2 : α ≤ 2)
    (hν : 4 / (Real.exp (((m + 1 : ℕ) : ℝ) * s) - 1) ≤ ν) {t : ℝ} (h1 : α * s ≤ t) (h2 : t ≤ Real.pi)
    (hε : 1 - Real.cos t ≤ ε) :
    ‖gf m s t‖ ≤ Real.exp ε * Real.exp (-(0.97 * α ^ 2 / (1 + 0.97 * α ^ 2) - ν) / s) := by
  have hc2 : (1 - s) / s ^ 2 ≤ c2 s := by
    rw [c2]
    have a1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    have a2 : 0 < 1 - Real.exp (-s) := by linarith [exp_neg_lt hs]
    refine div_le_div₀ (Real.exp_pos _).le a1 (by positivity) (pow_le_pow_left₀ a2.le (by linarith) 2)
  have hα0 : 0 < α * s := by positivity
  have hαs : α * s ≤ 0.05 := by nlinarith
  have hcos : (α * s) ^ 2 / 2 * 0.9997 ≤ 1 - Real.cos t := by
    have b1 := Real.cos_le_cos_of_nonneg_of_le_pi hα0.le h2 h1
    have b2 := Real.cos_le_one_sub_sq_div_two_add_pow_four (α * s)
    have b3 : (α * s) ^ 4 ≤ 0.0025 * (α * s) ^ 2 := by
      have : (α * s) ^ 2 ≤ 0.0025 := by nlinarith
      nlinarith [sq_nonneg (α * s)]
    have b4 := sq_nonneg (α * s)
    linarith
  have hY : 0.97 * α ^ 2 ≤ 2 * c2 s * (1 - Real.cos t) := by
    have hs2 : 0 < s ^ 2 := by positivity
    have c : 0 ≤ (1 - s) / s ^ 2 := div_nonneg (by linarith) hs2.le
    calc 0.97 * α ^ 2 ≤ 2 * ((1 - s) / s ^ 2) * ((α * s) ^ 2 / 2 * 0.9997) := by
          rw [show 2 * ((1 - s) / s ^ 2) * ((α * s) ^ 2 / 2 * 0.9997) = α ^ 2 * ((1 - s) * 0.9997) by field_simp]
          nlinarith [sq_nonneg α]
      _ ≤ _ := by
          have c0 : 0 ≤ c2 s := c.trans hc2
          gcongr
  refine (gf_farA hs (by positivity) hY).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := div_le_div_of_nonneg_right hν hs.le
  have e : -(0.97 * α ^ 2 / (1 + 0.97 * α ^ 2) - ν) / s = ν / s - 0.97 * α ^ 2 / (1 + 0.97 * α ^ 2) / s := by ring
  rw [e]; linarith

lemma farA_int {m : ℕ} {s s0 ν : ℝ} {E1 E2 E3 E4 E5 : ℝ} (hs : 0 < s) (hss : s ≤ s0) (hs40 : s0 ≤ 1 / 40)
    (hν : 4 / (Real.exp (((m + 1 : ℕ) : ℝ) * s) - 1) ≤ ν) (hν2 : 2 * s0 ≤ 0.1951 - ν)
    (hE1 : Real.exp (-(0.1951 - ν) / s0) ≤ E1) (hE2 : Real.exp (-(0.2588 - ν) / s0) ≤ E2)
    (hE3 : Real.exp (-(0.3529 - ν) / s0) ≤ E3) (hE4 : Real.exp (-(0.6024 - ν) / s0) ≤ E4)
    (hE5 : Real.exp (-(0.795 - ν) / s0) ≤ E5) (hν5 : 5 * s0 ≤ 0.795 - ν) :
    ∫ t in (0.5 * s)..Real.pi, ‖gf m s t‖ * (1 - Real.cos t) ≤
      s ^ 5 * (1.01 * (0.01517 * E1 + 0.03432 * E2 + 0.2553 * E3 + 1.0079 * E4) * (1 / s0) ^ 2 + 38.31 * E5 * (1 / s0) ^ 5) := by
  have hp := Real.pi_pos
  have hs0 : 0 < s0 := hs.trans_le hss
  have s40 : s ≤ 1 / 40 := hss.trans hs40
  -- the far part
  have hcg := gf_cont m s
  have small : ∀ t, 0 ≤ t → t ≤ 2 * s → 1 - Real.cos t ≤ 0.00125 := fun t h0 h1 => by
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    have : t ^ 2 ≤ 0.05 ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
    linarith
  have e101 : Real.exp 0.00125 ≤ 1.01 := by
    have := Real.exp_one_lt_d9
    have h1 := Real.exp_bound_div_one_sub_of_interval (x := 0.00125) (by norm_num) (by norm_num)
    refine h1.trans (by norm_num)
  have e2 : Real.exp 2 ≤ 7.3891 := by
    have h := Real.exp_one_lt_d9
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc _ ≤ (2.7182818286:ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h.le 2
      _ ≤ _ := by norm_num
  have h2π : 2 * s ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have Wm : ∀ α w : ℝ, w ≤ 0.97 * α ^ 2 / (1 + 0.97 * α ^ 2) →
      Real.exp (-(0.97 * α ^ 2 / (1 + 0.97 * α ^ 2) - ν) / s) ≤ Real.exp (-(w - ν) / s) := fun α w h => by
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hs.le)
  have piece : ∀ α β w E : ℝ, 0 < α → α ≤ β → β ≤ 2 → w ≤ 0.97 * α ^ 2 / (1 + 0.97 * α ^ 2) → 0.1951 ≤ w →
      Real.exp (-(w - ν) / s0) ≤ E →
      ∫ t in (α * s)..(β * s), ‖gf m s t‖ * (1 - Real.cos t) ≤ s ^ 5 * (1.01 * E * ((β ^ 3 - α ^ 3) / 6) * (1 / s0) ^ 2) := by
    intro α β w E h0 h1 h2 hw hw2 hE
    have := far_piece hcg (a := α * s) (b := β * s) (E := 1.01 * Real.exp (-(w - ν) / s)) (by positivity) (by gcongr)
      fun t a b => by
        have ht0 : 0 ≤ t := le_trans (by positivity) a
        have ht2 : t ≤ 2 * s := b.trans (by gcongr)
        refine (gA_pt hs s40 h0 (h1.trans h2) hν a (ht2.trans h2π) (small t ht0 ht2)).trans ?_
        exact mul_le_mul e101 (Wm α w hw) (Real.exp_pos _).le (by norm_num)
    refine this.trans ?_
    have h3 := pow_exp_le (p := 2) (c := w - ν) hs hss (by push_cast; linarith)
    have h4 : (1 / s) ^ 2 * Real.exp (-(w - ν) / s) ≤ (1 / s0) ^ 2 * E := h3.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    have hβ : 0 ≤ (β ^ 3 - α ^ 3) / 6 := by
      have := pow_le_pow_left₀ h0.le h1 3; linarith
    calc 1.01 * Real.exp (-(w - ν) / s) * (((β * s) ^ 3 - (α * s) ^ 3) / 6)
        = s ^ 5 * (1.01 * ((β ^ 3 - α ^ 3) / 6) * ((1 / s) ^ 2 * Real.exp (-(w - ν) / s))) := by field_simp
      _ ≤ s ^ 5 * (1.01 * ((β ^ 3 - α ^ 3) / 6) * ((1 / s0) ^ 2 * E)) := by gcongr
      _ = _ := by ring
  have p1 := piece 0.5 0.6 0.1951 E1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE1
  have p2 := piece 0.6 0.75 0.2588 E2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE2
  have p3 := piece 0.75 1.25 0.3529 E3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE3
  have p4 := piece 1.25 2 0.6024 E4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE4
  have p5 : ∫ t in (2 * s)..Real.pi, ‖gf m s t‖ * (1 - Real.cos t) ≤ s ^ 5 * (38.31 * E5 * (1 / s0) ^ 5) := by
    have := far_piece hcg (a := 2 * s) (b := Real.pi) (E := 7.3891 * Real.exp (-(0.795 - ν) / s)) (by positivity) h2π
      fun t a b => by
        refine (gA_pt (α := 2) (ε := 2) hs s40 (by norm_num) le_rfl hν a b (by linarith [Real.neg_one_le_cos t])).trans ?_
        exact mul_le_mul e2 (Wm 2 0.795 (by norm_num)) (Real.exp_pos _).le (by norm_num)
    refine this.trans ?_
    have h3 := pow_exp_le (p := 5) (c := 0.795 - ν) hs hss (by push_cast; linarith)
    have h4 : (1 / s) ^ 5 * Real.exp (-(0.795 - ν) / s) ≤ (1 / s0) ^ 5 * E5 := h3.trans (mul_le_mul_of_nonneg_left hE5 (by positivity))
    have hpi3 : Real.pi ^ 3 ≤ 31.1 := by
      have := pow_le_pow_left₀ hp.le Real.pi_lt_d4.le 3
      refine this.trans (by norm_num)
    have h5 : (Real.pi ^ 3 - (2 * s) ^ 3) / 6 ≤ 31.1 / 6 := by have : 0 < (2 * s) ^ 3 := by positivity
                                                               linarith
    calc 7.3891 * Real.exp (-(0.795 - ν) / s) * ((Real.pi ^ 3 - (2 * s) ^ 3) / 6)
        ≤ 7.3891 * Real.exp (-(0.795 - ν) / s) * (31.1 / 6) := by gcongr
      _ = s ^ 5 * (7.3891 * 31.1 / 6 * ((1 / s) ^ 5 * Real.exp (-(0.795 - ν) / s))) := by field_simp
      _ ≤ s ^ 5 * (38.31 * ((1 / s0) ^ 5 * E5)) := by
          have : 0 ≤ (1 / s) ^ 5 * Real.exp (-(0.795 - ν) / s) := by positivity
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (by norm_num) h4 this (by norm_num)
      _ = _ := by ring
  have ic : ∀ a b : ℝ, IntervalIntegrable (fun t => ‖gf m s t‖ * (1 - Real.cos t)) volume a b := fun a b =>
    (hcg.norm.mul (by fun_prop)).intervalIntegrable _ _
  have hfar : ∫ t in (0.5 * s)..Real.pi, ‖gf m s t‖ * (1 - Real.cos t) ≤
      s ^ 5 * (1.01 * (0.01517 * E1 + 0.03432 * E2 + 0.2553 * E3 + 1.0079 * E4) * (1 / s0) ^ 2 + 38.31 * E5 * (1 / s0) ^ 5) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (ic _ (0.6 * s)) (ic _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (ic (0.6 * s) (0.75 * s)) (ic _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (ic (0.75 * s) (1.25 * s)) (ic _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (ic (1.25 * s) (2 * s)) (ic _ _)]
    have n1 := (Real.exp_pos _).le.trans hE1
    have n2 := (Real.exp_pos _).le.trans hE2
    have n3 := (Real.exp_pos _).le.trans hE3
    have n4 := (Real.exp_pos _).le.trans hE4
    refine (add_le_add p1 (add_le_add p2 (add_le_add p3 (add_le_add p4 p5)))).trans ?_
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hq2 : 0 ≤ (1 / s0) ^ 2 := by positivity
    have u1 := mul_nonneg n1 hq2
    have u2 := mul_nonneg n2 hq2
    have u3 := mul_nonneg n3 hq2
    have u4 := mul_nonneg n4 hq2
    nlinarith
  exact hfar

set_option maxHeartbeats 1000000 in
lemma caseA_gen {m : ℕ} {s s0 b0 ν D κ q C : ℝ} {E1 E2 E3 E4 E5 : ℝ} (hs : 0 < s) (hss : s ≤ s0) (hs40 : s0 ≤ 1 / 40)
    (hb0 : 0 < b0) (hb : b0 ≤ s ^ 3 * Xf m s) (hν : 4 / (Real.exp (((m + 1 : ℕ) : ℝ) * s) - 1) ≤ ν)
    (hD : 1.64495 * (1 + s0 + (s0 + s0 ^ 2) / 12) ≤ D) (hκ : 0 < κ) (hκD : D / 4 ≤ (1 - κ) * b0)
    (hq : 0 ≤ q) (hqκ : 1 ≤ q ^ 2 * κ) (hC0 : 0 ≤ C) (hC : C ^ 2 * 1.64495 * s0 ≤ 3.14)
    (hν2 : 2 * s0 ≤ 0.1951 - ν)
    (hE1 : Real.exp (-(0.1951 - ν) / s0) ≤ E1) (hE2 : Real.exp (-(0.2588 - ν) / s0) ≤ E2)
    (hE3 : Real.exp (-(0.3529 - ν) / s0) ≤ E3) (hE4 : Real.exp (-(0.6024 - ν) / s0) ≤ E4)
    (hE5 : Real.exp (-(0.795 - ν) / s0) ≤ E5) (hν5 : 5 * s0 ≤ 0.795 - ν)
    (hfin : 13.16 * (1.01 * (0.01517 * E1 + 0.03432 * E2 + 0.2553 * E3 + 1.0079 * E4) * (1 / s0) ^ 2 + 38.31 * E5 * (1 / s0) ^ 5) <
      C * (1 - (s0 ^ 3 / (8 * b0) + 105 / (16 * b0 ^ 3) * (2.70587 * s0 + 128 * s0 ^ 3) + 15 * D * q * s0 / (4 * b0 ^ 2 * κ ^ 3)))) :
    0 < ∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t) := by
  have hp := Real.pi_pos
  have hs0 : 0 < s0 := hs.trans_le hss
  have s40 : s ≤ 1 / 40 := hss.trans hs40
  have ζ1 : Real.pi ^ 2 / 6 ≤ 1.64495 := by linarith [pi_sq_lt]
  set X := Xf m s with hXd
  have hs3 : 0 < s ^ 3 := by positivity
  have hX0 : 0 < X := by
    have : 0 < s ^ 3 * X := hb0.trans_le hb
    exact (pos_iff_pos_of_mul_pos this).1 hs3
  have hXu : s ^ 3 * X ≤ 1.64495 := by
    have := X_upper m hs
    rw [le_div_iff₀ hs3] at this
    linarith
  set Δ := (1 / 24) * ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * c4 ((m + 3 + j : ℕ) * s) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * c4 ((j + 2 : ℕ) * s)) with hΔd
  set Y := (1 / 6) * ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 * c3 ((m + 3 + j : ℕ) * s) -
      ((j + 2 : ℕ) : ℝ) ^ 3 * c3 ((j + 2 : ℕ) * s)) with hYd
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hΔ0 : 0 ≤ Δ := by
    refine mul_nonneg (by norm_num) (sum_nonneg fun j _ => add_nonneg ?_ ?_)
    · exact mul_nonneg (by positivity) (c_pos (by positivity)).2.2.2.le
    · exact mul_nonneg (by positivity) (c_pos (by positivity)).2.2.2.le
  have hΔ : Δ ≤ D / s ^ 5 := by
    refine (D_bound m hs).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    refine le_trans ?_ hD
    gcongr
  have hY : Y ^ 2 ≤ 2.70587 / s ^ 8 := by
    have h1 := Y_bound m hs
    have h2 : |Y| ≤ 1.64495 / s ^ 4 := h1.trans (div_le_div_of_nonneg_right ζ1 (by positivity))
    rw [← sq_abs]
    calc |Y| ^ 2 ≤ (1.64495 / s ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = 1.64495 ^ 2 / s ^ 8 := by rw [div_pow]; ring
      _ ≤ _ := by gcongr; norm_num
  set r := 0.5 * s with hr
  have hr0 : 0 < r := by positivity
  have hXκ : κ * X ≤ X - Δ * r ^ 2 := by
    have h1 : Δ * r ^ 2 ≤ D / s ^ 5 * r ^ 2 := by gcongr
    have h2 : D / s ^ 5 * r ^ 2 = D / 4 / s ^ 3 := by rw [hr]; field_simp; norm_num
    have hκ1 : 0 ≤ 1 - κ := by
      by_contra hc
      have : (1 - κ) * b0 < 0 := mul_neg_of_neg_of_pos (not_le.1 hc) hb0
      linarith
    have h3 : D / 4 / s ^ 3 ≤ (1 - κ) * X := by
      rw [div_le_iff₀ hs3]
      calc D / 4 ≤ (1 - κ) * b0 := hκD
        _ ≤ (1 - κ) * (s ^ 3 * X) := by gcongr
        _ = _ := by ring
    linarith
  -- the main term
  set A := √(Real.pi / X) / (8 * X) with hA
  have hA0 : 0 < A := by positivity
  have hAl : C * s ^ 5 / 13.16 ≤ A := by
    have h1 : C * s ^ 2 ≤ √(Real.pi / X) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hX0]
      have hpi : 3.14 ≤ Real.pi := Real.pi_gt_d2.le
      calc (C * s ^ 2) ^ 2 * X = C ^ 2 * s * (s ^ 3 * X) := by ring
        _ ≤ C ^ 2 * s0 * 1.64495 := by gcongr
        _ ≤ Real.pi := by linarith
    rw [hA, div_le_div_iff₀ (by norm_num) (by positivity)]
    calc C * s ^ 5 * (8 * X) = 8 * (C * s ^ 2) * (s ^ 3 * X) := by ring
      _ ≤ 8 * √(Real.pi / X) * 1.64495 := by gcongr
      _ ≤ _ := by nlinarith [Real.sqrt_nonneg (Real.pi / X)]
  have near := near_ratio (Y2 := Y ^ 2) hX0 hκ hXκ hq hqκ hΔ0 hr0
  set L := s0 ^ 3 / (8 * b0) + 105 / (16 * b0 ^ 3) * (2.70587 * s0 + 128 * s0 ^ 3) + 15 * D * q * s0 / (4 * b0 ^ 2 * κ ^ 3) with hL
  have iX : 1 / X ≤ s ^ 3 / b0 := by rw [div_le_div_iff₀ hX0 hb0]; linarith
  have hloss : 1 / (8 * X) + 105 / (8 * X ^ 3) * (Y ^ 2 / 2 + 1 / r ^ 6) + 15 * Δ * q / (4 * X ^ 2 * κ ^ 3) ≤ L := by
    have t1 : 1 / (8 * X) ≤ s0 ^ 3 / (8 * b0) := by
      calc 1 / (8 * X) = 1 / 8 * (1 / X) := by field_simp
        _ ≤ 1 / 8 * (s ^ 3 / b0) := by gcongr
        _ ≤ 1 / 8 * (s0 ^ 3 / b0) := by gcongr
        _ = _ := by field_simp
    have t2 : 105 / (8 * X ^ 3) * (Y ^ 2 / 2 + 1 / r ^ 6) ≤ 105 / (16 * b0 ^ 3) * (2.70587 * s0 + 128 * s0 ^ 3) := by
      calc 105 / (8 * X ^ 3) * (Y ^ 2 / 2 + 1 / r ^ 6) = 105 / 8 * (1 / X) ^ 3 * (Y ^ 2 / 2 + 1 / r ^ 6) := by field_simp
        _ ≤ 105 / 8 * (s ^ 3 / b0) ^ 3 * (2.70587 / s ^ 8 / 2 + 1 / r ^ 6) := by gcongr
        _ = 105 / (16 * b0 ^ 3) * (2.70587 * s + 128 * s ^ 3) := by rw [hr]; field_simp; ring
        _ ≤ _ := by gcongr
    have t3 : 15 * Δ * q / (4 * X ^ 2 * κ ^ 3) ≤ 15 * D * q * s0 / (4 * b0 ^ 2 * κ ^ 3) := by
      calc 15 * Δ * q / (4 * X ^ 2 * κ ^ 3) = 15 * Δ * q / (4 * κ ^ 3) * (1 / X) ^ 2 := by field_simp
        _ ≤ 15 * (D / s ^ 5) * q / (4 * κ ^ 3) * (s ^ 3 / b0) ^ 2 := by gcongr
        _ = 15 * D * q * s / (4 * b0 ^ 2 * κ ^ 3) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  have hcg := gf_cont m s
  have hfar := farA_int hs hss hs40 hν hν2 hE1 hE2 hE3 hE4 hE5 hν5
  refine pos_of_near_far (X := X) (Y := Y) (Δ := Δ) (r := r) hX0 (lt_of_lt_of_le (by positivity) hXκ) hΔ0 hr0 (by rw [hr]; linarith [Real.pi_gt_d2])
    hcg (fun t ht => by
      obtain ⟨δ, h1, h2⟩ := nearA m hs t ht.1.le
      exact ⟨δ, h1, h2⟩) hfar ?_
  refine lt_of_lt_of_le ?_ near
  have hs5 : 0 < s ^ 5 := by positivity
  set F := 1.01 * (0.01517 * E1 + 0.03432 * E2 + 0.2553 * E3 + 1.0079 * E4) * (1 / s0) ^ 2 + 38.31 * E5 * (1 / s0) ^ 5
  have hF0 : 0 ≤ F := by
    have n1 := (Real.exp_pos _).le.trans hE1
    have n2 := (Real.exp_pos _).le.trans hE2
    have n3 := (Real.exp_pos _).le.trans hE3
    have n4 := (Real.exp_pos _).le.trans hE4
    have n5 := (Real.exp_pos _).le.trans hE5
    positivity
  have hL1 : 0 < 1 - L := by
    by_contra hc
    have : C * (1 - L) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC0 (not_lt.1 hc)
    linarith
  calc s ^ 5 * F < C * s ^ 5 / 13.16 * (1 - L) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num)]; nlinarith
    _ ≤ A * (1 - L) := by gcongr
    _ ≤ _ := by gcongr

/-- `ns ≥ 3.5` and `s ≤ 1/100` -/
lemma caseA2 {m : ℕ} {s : ℝ} (hs : 0 < s) (h1 : 3.5 ≤ ((m + 1 : ℕ) : ℝ) * s) (h2 : s ≤ 1 / 100) :
    0 < ∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t) := by
  have he : (33.1:ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * s) := by
    refine le_trans ?_ (Real.exp_le_exp.2 h1)
    have h := (ehalf_pow 7).2
    have h3 : Real.exp (3.5:ℝ) * Real.exp (-((7:ℕ) / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_pos (3.5:ℝ)
    have h5 : (0.606531:ℝ) ^ 7 ≤ 0.030198 := by norm_num
    nlinarith
  have ex : ∀ (c : ℝ) (k : ℕ), (k:ℝ) / 2 ≤ c → Real.exp (-c) ≤ 0.606531 ^ k := fun c k h =>
    (Real.exp_le_exp.2 (neg_le_neg h)).trans (ehalf_pow k).2
  refine caseA_gen (s0 := 1 / 100) (b0 := 0.97) (ν := 0.1247) (D := 1.6629) (κ := 0.5714) (q := 1.323) (C := 13.81)
    (E1 := 0.606531 ^ 14) (E2 := 0.606531 ^ 26) (E3 := 0.606531 ^ 45) (E4 := 0.606531 ^ 80) (E5 := 0.606531 ^ 130)
    hs h2 (by norm_num) (by norm_num) (X_A2 hs h1 h2) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)

/-- `ns ≥ 5` and `s ≤ 1/40` -/
lemma caseA1 {m : ℕ} {s : ℝ} (hs : 0 < s) (h1 : 5 ≤ ((m + 1 : ℕ) : ℝ) * s) (h2 : s ≤ 1 / 40) :
    0 < ∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t) := by
  have he : (148:ℝ) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * s) := by
    refine le_trans ?_ (Real.exp_le_exp.2 h1)
    have h := (ehalf_pow 10).2
    have h3 : Real.exp (5:ℝ) * Real.exp (-((10:ℕ) / 2 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
    have h4 := Real.exp_pos (5:ℝ)
    have h5 : (0.606531:ℝ) ^ 10 ≤ 0.00674 := by norm_num
    nlinarith
  have ex : ∀ (c : ℝ) (k : ℕ), (k:ℝ) / 2 ≤ c → Real.exp (-c) ≤ 0.606531 ^ k := fun c k h =>
    (Real.exp_le_exp.2 (neg_le_neg h)).trans (ehalf_pow k).2
  refine caseA_gen (s0 := 1 / 40) (b0 := 1.36) (ν := 0.02722) (D := 1.69) (κ := 0.689) (q := 1.205) (C := 8.73)
    (E1 := 0.606531 ^ 13) (E2 := 0.606531 ^ 18) (E3 := 0.606531 ^ 26) (E4 := 0.606531 ^ 46) (E5 := 0.606531 ^ 61)
    hs h2 (by norm_num) (by norm_num) (X_A1 hs h1 h2) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)
  · rw [neg_div]; exact ex _ _ (by norm_num)

end QCat
