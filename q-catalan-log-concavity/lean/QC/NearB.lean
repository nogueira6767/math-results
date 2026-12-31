import QC.CaseA
import QC.FarB3

/-! # Near the centre when `n s ≤ 3.5` -/

open Finset

namespace QCat

lemma inv2pi : 1 / (2 * Real.pi) ≤ 0.15916 := by
  rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_d4]

lemma abs_B2_le (v : ℝ) : |B2 v| ≤ 1 / 24 := by
  have hp := Real.pi_pos
  have h := sum_inv_sq.mul_left ((1 / (2 * Real.pi)) ^ 2)
  rw [show (1 / (2 * Real.pi)) ^ 2 * (Real.pi ^ 2 / 6) = 1 / 24 by field_simp; norm_num] at h
  rw [B2, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h fun r => ?_
  have h1 : ‖((w v r) ^ 2).re‖ ≤ ‖w v r‖ ^ 2 := by rw [← norm_pow]; exact Complex.abs_re_le_norm _
  refine h1.trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_w_le v r) 2).trans (le_of_eq ?_))
  rw [mul_pow]

lemma X_upB (m : ℕ) {s : ℝ} (hs : 0 < s) : Xf m s ≤ ((m + 1 : ℕ) : ℝ) ^ 3 / 6 := by
  rw [Xf]
  have h : ∀ j ∈ range m, ((j + 2 : ℕ) : ℝ) ^ 2 * c2 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) ^ 2 * c2 ((m + 3 + j : ℕ) * s) ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 / 3 := by
    intro j hj
    have hj := mem_range.1 hj
    have a0 : (0:ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have b0 : (0:ℝ) < ((m + 3 + j : ℕ) : ℝ) := by positivity
    have b2 : ((m + 3 + j : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 3 + j ≤ 2 * (m + 1))
    have h1 := k2_le_one (v := ((j + 2 : ℕ) : ℝ) * s) (by positivity)
    have h2 := (coeffs_eq (v := ((m + 3 + j : ℕ) : ℝ) * s) (by positivity)).2
    have h3 := (abs_le.1 (abs_B2_le (((m + 3 + j : ℕ) : ℝ) * s))).1
    set a := ((j + 2 : ℕ) : ℝ)
    set b := ((m + 3 + j : ℕ) : ℝ)
    have e1 : a ^ 2 * c2 (a * s) ≤ 1 / s ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith [show (a * s) ^ 2 * c2 (a * s) = a ^ 2 * c2 (a * s) * s ^ 2 by ring]
    have e2 : c2 (b * s) = 1 / (b * s) ^ 2 + 2 * B2 (b * s) := by linarith
    have e3 : b ^ 2 * c2 (b * s) = 1 / s ^ 2 + b ^ 2 * (2 * B2 (b * s)) := by rw [e2]; field_simp
    have e4 : b ^ 2 * (-(1 / 12)) ≤ b ^ 2 * (2 * B2 (b * s)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e5 : b ^ 2 ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ b0.le b2 2
    rw [e3]; linarith
  have := sum_le_sum h
  rw [sum_const, card_range, nsmul_eq_mul] at this
  have hm : (m:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  have : (m:ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 / 3) ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ 2 / 3) := by gcongr
  linarith

lemma sum_cube_le (c : ℝ) (hc : 1 ≤ c) (N : ℕ) : ∑ j ∈ range N, (c + j) ^ 3 ≤ ((c + N - 1 / 2) ^ 4 - (c - 1 / 2) ^ 4) / 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]; push_cast
    have : (0:ℝ) ≤ c + N := by positivity
    nlinarith

lemma sum_four_le (c : ℝ) (N : ℕ) : ∑ j ∈ range N, (c + j) ^ 4 ≤ ((c + N - 1 / 2) ^ 5 - (c - 1 / 2) ^ 5) / 5 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]; push_cast
    nlinarith [sq_nonneg (c + N)]

lemma pow_scale {n x c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ c * n) (k : ℕ) : x ^ k ≤ c ^ k * n ^ k := by
  rw [← mul_pow]; exact pow_le_pow_left₀ hx0 hx k

lemma sums_B {m : ℕ} (hm : 500 ≤ m) :
    ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 + ((j + 2 : ℕ) : ℝ) ^ 3) ≤ 4.01 * ((m + 1 : ℕ) : ℝ) ^ 4 ∧
    ∑ j ∈ range m, ((j + 2 : ℕ) : ℝ) ^ 4 ≤ 0.2011 * ((m + 1 : ℕ) : ℝ) ^ 5 ∧
    ∑ j ∈ range m, ((m + 3 + j : ℕ) : ℝ) ^ 4 ≤ 6.217 * ((m + 1 : ℕ) : ℝ) ^ 5 := by
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  have e : (m:ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hnd
  have a1 : ∀ j ∈ range m, ((m + 3 + j : ℕ) : ℝ) = (n + 2) + j := fun j _ => by push_cast; rw [e]; ring
  have a2 : ∀ j ∈ range m, ((j + 2 : ℕ) : ℝ) = 2 + j := fun j _ => by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_congr rfl fun j hj => by rw [a1 j hj, a2 j hj], sum_add_distrib]
    have h1 := sum_cube_le (n + 2) (by linarith) m
    have h2 := sum_cube_le 2 (by norm_num) m
    rw [e, show n + 2 + (n - 1) - 1 / 2 = 2 * n + 1 / 2 by ring, show n + 2 - 1 / 2 = n + 3 / 2 by ring] at h1
    rw [e, show 2 + (n - 1) - 1 / 2 = n + 1 / 2 by ring] at h2
    have h3 := pow_scale (n := n) (x := 2 * n + 1 / 2) (c := 2.001) (by linarith) (by linarith) 4
    have h4 : (n + 1 / 2) ^ 4 ≤ (n + 3 / 2) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have h5 : (0:ℝ) < n ^ 4 := by positivity
    norm_num at h1 h2 h3 ⊢
    linarith
  · rw [sum_congr rfl fun j hj => by rw [a2 j hj]]
    have h2 := sum_four_le 2 m
    rw [e, show 2 + (n - 1) - 1 / 2 = n + 1 / 2 by ring] at h2
    have h3 := pow_scale (n := n) (x := n + 1 / 2) (c := 1.001) (by linarith) (by linarith) 5
    have h5 : (0:ℝ) < n ^ 5 := by positivity
    norm_num at h2 h3 ⊢
    linarith
  · rw [sum_congr rfl fun j hj => by rw [a1 j hj]]
    have h1 := sum_four_le (n + 2) m
    rw [e, show n + 2 + (n - 1) - 1 / 2 = 2 * n + 1 / 2 by ring, show n + 2 - 1 / 2 = n + 3 / 2 by ring] at h1
    have h3 := pow_scale (n := n) (x := 2 * n + 1 / 2) (c := 2.001) (by linarith) (by linarith) 5
    have h4 : n ^ 5 ≤ (n + 3 / 2) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have h5 : (0:ℝ) < n ^ 5 := by positivity
    norm_num at h1 h3 ⊢
    linarith

lemma Y_B {m : ℕ} (hm : 500 ≤ m) (s : ℝ) :
    |(1 / 6) * ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 * B3 ((m + 3 + j : ℕ) * s) - ((j + 2 : ℕ) : ℝ) ^ 3 * B3 ((j + 2 : ℕ) * s))| ≤
      0.01471 * ((m + 1 : ℕ) : ℝ) ^ 4 := by
  have hB : ∀ v, |B3 v| ≤ 0.022 := fun v => by
    refine (abs_B3_le v).trans ?_
    have h1 : (1 / (2 * Real.pi)) ^ 3 ≤ 0.15916 ^ 3 := pow_le_pow_left₀ (by positivity) inv2pi 3
    have h2 := pi_sq_lt
    have h3 : Real.pi ^ 4 ≤ 9.8697 ^ 2 := by
      calc Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h2.le 2
    calc 4 * ((1 / (2 * Real.pi)) ^ 3 * ((Real.pi ^ 2 / 6 + Real.pi ^ 4 / 90) / 2))
        ≤ 4 * (0.15916 ^ 3 * ((9.8697 / 6 + 9.8697 ^ 2 / 90) / 2)) := by gcongr
      _ ≤ (0.022 : ℝ) := by norm_num
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 6)]
  have h : |∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 * B3 ((m + 3 + j : ℕ) * s) - ((j + 2 : ℕ) : ℝ) ^ 3 * B3 ((j + 2 : ℕ) * s))| ≤
      ∑ j ∈ range m, 0.022 * (((m + 3 + j : ℕ) : ℝ) ^ 3 + ((j + 2 : ℕ) : ℝ) ^ 3) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((m + 3 + j : ℕ) : ℝ) ^ 3), abs_of_nonneg (by positivity : (0:ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ 3),
      mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  rw [← mul_sum] at h
  have := (sums_B hm).1
  have h5 : (0:ℝ) < ((m + 1 : ℕ) : ℝ) ^ 4 := by positivity
  linarith

lemma DB_le {W Φ w φ : ℝ} (hW : 0 ≤ W) (hΦ : 0 ≤ Φ) (h1 : W ≤ w) (h2 : Φ ≤ φ) (h3 : φ * w < 1) (h4 : φ * 0.07958 < 1) :
    0 ≤ DB W Φ ∧ DB W Φ ≤ w ^ 4 / (2 * (1 - φ * w)) + 0.15916 ^ 4 * 0.08237 / (2 * (1 - φ * 0.07958)) := by
  have hp := Real.pi_pos
  have a1 : Φ * W ≤ φ * w := mul_le_mul h2 h1 hW (hΦ.trans h2)
  have a2 : Φ / (4 * Real.pi) ≤ φ * 0.07958 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ 0.07958 * (4 * Real.pi) := by linarith [Real.pi_gt_d4]
    calc Φ ≤ φ * 1 := by linarith
      _ ≤ φ * (0.07958 * (4 * Real.pi)) := mul_le_mul_of_nonneg_left this (hΦ.trans h2)
      _ = _ := by ring
  have b1 : 0 < 1 - φ * w := by linarith
  have b2 : 0 < 1 - φ * 0.07958 := by linarith
  have b3 : 0 < 1 - Φ * W := by linarith
  have b4 : 0 < 1 - Φ / (4 * Real.pi) := by linarith
  have h5 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
  have c1 : 0 ≤ Real.pi ^ 4 / 90 - 1 := by
    have := pow_le_pow_left₀ (by norm_num) pi_sq_gt'.le 2
    rw [h5]; norm_num at this ⊢; linarith
  have c2 : Real.pi ^ 4 / 90 - 1 ≤ 0.08237 := by
    have := pow_le_pow_left₀ (by positivity) pi_sq_lt.le 2
    rw [h5]; norm_num at this ⊢; linarith
  rw [DB]
  refine ⟨by positivity, add_le_add ?_ ?_⟩
  · gcongr
  · have := inv2pi
    gcongr

/-- the constant in the fourth order error -/
lemma Delta_B {m : ℕ} (hm : 500 ≤ m) {W : ℕ → ℝ} {r e1 e2 d : ℝ} (h1 : ∀ k : ℕ, k ≤ m + 1 → DB (W k) (k * r) ≤ e1)
    (h2 : ∀ k : ℕ, m + 1 < k → k ≤ 2 * m + 2 → DB (W k) (k * r) ≤ e2) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (hd : 0.2011 * e1 + 6.217 * e2 ≤ d) :
    ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * DB (W (m + 3 + j)) ((m + 3 + j : ℕ) * r) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * DB (W (j + 2)) ((j + 2 : ℕ) * r)) ≤ d * ((m + 1 : ℕ) : ℝ) ^ 5 := by
  have h : ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * DB (W (m + 3 + j)) ((m + 3 + j : ℕ) * r) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * DB (W (j + 2)) ((j + 2 : ℕ) * r)) ≤
      ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * e2 + ((j + 2 : ℕ) : ℝ) ^ 4 * e1) := sum_le_sum fun j hj => by
    have hj := mem_range.1 hj
    exact add_le_add (mul_le_mul_of_nonneg_left (h2 _ (by omega) (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left (h1 _ (by omega)) (by positivity))
  have h' : ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * e2 + ((j + 2 : ℕ) : ℝ) ^ 4 * e1) =
      (∑ j ∈ range m, ((m + 3 + j : ℕ) : ℝ) ^ 4) * e2 + (∑ j ∈ range m, ((j + 2 : ℕ) : ℝ) ^ 4) * e1 := by
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  refine h.trans (h'.le.trans ?_)
  obtain ⟨_, q1, q2⟩ := sums_B hm
  have p : (0:ℝ) < ((m + 1 : ℕ) : ℝ) ^ 5 := by positivity
  have := mul_le_mul_of_nonneg_right q1 he1
  have := mul_le_mul_of_nonneg_right q2 he2
  have := mul_le_mul_of_nonneg_right hd p.le
  linarith

end QCat
