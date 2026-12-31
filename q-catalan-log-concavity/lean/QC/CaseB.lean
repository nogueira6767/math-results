import QC.NearB

/-! # Positivity of the integral when `n s ≤ 3.5` -/

open Set Finset MeasureTheory

namespace QCat

lemma pow_exp_n {n c : ℝ} {p : ℕ} (hn : 501 ≤ n) (hc : (p:ℝ) ≤ c * 501) :
    n ^ p * Real.exp (-(c * n)) ≤ 501 ^ p * Real.exp (-(c * 501)) := by
  have hn0 : 0 < n := by linarith
  have h := pow_exp_le (s := 1 / n) (s0 := 1 / 501) (c := c) (p := p) (by positivity) (by gcongr) (by
    rw [mul_one_div, div_le_iff₀ (by norm_num)]; exact hc)
  simpa [neg_mul] using h

lemma farB_int {m : ℕ} (hm : 500 ≤ m) {s : ℝ} (hs : 0 < s) (hu : ((m + 1 : ℕ) : ℝ) * s ≤ 3.5) :
    ∫ t in (1.8 / ((m + 1 : ℕ) : ℝ))..Real.pi, ‖gf m s t‖ * (1 - Real.cos t) ≤ 4.7 / ((m + 1 : ℕ) : ℝ) ^ 5 := by
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  have pa := fun t => gfB_pt hm (s := s) (t := t) (t0 := 1.8) (τ := 0.7523) hs hu le_rfl (by norm_num)
  have pb := fun t => gfB_pt hm (s := s) (t := t) (t0 := 4) (τ := 0.4188) hs hu (by norm_num) le_rfl
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  have hp := Real.pi_gt_d2
  have h4 : 4 / n ≤ Real.pi := by rw [div_le_iff₀ hn0]; nlinarith
  have hab : 1.8 / n ≤ 4 / n := by gcongr; norm_num
  have hcg := gf_cont m s
  have ic : ∀ a b : ℝ, IntervalIntegrable (fun t => ‖gf m s t‖ * (1 - Real.cos t)) volume a b := fun a b =>
    (hcg.norm.mul (by fun_prop)).intervalIntegrable _ _
  have p1 := far_piece hcg (by positivity) hab fun t a b => pa t a (b.trans h4) tanh_a
  have p2 := far_piece hcg (by positivity) h4 fun t a b => pb t a b tanh_b
  rw [← intervalIntegral.integral_add_adjacent_intervals (ic _ (4 / n)) (ic _ _)]
  refine (add_le_add p1 p2).trans ?_
  have ex : ∀ (c : ℝ) (k : ℕ), (k:ℝ) / 2 ≤ c → Real.exp (-c) ≤ 0.606531 ^ k := fun c k h =>
    (Real.exp_le_exp.2 (neg_le_neg h)).trans (ehalf_pow k).2
  have e1 := pow_exp_n (p := 4) (c := (0.9413 - 0.7523) / 3.5) hn (by norm_num)
  have e2 := pow_exp_n (p := 7) (c := (0.9413 - 0.4188) / 3.5) hn (by norm_num)
  have f1 := e1.trans (mul_le_mul_of_nonneg_left (ex ((0.9413 - 0.7523) / 3.5 * 501) 54 (by norm_num)) (by norm_num))
  have f2 := e2.trans (mul_le_mul_of_nonneg_left (ex ((0.9413 - 0.4188) / 3.5 * 501) 149 (by norm_num)) (by norm_num))
  have g1 : (501:ℝ) ^ 4 * 0.606531 ^ 54 ≤ 0.1187 := by norm_num
  have g2 : (501:ℝ) ^ 7 * 0.606531 ^ 149 ≤ 0.0001 := by norm_num
  have hpi3 : Real.pi ^ 3 ≤ 31.1 := by
    have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 3
    refine this.trans (by norm_num)
  set A := Real.exp (-((0.9413 - 0.7523) / 3.5 * n))
  set B := Real.exp (-((0.9413 - 0.4188) / 3.5 * n))
  have B0 : 0 ≤ B := (Real.exp_pos _).le
  have k1 : 4.02 * n ^ 2 * A * (((4 / n) ^ 3 - (1.8 / n) ^ 3) / 6) = 38.9726 / 9.6946 * 9.69466667 * (n ^ 4 * A) / n ^ 5 +
      (4.02 * 58.168 / 6 - 38.9726 / 9.6946 * 9.69466667) * (n ^ 4 * A) / n ^ 5 := by field_simp; ring
  have k2 : 4.02 * n ^ 2 * B * ((Real.pi ^ 3 - (4 / n) ^ 3) / 6) ≤ 21 * (n ^ 7 * B) / n ^ 5 := by
    have : (Real.pi ^ 3 - (4 / n) ^ 3) / 6 ≤ 31.1 / 6 := by have : 0 < (4 / n) ^ 3 := by positivity
                                                            linarith
    calc _ ≤ 4.02 * n ^ 2 * B * (31.1 / 6) := by gcongr
      _ = 4.02 * 31.1 / 6 * (n ^ 7 * B) / n ^ 5 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  rw [k1]
  refine (add_le_add le_rfl k2).trans ?_
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

set_option maxHeartbeats 1000000 in
lemma caseB_gen {m : ℕ} (hm : 500 ≤ m) {s b d κ q : ℝ} {W : ℕ → ℝ} (hs : 0 < s) (hu : ((m + 1 : ℕ) : ℝ) * s ≤ 3.5)
    (hb0 : 0 < b) (hb : b * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ Xf m s) (hd0 : 0 ≤ d) (hκ : 0 < κ) (hκD : d * 3.24 ≤ (1 - κ) * b)
    (hq : 0 ≤ q) (hqκ : 1 ≤ q ^ 2 * κ) (hW0 : ∀ k, 0 ≤ W k)
    (hW : ∀ k : ℕ, 1 ≤ k → k ≤ 2 * m + 2 → 1 ≤ W k ^ 2 * ((k * s) ^ 2 + 4 * Real.pi ^ 2) ∧ k * (1.8 / ((m + 1 : ℕ) : ℝ)) * W k < 1)
    (hDB : ∀ k : ℕ, k ≤ 2 * m + 2 → 0 ≤ DB (W k) (k * (1.8 / ((m + 1 : ℕ) : ℝ))))
    (hΔ : ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * DB (W (m + 3 + j)) ((m + 3 + j : ℕ) * (1.8 / ((m + 1 : ℕ) : ℝ))) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * DB (W (j + 2)) ((j + 2 : ℕ) * (1.8 / ((m + 1 : ℕ) : ℝ)))) ≤ d * ((m + 1 : ℕ) : ℝ) ^ 5)
    (hfin : 4.8 < 72.75 * (1 - (1 / (8 * b * 501 ^ 3) + 105 / (16 * b ^ 3) * (0.000217 / 501 + 2 / (1.8 ^ 6 * 501 ^ 3)) +
      15 * d * q / (4 * b ^ 2 * κ ^ 3 * 501)))) :
    0.1 / ((m + 1 : ℕ) : ℝ) ^ 5 < ∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t) := by
  have hp := Real.pi_pos
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  have h2n : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hfar := farB_int hm hs hu
  have hY1 := Y_B hm s
  have hXu := X_upB m hs
  have near0 := nearB m (r := 1.8 / ((m + 1 : ℕ) : ℝ)) hs (W := W) (by
    rw [h2n]
    have : 2 * ((m + 1 : ℕ) : ℝ) * (1.8 / ((m + 1 : ℕ) : ℝ)) = 3.6 := by field_simp; norm_num
    rw [this]; linarith [Real.pi_gt_d2]) hW0 hW
  set Δ := ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 4 * DB (W (m + 3 + j)) ((m + 3 + j : ℕ) * (1.8 / ((m + 1 : ℕ) : ℝ))) +
      ((j + 2 : ℕ) : ℝ) ^ 4 * DB (W (j + 2)) ((j + 2 : ℕ) * (1.8 / ((m + 1 : ℕ) : ℝ)))) with hΔd
  have hΔ0 : 0 ≤ Δ := by
    refine sum_nonneg fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    exact add_nonneg (mul_nonneg (by positivity) (hDB _ (by omega))) (mul_nonneg (by positivity) (hDB _ (by omega)))
  set Y := (1 / 6) * ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 * B3 ((m + 3 + j : ℕ) * s) -
      ((j + 2 : ℕ) : ℝ) ^ 3 * B3 ((j + 2 : ℕ) * s)) with hYd
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  set X := Xf m s with hXd
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hb
  have hY : Y ^ 2 ≤ 0.000217 * n ^ 8 := by
    rw [← sq_abs]
    calc |Y| ^ 2 ≤ (0.01471 * n ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hY1 2
      _ = 0.01471 ^ 2 * n ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  set r := 1.8 / n with hr
  have hr0 : 0 < r := by positivity
  have hXκ : κ * X ≤ X - Δ * r ^ 2 := by
    have h1 : Δ * r ^ 2 ≤ d * n ^ 5 * r ^ 2 := by gcongr
    have h2 : d * n ^ 5 * r ^ 2 = d * 3.24 * n ^ 3 := by rw [hr]; field_simp; norm_num
    have hκ1 : 0 ≤ 1 - κ := by
      by_contra hc
      have : (1 - κ) * b < 0 := mul_neg_of_neg_of_pos (not_le.1 hc) hb0
      linarith
    have h3 : d * 3.24 * n ^ 3 ≤ (1 - κ) * X := by
      calc d * 3.24 * n ^ 3 ≤ (1 - κ) * b * n ^ 3 := by gcongr
        _ = (1 - κ) * (b * n ^ 3) := by ring
        _ ≤ _ := by gcongr
    linarith
  set A := √(Real.pi / X) / (8 * X) with hA
  have hA0 : 0 < A := by positivity
  have hAl : 72.75 / n ^ 5 ≤ A := by
    have h1 : 97 / n ^ 2 ≤ √(Real.pi / X) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) hX0]
      have hpi : 3.14 ≤ Real.pi := Real.pi_gt_d2.le
      have n3 : 0 < n ^ 3 := by positivity
      calc 97 ^ 2 * X ≤ 97 ^ 2 * (n ^ 3 / 6) := by gcongr
        _ ≤ 3.14 * (501 * n ^ 3) := by linarith
        _ ≤ Real.pi * (n * n ^ 3) := by gcongr
        _ = _ := by ring
    rw [hA]
    calc 72.75 / n ^ 5 = 97 / n ^ 2 / (8 * (n ^ 3 / 6)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have near := near_ratio (Y2 := Y ^ 2) hX0 hκ hXκ hq hqκ hΔ0 hr0
  set L := 1 / (8 * b * 501 ^ 3) + 105 / (16 * b ^ 3) * (0.000217 / 501 + 2 / (1.8 ^ 6 * 501 ^ 3)) +
      15 * d * q / (4 * b ^ 2 * κ ^ 3 * 501) with hL
  have hloss : 1 / (8 * X) + 105 / (8 * X ^ 3) * (Y ^ 2 / 2 + 1 / r ^ 6) + 15 * Δ * q / (4 * X ^ 2 * κ ^ 3) ≤ L := by
    have t1 : 1 / (8 * X) ≤ 1 / (8 * b * 501 ^ 3) := by
      calc 1 / (8 * X) ≤ 1 / (8 * (b * n ^ 3)) := by gcongr
        _ ≤ 1 / (8 * (b * 501 ^ 3)) := by gcongr
        _ = _ := by rw [mul_assoc]
    have t2 : 105 / (8 * X ^ 3) * (Y ^ 2 / 2 + 1 / r ^ 6) ≤ 105 / (16 * b ^ 3) * (0.000217 / 501 + 2 / (1.8 ^ 6 * 501 ^ 3)) := by
      calc 105 / (8 * X ^ 3) * (Y ^ 2 / 2 + 1 / r ^ 6) ≤ 105 / (8 * (b * n ^ 3) ^ 3) * (0.000217 * n ^ 8 / 2 + 1 / r ^ 6) := by gcongr
        _ = 105 / (16 * b ^ 3) * (0.000217 / n + 2 / (1.8 ^ 6 * n ^ 3)) := by rw [hr]; field_simp; ring
        _ ≤ _ := by gcongr
    have t3 : 15 * Δ * q / (4 * X ^ 2 * κ ^ 3) ≤ 15 * d * q / (4 * b ^ 2 * κ ^ 3 * 501) := by
      calc 15 * Δ * q / (4 * X ^ 2 * κ ^ 3) ≤ 15 * (d * n ^ 5) * q / (4 * (b * n ^ 3) ^ 2 * κ ^ 3) := by gcongr
        _ = 15 * d * q / (4 * b ^ 2 * κ ^ 3 * n) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  refine gt_of_near_far (X := X) (Y := Y) (Δ := Δ) (r := r) hX0 (lt_of_lt_of_le (by positivity) hXκ) hΔ0 hr0 ?_
    (gf_cont m s) (fun t ht => ?_) hfar ?_
  · rw [hr, div_le_iff₀ hn0]; nlinarith [Real.pi_gt_d2]
  · obtain ⟨δ, h1, h2⟩ := near0 t ht.1.le ht.2
    exact ⟨δ, h1, h2⟩
  refine lt_of_lt_of_le ?_ near
  have hL1 : 0 < 1 - L := by
    by_contra hc
    linarith [not_lt.1 hc]
  calc 4.7 / n ^ 5 + 0.1 / n ^ 5 = 4.8 / n ^ 5 := by rw [← add_div]; norm_num
    _ < 72.75 * (1 - L) / n ^ 5 := by gcongr
    _ = 72.75 / n ^ 5 * (1 - L) := by ring
    _ ≤ A * (1 - L) := by gcongr
    _ ≤ _ := by gcongr

/-- `n s ≤ 3.5` -/
lemma caseB {m : ℕ} (hm : 500 ≤ m) {s : ℝ} (hs : 0 < s) (hu : ((m + 1 : ℕ) : ℝ) * s ≤ 3.5) :
    0.1 / ((m + 1 : ℕ) : ℝ) ^ 5 < ∫ t in (0:ℝ)..Real.pi, (gf m s t).re * (1 - Real.cos t) := by
  have hp := Real.pi_pos
  have hn0 : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have w0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hW1 : ∀ v : ℝ, 1 ≤ (1 / (2 * Real.pi)) ^ 2 * (v ^ 2 + 4 * Real.pi ^ 2) := fun v => by
    have : (1 / (2 * Real.pi)) ^ 2 * (v ^ 2 + 4 * Real.pi ^ 2) = 1 + (1 / (2 * Real.pi)) ^ 2 * v ^ 2 := by field_simp; ring
    rw [this]; linarith [mul_nonneg (sq_nonneg (1 / (2 * Real.pi))) (sq_nonneg v)]
  have Φ0 : ∀ k : ℕ, 0 ≤ (k:ℝ) * (1.8 / ((m + 1 : ℕ) : ℝ)) := fun k => by positivity
  have Φ1 : ∀ k : ℕ, k ≤ m + 1 → (k:ℝ) * (1.8 / ((m + 1 : ℕ) : ℝ)) ≤ 1.8 := fun k hk => by
    have : (k:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
    calc _ ≤ ((m + 1 : ℕ) : ℝ) * (1.8 / ((m + 1 : ℕ) : ℝ)) := by gcongr
      _ = 1.8 := by field_simp
  have Φ2 : ∀ k : ℕ, k ≤ 2 * m + 2 → (k:ℝ) * (1.8 / ((m + 1 : ℕ) : ℝ)) ≤ 3.6 := fun k hk => by
    have : (k:ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (m + 1))
    calc _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * (1.8 / ((m + 1 : ℕ) : ℝ)) := by gcongr
      _ = 3.6 := by field_simp; norm_num
  have D1 : ∀ k : ℕ, k ≤ m + 1 → 0 ≤ DB (1 / (2 * Real.pi)) (k * (1.8 / ((m + 1 : ℕ) : ℝ))) ∧
      DB (1 / (2 * Real.pi)) (k * (1.8 / ((m + 1 : ℕ) : ℝ))) ≤ 0.000481 := fun k hk => by
    have := DB_le w0 (Φ0 k) inv2pi (Φ1 k hk) (by norm_num) (by norm_num)
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  rcases le_total (((m + 1 : ℕ) : ℝ) * s) 2.5 with h | h
  · have D2 : ∀ k : ℕ, k ≤ 2 * m + 2 → 0 ≤ DB (1 / (2 * Real.pi)) (k * (1.8 / ((m + 1 : ℕ) : ℝ))) ∧
        DB (1 / (2 * Real.pi)) (k * (1.8 / ((m + 1 : ℕ) : ℝ))) ≤ 0.00079 := fun k hk => by
      have := DB_le w0 (Φ0 k) inv2pi (Φ2 k hk) (by norm_num) (by norm_num)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    have hΔ := Delta_B hm (W := fun _ => 1 / (2 * Real.pi)) (r := 1.8 / ((m + 1 : ℕ) : ℝ)) (e1 := 0.000481) (e2 := 0.00079) (d := 0.00501)
      (fun k hk => (D1 k hk).2) (fun k _ hk => (D2 k hk).2) (by norm_num) (by norm_num) (by norm_num)
    refine caseB_gen hm (b := 0.038) (d := 0.00501) (κ := 0.572) (q := 1.323) (W := fun _ => 1 / (2 * Real.pi)) hs hu
      (by norm_num) (X_B1 hm hs h) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => w0)
      (fun k _ hk => ⟨hW1 _, ?_⟩) (fun k hk => (D2 k hk).1)
      hΔ (by norm_num)
    calc _ ≤ 3.6 * 0.15916 := mul_le_mul (Φ2 k hk) inv2pi w0 (by norm_num)
      _ < 1 := by norm_num
  · have D2 : ∀ k : ℕ, k ≤ 2 * m + 2 → 0 ≤ DB 0.1479 (k * (1.8 / ((m + 1 : ℕ) : ℝ))) ∧
        DB 0.1479 (k * (1.8 / ((m + 1 : ℕ) : ℝ))) ≤ 0.000549 := fun k hk => by
      have := DB_le (by norm_num : (0:ℝ) ≤ 0.1479) (Φ0 k) le_rfl (Φ2 k hk) (by norm_num) (by norm_num)
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    have hΔ := Delta_B hm (W := fun k => if k ≤ m + 1 then 1 / (2 * Real.pi) else 0.1479) (r := 1.8 / ((m + 1 : ℕ) : ℝ))
      (e1 := 0.000481) (e2 := 0.000549) (d := 0.00351)
      (fun k hk => by rw [ite_eq_left hk]; exact (D1 k hk).2)
      (fun k h1 hk => by rw [ite_eq_right (by omega)]; exact (D2 k hk).2) (by norm_num) (by norm_num) (by norm_num)
    refine caseB_gen hm (b := 0.0228) (d := 0.00351) (κ := 0.5012) (q := 1.4126) (W := fun k => if k ≤ m + 1 then 1 / (2 * Real.pi) else 0.1479) hs hu
      (by norm_num) (X_B2 hm hs hu) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun k => ?_)
      (fun k _ hk => ?_) (fun k hk => ?_)
      hΔ (by norm_num)
    · split_ifs
      · exact w0
      · norm_num
    · split_ifs with hc
      · refine ⟨hW1 _, ?_⟩
        calc _ ≤ 1.8 * 0.15916 := mul_le_mul (Φ1 k hc) inv2pi w0 (by norm_num)
          _ < 1 := by norm_num
      · constructor
        · have h1 : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
          have h2 : 2.5 ≤ k * s := h.trans (by gcongr)
          have h3 : (2.5:ℝ) ^ 2 ≤ (k * s) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
          have h4 := pi_sq_gt'
          norm_num at h3 ⊢
          linarith
        · calc _ ≤ 3.6 * (0.1479:ℝ) := mul_le_mul_of_nonneg_right (Φ2 k hk) (by norm_num)
            _ < 1 := by norm_num
    · split_ifs with hc
      · exact (D1 k hc).1
      · exact (D2 k hk).1

end QCat
