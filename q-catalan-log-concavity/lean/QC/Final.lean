import QC.Tilt
import QC.WalkAll
import QC.SmallAll

/-! # The theorem -/

open Polynomial

namespace QCat

/-- dividing by `x^(k-1)` -/
lemma SD_div {m k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) (h : 0 < SD m k x) :
    (a m (k - 1) : ℝ) + a m (k + 1) * x ^ 2 < 2 * a m k * x := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [SD, show j + 1 - 1 = j by omega] at h
  rw [show j + 1 - 1 = j by omega]
  have : 0 < x ^ j * (2 * a m (j + 1) * x - (a m j + a m (j + 1 + 1) * x ^ 2)) := by
    calc _ < _ := h
      _ = _ := by ring
  have := (pos_iff_pos_of_mul_pos this).1 (by positivity)
  linarith

/-- the abstract argument: positive start, increasing tilts, symmetric middle -/
lemma run {b : ℕ → ℝ} {x : ℕ → ℝ} {k0 c : ℕ} (hc : k0 < c) (h0 : 0 < b k0)
    (hx : ∀ k, k0 < k → k < c → 0 < x k ∧ x k ≤ 1) (hmono : ∀ k, k0 < k → k + 1 < c → x k ≤ x (k + 1))
    (hD : ∀ k, k0 < k → k < c → b (k - 1) + b (k + 1) * x k ^ 2 < 2 * b k * x k)
    (hmid : b (c - 1) ≤ 0 → b (c - 1) ≤ b c) (hmid' : 0 < b (c - 1) → b (c - 1) < b c) :
    ∀ k, k0 ≤ k → k ≤ c → 0 < b k := by
  by_contra hcon
  push Not at hcon
  classical
  obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hcon
  set k := Nat.find hcon with hk
  have hmin : ∀ j, k0 ≤ j → j < k → 0 < b j := fun j h1 h2 => by
    by_contra h
    exact Nat.find_min hcon h2 ⟨h1, by omega, not_lt.1 h⟩
  have hkk : k0 < k := lt_of_le_of_ne hk1 fun h => by rw [← h] at hk3; linarith
  have hprev : 0 < b (k - 1) := hmin _ (by omega) (by omega)
  rcases eq_or_lt_of_le hk2 with h | h
  · rw [h] at hprev hk3; linarith [hmid' hprev]
  -- the values now go down for ever
  have go : ∀ i, k + i < c → b (k + i) ≤ 0 ∧ b (k + i + 1) * x (k + i) < b (k + i) := by
    intro i
    induction i with
    | zero =>
      intro hi
      obtain ⟨p1, p2⟩ := hx k hkk h
      have := hD k hkk h
      refine ⟨hk3, ?_⟩
      simp only [add_zero]
      by_contra hh
      have h1 : b k * x k ≤ b (k + 1) * x k * x k := mul_le_mul_of_nonneg_right (not_lt.1 hh) p1.le
      have h2 : b k * x k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk3 p1.le
      nlinarith
    | succ i ih =>
      intro hi
      obtain ⟨q1, q2⟩ := ih (by omega)
      obtain ⟨p1, p2⟩ := hx (k + i) (by omega) (by omega)
      obtain ⟨r1, r2⟩ := hx (k + i + 1) (by omega) (by omega)
      have hm := hmono (k + i) (by omega) (by omega)
      have hneg : b (k + i + 1) < 0 := by
        by_contra hh
        have := mul_nonneg (not_lt.1 hh) p1.le
        linarith
      have hd := hD (k + i + 1) (by omega) (by omega)
      rw [show k + i + 1 - 1 = k + i by omega] at hd
      refine ⟨hneg.le, ?_⟩
      show b (k + i + 1 + 1) * x (k + i + 1) < b (k + i + 1)
      by_contra hh
      have h1 : b (k + i + 1) * x (k + i + 1) ≤ b (k + i + 1 + 1) * x (k + i + 1) * x (k + i + 1) :=
        mul_le_mul_of_nonneg_right (not_lt.1 hh) r1.le
      have h2 : b (k + i + 1) * x (k + i + 1) ≤ b (k + i + 1) * x (k + i) := mul_le_mul_of_nonpos_left hm hneg.le
      nlinarith
  obtain ⟨g1, g2⟩ := go (c - 1 - k) (by omega)
  rw [show k + (c - 1 - k) = c - 1 by omega] at g1 g2
  rw [show c - 1 + 1 = c by omega] at g2
  obtain ⟨p1, p2⟩ := hx (c - 1) (by omega) (by omega)
  have := hmid g1
  nlinarith

/-- the middle, for integers -/
lemma mid_lt {m c : ℕ} (hm : 500 ≤ m) (hc : 2 * c = m * (m + 1)) :
    (a m (c - 1) ≤ 0 → a m (c - 1) ≤ a m c) ∧ (0 < a m (c - 1) → a m (c - 1) < a m c) := by
  obtain ⟨s0, h0, h⟩ := centre hm hc
  have c1 : 1 ≤ c := by
    have : 500 * 501 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
    omega
  have hs : a m (c + 1) = a m (c - 1) := by
    have := coeff_symm (m := m) (k := c - 1) (by omega)
    rw [show m * (m + 1) - (c - 1) = c + 1 by omega] at this
    exact this
  have key : ∀ s, 0 < s → s < s0 → (a m (c - 1) : ℝ) * (1 + Real.exp (-s) ^ 2) < 2 * a m c * Real.exp (-s) := fun s h1 h2 => by
    have := SD_div c1 (Real.exp_pos _) (h s h1 h2)
    rw [hs] at this; linarith
  constructor
  · intro hneg
    by_contra hlt
    have h1 : (a m c : ℝ) ≤ a m (c - 1) - 1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hlt)
    set b : ℝ := ((a m (c - 1) : ℤ) : ℝ) with hb
    have hb0 : b ≤ 0 := by rw [hb]; exact_mod_cast hneg
    -- `b (1-x)^2 < -2x` is impossible for small `s`
    set s := min (s0 / 2) (1 / (2 * (1 - b))) with hsd
    have b1 : 0 < 1 - b := by linarith
    have s1 : 0 < s := by positivity
    have s2 : s < s0 := (min_le_left _ _).trans_lt (by linarith)
    have s3 : s * (1 - b) ≤ 1 / 2 := by
      have : s ≤ 1 / (2 * (1 - b)) := min_le_right _ _
      calc s * (1 - b) ≤ 1 / (2 * (1 - b)) * (1 - b) := by gcongr
        _ = _ := by field_simp
    have s4 : s ≤ 1 / 2 := by nlinarith
    have k1 := key s s1 s2
    have e1 := Real.add_one_le_exp (-s)
    have e2 := exp_neg_lt s1
    set x := Real.exp (-s)
    have q1 : (1 - x) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have q2 : -b * (1 - x) ^ 2 ≤ -b * s ^ 2 := mul_le_mul_of_nonneg_left q1 (by linarith)
    have q3 : -b * s ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith
  · intro hpos
    by_contra hlt
    have h1 : (a m c : ℝ) ≤ a m (c - 1) := by exact_mod_cast not_lt.1 hlt
    have hb0 : (0:ℝ) < a m (c - 1) := by exact_mod_cast hpos
    have k1 := key (s0 / 2) (by linarith) (by linarith)
    have hx := Real.exp_pos (-(s0 / 2))
    nlinarith [sq_nonneg (1 - Real.exp (-(s0 / 2)))]

/-- arithmetic and geometric mean -/
lemma amgm {u v w x : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hx : 0 < x) (d : u + w * x ^ 2 < 2 * v * x) : u * w < v ^ 2 := by
  have h1 : (u + w * x ^ 2) ^ 2 < (2 * v * x) ^ 2 := pow_lt_pow_left₀ d (by positivity) (by norm_num)
  have h2 : 0 < 4 * x ^ 2 * (v ^ 2 - u * w) := by nlinarith [sq_nonneg (u - w * x ^ 2)]
  have := (pos_iff_pos_of_mul_pos h2).1 (by positivity)
  linarith

/-- the large case, up to the middle -/
lemma good_large {n : ℕ} (hn : 501 ≤ n) : Good n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro k hk1 hk2
  simp only [Nat.add_sub_cancel] at hk2 ⊢
  have hm : 500 ≤ m := by omega
  have low := goodLow (m := m) (by omega)
  rcases le_or_gt k 2647 with h | h
  · exact (low k hk1 (by omega)).1
  obtain ⟨c, hc⟩ : ∃ c, 2 * c = m * (m + 1) := by
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self m
    exact ⟨c, by omega⟩
  have hNc : (m + 1) * m / 2 = c := by rw [mul_comm]; omega
  rw [hNc] at hk2
  have hcR : (c:ℝ) = (m * (m + 1) : ℝ) / 2 := by
    have : (2:ℝ) * c = m * (m + 1) := by exact_mod_cast hc
    linarith
  -- choose the tilts
  have ex : ∀ k : ℕ, ∃ s : ℝ, (2647 < k → k < c → 0 < s ∧ Kf m s = k) := fun k => by
    by_cases h : 2647 < k ∧ k < c
    · obtain ⟨s, h1, h2⟩ := exists_tilt m (y := k) (by exact_mod_cast (by omega : 0 < k)) (by rw [← hcR]; exact_mod_cast h.2)
      exact ⟨s, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose s hs using ex
  obtain ⟨mid1, mid2⟩ := mid_lt hm hc
  have hc2 : 2647 < c := by omega
  have hD : ∀ k, 2647 < k → k < c → (a m (k - 1) : ℝ) + a m (k + 1) * Real.exp (-s k) ^ 2 < 2 * a m k * Real.exp (-s k) := fun k h1 h2 => by
    obtain ⟨p, q⟩ := hs k h1 h2
    exact SD_div (by omega) (Real.exp_pos _) (tilt_pos hm (by omega) p q)
  have pos := run (b := fun k => (a m k : ℝ)) (x := fun k => Real.exp (-s k)) hc2 (by exact_mod_cast (low 2647 (by omega) (by omega)).2)
    (fun k h1 h2 => ⟨Real.exp_pos _, (exp_neg_lt (hs k h1 h2).1).le⟩)
    (fun k h1 h2 => by
      obtain ⟨p1, q1⟩ := hs k h1 (by omega)
      obtain ⟨p2, q2⟩ := hs (k + 1) (by omega) h2
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      by_contra hh
      have := K_anti m (Set.mem_Ioi.2 p1) (Set.mem_Ioi.2 p2) (not_le.1 hh).le
      rw [q1, q2] at this
      push_cast at this; linarith)
    hD (fun h => by exact_mod_cast mid1 (by exact_mod_cast h)) (fun h => by exact_mod_cast mid2 (by exact_mod_cast h))
  have p1 := pos (k - 1) (by omega) (by omega)
  have p2 := pos k (by omega) (by omega)
  beta_reduce at p1 p2
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · have hs : a m (k + 1) = a m (k - 1) := by
      have := coeff_symm (m := m) (k := k - 1) (by omega)
      rw [show m * (m + 1) - (k - 1) = k + 1 by omega] at this
      exact this
    have q1 : 0 < a m (k - 1) := by exact_mod_cast p1
    have q2 := mid2 q1
    rw [hs, sq]; exact mul_self_lt_mul_self q1.le q2
  · have p3 := pos (k + 1) (by omega) (by omega)
    beta_reduce at p3
    have d := hD k h hlt
    exact_mod_cast amgm p1 p2 p3 (Real.exp_pos (-s k)) d

lemma good_all {n : ℕ} (hn : 21 ≤ n) : Good n := by
  rcases le_or_gt n 500 with h | h
  · exact good_small hn h
  · exact good_large h

/-- **Theorem.** For `n ≥ 21` the coefficients `c_k` of the `q`-Catalan number `C_n(q)` satisfy
`c_{k-1} c_{k+1} < c_k^2` for `72 ≤ k ≤ n(n-1) - 72`. -/
theorem qCatalan_logConcave {n : ℕ} (hn : 21 ≤ n) {C : PowerSeries ℤ} (hC : IsQCatalan n C) {k : ℕ}
    (h1 : 72 ≤ k) (h2 : k + 72 ≤ n * (n - 1)) :
    PowerSeries.coeff (k - 1) C * PowerSeries.coeff (k + 1) C < PowerSeries.coeff k C ^ 2 := by
  have g := good_all hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [isQCatalan_iff] at hC
  subst hC
  simp only [Polynomial.coeff_coe, Nat.add_sub_cancel] at *
  change a m (k - 1) * a m (k + 1) < a m k ^ 2
  unfold Good at g
  simp only [Nat.add_sub_cancel] at g
  rw [mul_comm (m + 1) m] at h2 g
  rcases le_or_gt k (m * (m + 1) / 2) with h | h
  · exact g k h1 h
  · have g' := g (m * (m + 1) - k) (by omega) (by omega)
    have e0 : a m (m * (m + 1) - k) = a m k := coeff_symm (by omega)
    have e1 : a m (m * (m + 1) - k - 1) = a m (k + 1) := by
      rw [show m * (m + 1) - k - 1 = m * (m + 1) - (k + 1) by omega]; exact coeff_symm (by omega)
    have e2 : a m (m * (m + 1) - k + 1) = a m (k - 1) := by
      rw [show m * (m + 1) - k + 1 = m * (m + 1) - (k - 1) by omega]; exact coeff_symm (by omega)
    rw [e0, e1, e2] at g'
    linarith

end QCat
