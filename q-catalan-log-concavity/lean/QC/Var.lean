import QC.Size
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Monotonicity in `s`, and numerical lower bounds for the variance -/

open Set Finset

namespace QCat

lemma hd_scale {f f' : ℝ → ℝ} (hf : ∀ v, 0 < v → HasDerivAt f (f' v) v) (k : ℕ) (hk : 0 < k) {s : ℝ} (hs : 0 < s) (p : ℕ) :
    HasDerivAt (fun s : ℝ => (k : ℝ) ^ p * f (k * s)) ((k : ℝ) ^ (p + 1) * f' (k * s)) s := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * s) k s := by simpa using (hasDerivAt_id s).const_mul (k : ℝ)
  have := ((hf (k * s) (by positivity)).comp s h1).const_mul ((k : ℝ) ^ p)
  refine HasDerivAt.congr_deriv this ?_
  ring

lemma hd_K (m : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (Kf m) (-(2 * Xf m s)) s := by
  have := HasDerivAt.fun_sum (u := range m) fun j _ =>
    (hd_scale (fun v hv => hd_c1 hv) (j + 2) (by omega) hs 1).sub (hd_scale (fun v hv => hd_c1 hv) (m + 3 + j) (by omega) hs 1)
  simp only [pow_one] at this
  refine HasDerivAt.congr_deriv this ?_
  rw [Xf, ← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma hd_X (m : ℕ) {s : ℝ} (hs : 0 < s) : HasDerivAt (Xf m) (-((1 / 2) * ∑ j ∈ range m,
    (((j + 2 : ℕ) : ℝ) ^ 3 * c3 ((j + 2 : ℕ) * s) - ((m + 3 + j : ℕ) : ℝ) ^ 3 * c3 ((m + 3 + j : ℕ) * s)))) s := by
  have := (HasDerivAt.fun_sum (u := range m) fun j _ =>
    (hd_scale (fun v hv => hd_c2 hv) (j + 2) (by omega) hs 2).sub (hd_scale (fun v hv => hd_c2 hv) (m + 3 + j) (by omega) hs 2)).const_mul (1 / 2)
  refine HasDerivAt.congr_deriv this ?_
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by ring

lemma pair_le {f : ℝ → ℝ} {p : ℕ} (hf : AntitoneOn (fun v => v ^ p * f v) (Ioi 0)) {s : ℝ} (hs : 0 < s) {a b : ℕ}
    (ha : 0 < a) (hab : a ≤ b) : (b : ℝ) ^ p * f (b * s) ≤ (a : ℝ) ^ p * f (a * s) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have q1 : (0:ℝ) < (a:ℝ) * s := by positivity
  have q3 : (a:ℝ) * s ≤ (b:ℝ) * s := mul_le_mul_of_nonneg_right hab' hs.le
  have h : ((b:ℝ) * s) ^ p * f ((b:ℝ) * s) ≤ ((a:ℝ) * s) ^ p * f ((a:ℝ) * s) := hf q1 (q1.trans_le q3) q3
  rw [mul_pow, mul_pow] at h
  have hsp : 0 < s ^ p := by positivity
  refine le_of_mul_le_mul_left ?_ hsp
  linarith

lemma X_nonneg (m : ℕ) {s : ℝ} (hs : 0 < s) : 0 ≤ Xf m s := by
  rw [Xf]
  exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => sub_nonneg.2 (pair_le k2_anti hs (by omega) (by omega)))

lemma X_anti (m : ℕ) : AntitoneOn (Xf m) (Ioi 0) :=
  anti_of_deriv (fun s hs => hd_X m hs) fun s hs => by
    rw [Left.neg_nonpos_iff]
    exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => sub_nonneg.2 (pair_le k3_anti hs (by omega) (by omega)))

lemma K_anti (m : ℕ) : AntitoneOn (Kf m) (Ioi 0) :=
  anti_of_deriv (fun s hs => hd_K m hs) fun s hs => by linarith [X_nonneg m hs]

lemma ehalf : (0.60653 : ℝ) < Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) < 0.606531 := by
  have h : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  have h0 := Real.exp_pos (-(1 / 2))
  constructor
  · by_contra hc; nlinarith [not_lt.1 hc]
  · by_contra hc; nlinarith [not_lt.1 hc]

lemma ehalf_pow (k : ℕ) : (0.60653 : ℝ) ^ k ≤ Real.exp (-(k / 2)) ∧ Real.exp (-(k / 2)) ≤ 0.606531 ^ k := by
  have h : Real.exp (-(k / 2 : ℝ)) = Real.exp (-(1 / 2)) ^ k := by rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [h]
  exact ⟨pow_le_pow_left₀ (by norm_num) ehalf.1.le k, pow_le_pow_left₀ (Real.exp_pos _).le ehalf.2.le k⟩

lemma tail5 : ∫ v in Ioi (5:ℝ), v ^ 2 * c2 v ≤ 0.2509 := by
  refine (tail_k2 (by norm_num : (0:ℝ) < 5)).2.trans ?_
  have h1 := (ehalf_pow 10).2
  have h2 := (ehalf_pow 20).2
  have h3 := Real.exp_pos (-5)
  norm_num at h1 h2 ⊢
  have h4 : (0.98:ℝ) ≤ (1 - Real.exp (-5)) ^ 2 := by nlinarith
  have h5 : 2 / (1 - Real.exp (-5)) ^ 2 ≤ 2 / 0.98 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have := mul_le_mul h5 h2 (Real.exp_pos _).le (by norm_num)
  norm_num at this
  nlinarith

lemma tail5' : 0.2493 ≤ ∫ v in Ioi (5:ℝ), v ^ 2 * c2 v := by
  refine le_trans ?_ (tail_k2 (by norm_num : (0:ℝ) < 5)).1
  have h1 := (ehalf_pow 10).1
  norm_num at h1 ⊢
  linarith

lemma tail35 : ∫ v in Ioi (3.5:ℝ), v ^ 2 * c2 v ≤ 0.6578 := by
  refine (tail_k2 (by norm_num : (0:ℝ) < 3.5)).2.trans ?_
  have h1 := (ehalf_pow 7).2
  have h2 := (ehalf_pow 14).2
  have h3 := Real.exp_pos (-(7 / 2))
  norm_num at h1 h2 ⊢
  have h4 : (0.94:ℝ) ≤ (1 - Real.exp (-(7 / 2))) ^ 2 := by nlinarith
  have h5 : 2 / (1 - Real.exp (-(7 / 2))) ^ 2 ≤ 2 / 0.94 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have := mul_le_mul h5 h2 (Real.exp_pos _).le (by norm_num)
  norm_num at this
  nlinarith

lemma tail25 : ∫ v in Ioi (2.5:ℝ), v ^ 2 * c2 v ≤ 1.1622 := by
  refine (tail_k2 (by norm_num : (0:ℝ) < 2.5)).2.trans ?_
  have h1 := (ehalf_pow 5).2
  have h2 := (ehalf_pow 10).2
  have h3 := Real.exp_pos (-(5 / 2))
  norm_num at h1 h2 ⊢
  have h4 : (0.84:ℝ) ≤ (1 - Real.exp (-(5 / 2))) ^ 2 := by nlinarith
  have h5 : 2 / (1 - Real.exp (-(5 / 2))) ^ 2 ≤ 2 / 0.84 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
  have := mul_le_mul h5 h2 (Real.exp_pos _).le (by norm_num)
  norm_num at this
  nlinarith

lemma tail_mono {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') : ∫ v in Ioi u', v ^ 2 * c2 v ≤ ∫ v in Ioi u, v ^ 2 * c2 v := by
  refine MeasureTheory.setIntegral_mono_set (int2.1.mono_set (Ioi_subset_Ioi hu.le)) ?_
    (Filter.Eventually.of_forall fun v hv => lt_of_le_of_lt h hv)
  refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun v hv => ?_)
  exact mul_nonneg (sq_nonneg v) (c_pos (hu.trans hv)).2.1.le

lemma tail_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ ∫ v in Ioi u, v ^ 2 * c2 v :=
  le_trans (by positivity) (tail_k2 hu).1

lemma pi_sq_gt : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
lemma pi_sq_gt' : (9.8696 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d6]
lemma pi_sq_lt : Real.pi ^ 2 < (9.8697 : ℝ) := by nlinarith [Real.pi_lt_d6, Real.pi_pos]

/-- `s ≤ 1/40`, `ns ≥ 5` -/
lemma X_A1 {m : ℕ} {s : ℝ} (hs : 0 < s) (h1 : 5 ≤ ((m + 1 : ℕ) : ℝ) * s) (h2 : s ≤ 1 / 40) : 1.36 ≤ s ^ 3 * Xf m s := by
  have h := X_lower m hs
  have a1 : (5:ℝ) ≤ ((m + 2 : ℕ) : ℝ) * s := by push_cast at *; linarith
  have t1 := (tail_mono (by norm_num) a1).trans tail5
  have t2 := tail_nonneg (u := ((2 * m + 2 : ℕ) : ℝ) * s) (by positivity)
  linarith [pi_sq_gt']

/-- `s ≤ 1/100`, `ns ≥ 3.5` -/
lemma X_A2 {m : ℕ} {s : ℝ} (hs : 0 < s) (h1 : 3.5 ≤ ((m + 1 : ℕ) : ℝ) * s) (h2 : s ≤ 1 / 100) : 0.97 ≤ s ^ 3 * Xf m s := by
  have h := X_lower m hs
  have a1 : (3.5:ℝ) ≤ ((m + 2 : ℕ) : ℝ) * s := by push_cast at *; linarith
  have t1 := (tail_mono (by norm_num) a1).trans tail35
  have t2 := tail_nonneg (u := ((2 * m + 2 : ℕ) : ℝ) * s) (by positivity)
  linarith [pi_sq_gt']

/-- `ns ≤ 2.5` -/
lemma X_B1 {m : ℕ} (hm : 500 ≤ m) {s : ℝ} (hs : 0 < s) (h1 : ((m + 1 : ℕ) : ℝ) * s ≤ 2.5) :
    0.038 * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ Xf m s := by
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  set s0 := 2.5 / n with hs0
  have p0 : 0 < s0 := by positivity
  have e0 : n * s0 = 2.5 := by rw [hs0]; field_simp
  have s0le : s0 ≤ 0.005 := by rw [hs0, div_le_iff₀ hn0]; linarith
  have hle : s ≤ s0 := by rw [hs0, le_div_iff₀ hn0]; linarith
  refine le_trans ?_ (X_anti m hs p0 hle)
  have h := X_lower m p0
  have a1 : (2.5:ℝ) ≤ ((m + 2 : ℕ) : ℝ) * s0 := by
    have : ((m + 2 : ℕ) : ℝ) = n + 1 := by rw [hnd]; push_cast; ring
    rw [this]; linarith
  have a2 : ((2 * m + 2 : ℕ) : ℝ) * s0 = 5 := by
    have : ((2 * m + 2 : ℕ) : ℝ) = 2 * n := by rw [hnd]; push_cast; ring
    rw [this]; linarith
  have t1 := (tail_mono (by norm_num) a1).trans tail25
  rw [a2] at h
  have key : 0.6 ≤ s0 ^ 3 * Xf m s0 := by linarith [pi_sq_gt', tail5']
  have e3 : n ^ 3 * s0 ^ 3 = 15.625 := by rw [← mul_pow, e0]; norm_num
  have : n ^ 3 * 0.6 ≤ n ^ 3 * (s0 ^ 3 * Xf m s0) := by gcongr
  rw [← mul_assoc, e3] at this
  have p3 : 0 < n ^ 3 := by positivity
  linarith

/-- `ns ≤ 3.5` -/
lemma X_B2 {m : ℕ} (hm : 500 ≤ m) {s : ℝ} (hs : 0 < s) (h1 : ((m + 1 : ℕ) : ℝ) * s ≤ 3.5) :
    0.0228 * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ Xf m s := by
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  set s0 := 3.5 / n with hs0
  have p0 : 0 < s0 := by positivity
  have e0 : n * s0 = 3.5 := by rw [hs0]; field_simp
  have s0le : s0 ≤ 0.007 := by rw [hs0, div_le_iff₀ hn0]; linarith
  have hle : s ≤ s0 := by rw [hs0, le_div_iff₀ hn0]; linarith
  refine le_trans ?_ (X_anti m hs p0 hle)
  have h := X_lower m p0
  have a1 : (3.5:ℝ) ≤ ((m + 2 : ℕ) : ℝ) * s0 := by
    have : ((m + 2 : ℕ) : ℝ) = n + 1 := by rw [hnd]; push_cast; ring
    rw [this]; linarith
  have t1 := (tail_mono (by norm_num) a1).trans tail35
  have t2 := tail_nonneg (u := ((2 * m + 2 : ℕ) : ℝ) * s0) (by positivity)
  have key : 0.978 ≤ s0 ^ 3 * Xf m s0 := by linarith [pi_sq_gt']
  have e3 : n ^ 3 * s0 ^ 3 = 42.875 := by rw [← mul_pow, e0]; norm_num
  have : n ^ 3 * 0.978 ≤ n ^ 3 * (s0 ^ 3 * Xf m s0) := by gcongr
  rw [← mul_assoc, e3] at this
  have p3 : 0 < n ^ 3 := by positivity
  linarith

end QCat
