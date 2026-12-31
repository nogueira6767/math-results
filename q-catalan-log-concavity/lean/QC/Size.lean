import QC.Sums
import QC.Near
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Size of the mean, the variance and the higher coefficients -/

open Set MeasureTheory Finset Filter Topology

namespace QCat

lemma pair_sum {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (m : ℕ) :
    ∑ j ∈ range m, (f (m + 3 + j) + f (j + 2)) ≤ ∑ k ∈ range (2 * m + 2), f (k + 1) := by
  rw [show 2 * m + 2 = (m + 2) + m by omega, sum_range_add, sum_range_succ', sum_range_succ, sum_add_distrib]
  have : ∑ j ∈ range m, f (m + 3 + j) = ∑ j ∈ range m, f (m + 2 + j + 1) :=
    sum_congr rfl fun j _ => by rw [show m + 3 + j = m + 2 + j + 1 by omega]
  rw [this]
  have h1 := hf (0 + 1)
  have h2 := hf (m + 1 + 1)
  linarith

lemma anti_pt {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0)) {s : ℝ} (hs : 0 < s) (k : ℕ) {v : ℝ}
    (h1 : k * s < v) (h2 : v ≤ (k + 1) * s) : f (((k + 1 : ℕ) : ℝ) * s) ≤ f v := by
  have h0 : 0 < v := lt_of_le_of_lt (by positivity) h1
  exact hf h0 (by push_cast; exact lt_of_lt_of_le h0 h2) (by push_cast; exact h2)

lemma Kf_le (m : ℕ) {s : ℝ} (hs : 0 < s) : Kf m s ≤ Real.pi ^ 2 / 6 / s ^ 2 := by
  have hp : ∀ k : ℕ, 0 ≤ (k : ℝ) * s * c1 (k * s) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : 0 < (k : ℝ) * s := by have : (0:ℝ) < k := by exact_mod_cast hk
                                   positivity
      exact mul_nonneg this.le (c_pos this).1.le
  have h := sum_le_int hs int1.1 (fun v hv => mul_nonneg (by positivity) (c_pos hv).1.le)
    (b := fun k => (((k + 1 : ℕ) : ℝ) * s) ^ 1 * c1 (((k + 1 : ℕ) : ℝ) * s))
    (fun k v a b => anti_pt k1_anti hs k a b) (2 * m + 2)
  rw [int1.2] at h
  have h2 := pair_sum hp m
  have h3 : s * Kf m s ≤ ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) * s * c1 ((m + 3 + j : ℕ) * s) +
      ((j + 2 : ℕ) : ℝ) * s * c1 ((j + 2 : ℕ) * s)) := by
    rw [Kf, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := hp (m + 3 + j)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h
  have := mul_le_mul_of_nonneg_left (h3.trans h2) hs.le
  nlinarith

lemma Y_bound (m : ℕ) {s : ℝ} (hs : 0 < s) : |(1 / 6) * ∑ j ∈ range m,
      (((m + 3 + j : ℕ) : ℝ) ^ 3 * c3 ((m + 3 + j : ℕ) * s) - ((j + 2 : ℕ) : ℝ) ^ 3 * c3 ((j + 2 : ℕ) * s))| ≤
      Real.pi ^ 2 / 6 / s ^ 4 := by
  have hp : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ 3 * c3 (k * s) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h0 : (0:ℝ) < k := by exact_mod_cast hk
      exact mul_nonneg (by positivity) (c_pos (by positivity)).2.2.1.le
  have h := sum_le_int hs int3.1 (fun v hv => mul_nonneg (by positivity) (c_pos hv).2.2.1.le)
    (b := fun k => (((k + 1 : ℕ) : ℝ) * s) ^ 3 * c3 (((k + 1 : ℕ) : ℝ) * s))
    (fun k v a b => anti_pt k3_anti hs k a b) (2 * m + 2)
  rw [int3.2] at h
  have h2 := pair_sum hp m
  have h3 : |∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 * c3 ((m + 3 + j : ℕ) * s) - ((j + 2 : ℕ) : ℝ) ^ 3 * c3 ((j + 2 : ℕ) * s))| ≤
      ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 3 * c3 ((m + 3 + j : ℕ) * s) + ((j + 2 : ℕ) : ℝ) ^ 3 * c3 ((j + 2 : ℕ) * s)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (hp _), abs_of_nonneg (hp _)]
  have e : s * ∑ k ∈ range (2 * m + 2), (((k + 1 : ℕ) : ℝ) * s) ^ 3 * c3 (((k + 1 : ℕ) : ℝ) * s) =
      s ^ 4 * ∑ k ∈ range (2 * m + 2), ((k + 1 : ℕ) : ℝ) ^ 3 * c3 (((k + 1 : ℕ) : ℝ) * s) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e] at h
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 6), le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity : 0 ≤ s ^ 4)
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at h
  linarith

lemma D_bound (m : ℕ) {s : ℝ} (hs : 0 < s) : (1 / 24) * ∑ j ∈ range m,
      (((m + 3 + j : ℕ) : ℝ) ^ 4 * c4 ((m + 3 + j : ℕ) * s) + ((j + 2 : ℕ) : ℝ) ^ 4 * c4 ((j + 2 : ℕ) * s)) ≤
      Real.pi ^ 2 / 6 * (1 + s + (s + s ^ 2) / 12) / s ^ 5 := by
  have hp : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ 4 * c4 (k * s) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h0 : (0:ℝ) < k := by exact_mod_cast hk
      exact mul_nonneg (by positivity) (c_pos (by positivity)).2.2.2.le
  have hi : IntegrableOn (fun v => (1 + s) * (v ^ 4 * c4 v) + (s + s ^ 2) * (v ^ 2 * c2 v)) (Set.Ioi 0) :=
    (int4.1.const_mul _).add (int2.1.const_mul _)
  have h := sum_le_int hs hi (fun v hv => add_nonneg
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (c_pos hv).2.2.2.le))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (c_pos hv).2.1.le)))
    (b := fun k => (((k + 1 : ℕ) : ℝ) * s) ^ 4 * c4 (((k + 1 : ℕ) : ℝ) * s))
    (fun k v a b => by
      have h0 : 0 < v := lt_of_le_of_lt (by positivity) a
      have hw : 0 < ((k + 1 : ℕ) : ℝ) * s := by positivity
      have h1 := anti_pt k2_anti hs k a b
      have hle : ((k + 1 : ℕ) : ℝ) * s ≤ v + s := by push_cast; nlinarith
      set u := ((k + 1 : ℕ) : ℝ) * s
      have p1 := (c_pos hw).2.1
      have p2 := (c_pos h0).2.1
      have q1 : 0 ≤ u ^ 2 * c2 u := by positivity
      rw [c4_eq hw, c4_eq h0]
      have e1 : (u ^ 2 * c2 u) ^ 2 ≤ (v ^ 2 * c2 v) ^ 2 := pow_le_pow_left₀ q1 h1 2
      have e2 : u ^ 2 ≤ (1 + s) * v ^ 2 + (s + s ^ 2) := by
        have : u ^ 2 ≤ (v + s) ^ 2 := pow_le_pow_left₀ hw.le hle 2
        nlinarith [mul_nonneg hs.le (sq_nonneg (v - 1))]
      have e3 : u ^ 2 * (u ^ 2 * c2 u) ≤ ((1 + s) * v ^ 2 + (s + s ^ 2)) * (v ^ 2 * c2 v) :=
        mul_le_mul e2 h1 q1 (by positivity)
      have e4 : 0 ≤ s * (v ^ 2 * c2 v) ^ 2 := by positivity
      nlinarith) (2 * m + 2)
  rw [integral_add (int4.1.const_mul _) (int2.1.const_mul _), integral_const_mul, integral_const_mul, int4.2, int2.2] at h
  have h2 := pair_sum hp m
  have e : s * ∑ k ∈ range (2 * m + 2), (((k + 1 : ℕ) : ℝ) * s) ^ 4 * c4 (((k + 1 : ℕ) : ℝ) * s) =
      s ^ 5 * ∑ k ∈ range (2 * m + 2), ((k + 1 : ℕ) : ℝ) ^ 4 * c4 (((k + 1 : ℕ) : ℝ) * s) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e] at h
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s ^ 5)
  rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h
  linarith

/-- `∫_u^∞ v^2 e^{-av}` -/
lemma tail_exp {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ => v ^ 2 * Real.exp (-(a * v))) (Set.Ioi u) ∧
    ∫ v in Set.Ioi u, v ^ 2 * Real.exp (-(a * v)) = (u ^ 2 / a + 2 * u / a ^ 2 + 2 / a ^ 3) * Real.exp (-(a * u)) := by
  have hi := (int_pow_exp 2 ha).1.mono_set (Set.Ioi_subset_Ioi hu)
  refine ⟨hi, ?_⟩
  have hd : ∀ x ∈ Set.Ici u, HasDerivAt (fun v : ℝ => -((v ^ 2 / a + 2 * v / a ^ 2 + 2 / a ^ 3) * Real.exp (-(a * v))))
      (x ^ 2 * Real.exp (-(a * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => v ^ 2 / a + 2 * v / a ^ 2 + 2 / a ^ 3) (2 * x / a + 2 / a ^ 2) x := by
      have := ((((hasDerivAt_id x).pow 2).div_const a).add (((hasDerivAt_id x).const_mul 2).div_const (a ^ 2))).add_const (2 / a ^ 3)
      refine HasDerivAt.congr_deriv this ?_
      simp
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (-(a * v))) (Real.exp (-(a * x)) * (-a)) x := by
      have := ((hasDerivAt_id x).const_mul a).neg.exp
      refine HasDerivAt.congr_deriv this ?_
      simp
    refine HasDerivAt.congr_deriv (h1.mul h2).neg ?_
    field_simp; ring
  have hlim : Tendsto (fun v : ℝ => -((v ^ 2 / a + 2 * v / a ^ 2 + 2 / a ^ 3) * Real.exp (-(a * v)))) atTop (𝓝 0) := by
    have t : ∀ n : ℕ, Tendsto (fun v : ℝ => v ^ n * Real.exp (-(a * v))) atTop (𝓝 0) := by
      intro n
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop ha)
      have h2 := h.const_mul ((1 / a) ^ n)
      rw [mul_zero] at h2
      refine h2.congr fun v => ?_
      simp only [Function.comp, id]
      rw [mul_pow, one_div, inv_pow]
      field_simp
    have := (((t 2).const_mul (1 / a)).add ((t 1).const_mul (2 / a ^ 2))).add ((t 0).const_mul (2 / a ^ 3))
    have := this.neg
    simp only [mul_zero, add_zero, neg_zero] at this
    refine this.congr fun v => ?_
    ring
  have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim
  rw [this]; ring

lemma c2_split {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    Real.exp (-v) ≤ c2 v ∧ c2 v ≤ Real.exp (-v) + 2 / (1 - Real.exp (-u)) ^ 2 * Real.exp (-(2 * v)) := by
  have hv := hu.trans_le h
  have h1 : 0 < 1 - Real.exp (-u) := by linarith [exp_neg_lt hu]
  have h2 : 0 < 1 - Real.exp (-v) := by linarith [exp_neg_lt hv]
  have h3 : 1 - Real.exp (-u) ≤ 1 - Real.exp (-v) := by
    have := Real.exp_le_exp.2 (neg_le_neg h); linarith
  have hy := Real.exp_pos (-v)
  constructor
  · rw [c2, le_div_iff₀ (by positivity)]
    have : (1 - Real.exp (-v)) ^ 2 ≤ 1 := pow_le_one₀ h2.le (by linarith)
    nlinarith
  · have e : c2 v = Real.exp (-v) + Real.exp (-v) ^ 2 * (2 - Real.exp (-v)) / (1 - Real.exp (-v)) ^ 2 := by
      rw [c2]; field_simp; ring
    rw [e, show Real.exp (-(2 * v)) = Real.exp (-v) ^ 2 by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring, div_mul_eq_mul_div]
    refine add_le_add le_rfl (div_le_div₀ (by positivity) (by nlinarith [sq_nonneg (Real.exp (-v))]) (by positivity) (pow_le_pow_left₀ h1.le h3 2))

/-- bounds for the tail of `∫ v^2 c_2` -/
lemma tail_k2 {u : ℝ} (hu : 0 < u) :
    (u ^ 2 + 2 * u + 2) * Real.exp (-u) ≤ ∫ v in Set.Ioi u, v ^ 2 * c2 v ∧
    ∫ v in Set.Ioi u, v ^ 2 * c2 v ≤ (u ^ 2 + 2 * u + 2) * Real.exp (-u) +
      2 / (1 - Real.exp (-u)) ^ 2 * ((u ^ 2 / 2 + u / 2 + 1 / 4) * Real.exp (-(2 * u))) := by
  have t1 := tail_exp one_pos hu.le
  have t2 := tail_exp two_pos hu.le
  have hi := int2.1.mono_set (Set.Ioi_subset_Ioi hu.le)
  constructor
  · have := setIntegral_mono_on t1.1 hi measurableSet_Ioi fun v hv => by
      have hv : u < v := hv
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (c2_split hu hv.le).1 (sq_nonneg v)
    rw [t1.2] at this
    norm_num at this ⊢; exact this
  · have := setIntegral_mono_on hi (t1.1.add (t2.1.const_mul (2 / (1 - Real.exp (-u)) ^ 2))) measurableSet_Ioi fun v hv => by
      have hv : u < v := hv
      have := mul_le_mul_of_nonneg_left (c2_split hu hv.le).2 (sq_nonneg v)
      simp only [Pi.add_apply]
      rw [one_mul]
      refine this.trans (le_of_eq (by ring))
    rw [integral_add' t1.1 (t2.1.const_mul _), integral_const_mul, t1.2, t2.2] at this
    refine this.trans (le_of_eq ?_)
    rw [one_mul]; ring

/-- lower bound of the variance -/
lemma X_lower (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Real.pi ^ 2 / 3 - 2 * (∫ v in Set.Ioi (((m + 2 : ℕ) : ℝ) * s), v ^ 2 * c2 v) +
      (∫ v in Set.Ioi (((2 * m + 2 : ℕ) : ℝ) * s), v ^ 2 * c2 v) - 2 * s ≤ 2 * s ^ 3 * Xf m s := by
  set k : ℝ → ℝ := fun v => v ^ 2 * c2 v with hk
  have hi : IntegrableOn k (Set.Ioi 0) := int2.1
  have ii : ∀ {a b : ℝ}, 0 ≤ a → IntervalIntegrable k volume a b ∨ b < a := by
    intro a b ha
    rcases le_or_gt a b with h | h
    · left; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
      exact hi.mono_set fun v hv => lt_of_le_of_lt ha hv.1
    · right; exact h
  have hstep : ∀ i : ℕ, IntervalIntegrable k volume ((i : ℝ) * s) (((i + 1 : ℕ) : ℝ) * s) := fun i =>
    (ii (by positivity)).resolve_right (by push_cast; nlinarith)
  have ub : ∀ i : ℕ, 1 ≤ i → ∫ v in ((i : ℝ) * s)..(((i + 1 : ℕ) : ℝ) * s), k v ≤ s * k (i * s) := by
    intro i hi1
    have h0 : (0:ℝ) < i := by exact_mod_cast hi1
    have := intervalIntegral.integral_mono_on (by push_cast; nlinarith) (hstep i) (intervalIntegrable_const (c := k (i * s)))
      fun v hv => k2_anti (show (0:ℝ) < i * s by positivity) (show 0 < v from lt_of_lt_of_le (by positivity) hv.1) hv.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine this.trans (le_of_eq ?_); push_cast; ring
  have lb : ∀ i : ℕ, s * k (((i + 1 : ℕ) : ℝ) * s) ≤ ∫ v in ((i : ℝ) * s)..(((i + 1 : ℕ) : ℝ) * s), k v := by
    intro i
    have := intervalIntegral.integral_mono_on_of_le_Ioo (by push_cast; nlinarith) (intervalIntegrable_const (c := k (((i + 1 : ℕ) : ℝ) * s))) (hstep i)
      fun v hv => anti_pt k2_anti hs i hv.1 (by have := hv.2.le; push_cast at this; exact this)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine le_trans (le_of_eq ?_) this; push_cast; ring
  have s1 : ∫ v in ((2 : ℕ) * s : ℝ)..(((m + 2 : ℕ) : ℝ) * s), k v ≤ ∑ j ∈ range m, s * k (((j + 2 : ℕ) : ℝ) * s) := by
    have := intervalIntegral.sum_integral_adjacent_intervals (n := m) (a := fun j => ((j + 2 : ℕ) : ℝ) * s) (f := k) (μ := volume)
      (fun j _ => hstep (j + 2))
    simp only [zero_add] at this
    rw [← this]
    exact sum_le_sum fun j _ => ub (j + 2) (by omega)
  have s2 : ∑ j ∈ range m, s * k (((m + 3 + j : ℕ) : ℝ) * s) ≤ ∫ v in (((m + 2 : ℕ) : ℝ) * s)..(((2 * m + 2 : ℕ) : ℝ) * s), k v := by
    have := intervalIntegral.sum_integral_adjacent_intervals (n := m) (a := fun j => ((m + 2 + j : ℕ) : ℝ) * s) (f := k) (μ := volume)
      (fun j _ => hstep (m + 2 + j))
    simp only [add_zero] at this
    rw [show 2 * m + 2 = m + 2 + m by omega, ← this]
    exact sum_le_sum fun j _ => by rw [show m + 3 + j = m + 2 + j + 1 by omega]; exact lb (m + 2 + j)
  have io : ∀ a : ℝ, 0 ≤ a → ∀ b, a ≤ b → ∫ v in a..b, k v = (∫ v in Set.Ioi a, k v) - ∫ v in Set.Ioi b, k v := by
    intro a ha b hab
    rw [intervalIntegral.integral_of_le hab, ← Ioc_union_Ioi_eq_Ioi hab, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set fun v hv => lt_of_le_of_lt ha hv.1) (hi.mono_set (Set.Ioi_subset_Ioi (ha.trans hab)))]
    ring
  have s0 : ∫ v in (0:ℝ)..((2 : ℕ) * s : ℝ), k v ≤ 2 * s := by
    have h2s : (0:ℝ) ≤ (2 : ℕ) * s := by positivity
    have := intervalIntegral.integral_mono_on_of_le_Ioo h2s ((ii le_rfl).resolve_right (not_lt.2 h2s)) (intervalIntegrable_const (c := (1:ℝ)))
      fun v hv => k2_le_one hv.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    refine this.trans (le_of_eq ?_); push_cast; ring
  have tot : ∫ v in Set.Ioi (0:ℝ), k v = Real.pi ^ 2 / 3 := by
    rw [hk, int2.2]; norm_num [Nat.factorial]; ring
  have m2 : ((2 : ℕ) : ℝ) * s ≤ ((m + 2 : ℕ) : ℝ) * s := by
    have : ((2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    gcongr
  have m3 : ((m + 2 : ℕ) : ℝ) * s ≤ ((2 * m + 2 : ℕ) : ℝ) * s := by
    have : ((m + 2 : ℕ) : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ 2 * m + 2)
    gcongr
  rw [io _ (by positivity) _ m2] at s1
  rw [io _ (by positivity) _ m3] at s2
  rw [io _ le_rfl _ (by positivity), tot] at s0
  have e : 2 * s ^ 3 * Xf m s = ∑ j ∈ range m, s * k (((j + 2 : ℕ) : ℝ) * s) - ∑ j ∈ range m, s * k (((m + 3 + j : ℕ) : ℝ) * s) := by
    rw [Xf, ← sum_sub_distrib, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by rw [hk]; ring
  rw [e]
  show Real.pi ^ 2 / 3 - 2 * (∫ v in Set.Ioi (((m + 2 : ℕ) : ℝ) * s), k v) +
      (∫ v in Set.Ioi (((2 * m + 2 : ℕ) : ℝ) * s), k v) - 2 * s ≤ _
  clear_value k
  clear io lb ub hstep ii e tot m2 m3
  generalize (∫ v in Set.Ioi (((m + 2 : ℕ) : ℝ) * s), k v) = I1 at *
  generalize (∫ v in Set.Ioi (((2 * m + 2 : ℕ) : ℝ) * s), k v) = I2 at *
  generalize (∫ v in Set.Ioi (((2 : ℕ) : ℝ) * s), k v) = I3 at *
  generalize ∑ j ∈ range m, s * k (((j + 2 : ℕ) : ℝ) * s) = S1 at *
  generalize ∑ j ∈ range m, s * k (((m + 3 + j : ℕ) : ℝ) * s) = S2 at *
  linarith

/-- upper bound of the variance -/
lemma X_upper (m : ℕ) {s : ℝ} (hs : 0 < s) : Xf m s ≤ Real.pi ^ 2 / 6 / s ^ 3 := by
  have hp : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ 2 * c2 (k * s) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h0 : (0:ℝ) < k := by exact_mod_cast hk
      exact mul_nonneg (by positivity) (c_pos (by positivity)).2.1.le
  have h := sum_le_int hs int2.1 (fun v hv => mul_nonneg (by positivity) (c_pos hv).2.1.le)
    (b := fun k => (((k + 1 : ℕ) : ℝ) * s) ^ 2 * c2 (((k + 1 : ℕ) : ℝ) * s))
    (fun k v a b => anti_pt k2_anti hs k a b) (2 * m + 2)
  rw [int2.2, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h
  have h2 := pair_sum hp m
  have e : s * ∑ k ∈ range (2 * m + 2), (((k + 1 : ℕ) : ℝ) * s) ^ 2 * c2 (((k + 1 : ℕ) : ℝ) * s) =
      s ^ 3 * ∑ k ∈ range (2 * m + 2), ((k + 1 : ℕ) : ℝ) ^ 2 * c2 (((k + 1 : ℕ) : ℝ) * s) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e] at h
  have h3 : 2 * Xf m s ≤ ∑ j ∈ range m, (((m + 3 + j : ℕ) : ℝ) ^ 2 * c2 ((m + 3 + j : ℕ) * s) + ((j + 2 : ℕ) : ℝ) ^ 2 * c2 ((j + 2 : ℕ) * s)) := by
    rw [Xf, ← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine sum_le_sum fun j _ => ?_
    have := hp (m + 3 + j)
    linarith
  rw [le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity : 0 ≤ s ^ 3)
  linarith

end QCat
