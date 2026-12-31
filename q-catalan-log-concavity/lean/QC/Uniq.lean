import QC.FacB
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The two expansions have the same first two coefficients -/

open Filter Topology Set

namespace QCat

lemma exp_second (a b : ℂ) {C : ℝ} (hC : 0 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ ρ : ℂ, ‖ρ‖ ≤ C * t ^ 3 →
    ‖Complex.exp (a * t + b * t ^ 2 + ρ) - (1 + a * t + (b + a ^ 2 / 2) * t ^ 2)‖ ≤ K * t ^ 3 := by
  set K := ‖a‖ + ‖b‖ + C with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C + (‖b‖ + C) * (2 * K) / 2 + K ^ 3 * Real.exp K, by positivity, fun t h0 h1 ρ hρ => ?_⟩
  have t2 : t ^ 2 ≤ t := by nlinarith
  have t3 : t ^ 3 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have nt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_of_nonneg h0.le]
  set z := a * t + b * t ^ 2 + ρ with hz
  have na : ‖a * t‖ = ‖a‖ * t := by rw [norm_mul, nt]
  have nb : ‖b * (t : ℂ) ^ 2‖ = ‖b‖ * t ^ 2 := by rw [norm_mul, norm_pow, nt]
  have d1 : ‖b * t ^ 2 + ρ‖ ≤ (‖b‖ + C) * t ^ 2 := by
    refine (norm_add_le _ _).trans ?_; rw [nb]; nlinarith [mul_le_mul_of_nonneg_left t3 hC]
  have nz : ‖z‖ ≤ K * t := by
    rw [hz, add_assoc]; refine (norm_add_le _ _).trans ?_
    rw [na]; nlinarith [mul_le_mul_of_nonneg_left t2 (show 0 ≤ ‖b‖ + C by positivity)]
  have r1 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ K ^ 3 * Real.exp K * t ^ 3 := by
    have := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    refine this.trans ?_
    calc ‖z‖ ^ 3 * Real.exp ‖z‖ ≤ (K * t) ^ 3 * Real.exp K := by
          gcongr
          exact nz.trans (by nlinarith)
      _ = _ := by ring
  have r2 : ‖(b * t ^ 2 + ρ) * (z + a * t)‖ ≤ (‖b‖ + C) * (2 * K) * t ^ 3 := by
    rw [norm_mul]
    have : ‖z + a * t‖ ≤ 2 * K * t := by
      refine (norm_add_le _ _).trans ?_
      rw [na]; nlinarith [norm_nonneg a, norm_nonneg b]
    calc _ ≤ ((‖b‖ + C) * t ^ 2) * (2 * K * t) := by gcongr
      _ = _ := by ring
  have e : Complex.exp z - (1 + a * t + (b + a ^ 2 / 2) * t ^ 2) =
      (Complex.exp z - (1 + z + z ^ 2 / 2)) + ρ + (b * t ^ 2 + ρ) * (z + a * t) / 2 := by
    rw [hz]; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith

lemma coeff_zero {a b : ℂ} {K η : ℝ} (hη : 0 < η) (h : ∀ t : ℝ, 0 < t → t ≤ η → ‖a * t + b * t ^ 2‖ ≤ K * t ^ 3) :
    a = 0 ∧ b = 0 := by
  have mem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ η := by
    filter_upwards [Ioc_mem_nhdsGT hη] with t ht using ht
  have nt : ∀ t : ℝ, 0 < t → ‖(t : ℂ)‖ = t := fun t ht => Complex.norm_of_nonneg ht.le
  have h1 : ∀ t : ℝ, 0 < t → t ≤ η → ‖a + b * t‖ ≤ K * t ^ 2 := fun t h0 h2 => by
    have := h t h0 h2
    rw [show a * t + b * (t : ℂ) ^ 2 = (a + b * t) * t by ring, norm_mul, nt t h0] at this
    exact le_of_mul_le_mul_right (by linarith) h0
  have cont : ∀ f : ℝ → ℝ, Continuous f → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun f hf =>
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha : a = 0 := by
    have := le_of_tendsto_of_tendsto (cont (fun t : ℝ => ‖a + b * t‖) (by fun_prop))
      (cont (fun t : ℝ => K * t ^ 2) (by fun_prop)) (mem.mono fun t ht => h1 t ht.1 ht.2)
    simpa using this
  refine ⟨ha, ?_⟩
  subst ha
  have h2 : ∀ t : ℝ, 0 < t → t ≤ η → ‖b‖ ≤ K * t := fun t h0 h2 => by
    have := h1 t h0 h2
    rw [zero_add, norm_mul, nt t h0] at this
    exact le_of_mul_le_mul_right (by linarith) h0
  have := le_of_tendsto_of_tendsto tendsto_const_nhds
      (cont (fun t : ℝ => K * t) (by fun_prop)) (mem.mono fun t ht => h2 t ht.1 ht.2)
  simpa using this

/-- the closed forms -/
lemma coeffs_eq {v : ℝ} (hv : 0 < v) : B1 v - 1 / 2 = c1 v - 1 / v ∧ B2 v = (c2 v - 1 / v ^ 2) / 2 := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_d2
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hy : ((1 - Real.exp (-v) : ℝ) : ℂ) ≠ 0 := by
    have := exp_neg_lt hv; exact_mod_cast (by linarith : (1 - Real.exp (-v)) ≠ 0)
  set β := B1 v - 1 / 2 with hβ
  have hD0 : 0 ≤ DB (1 / 3) 1 := by
    have h90 : 1 ≤ Real.pi ^ 4 / 90 := by nlinarith [pow_le_pow_left₀ (by norm_num) hp3.le 4]
    have : 0 < 1 - 1 / (4 * Real.pi) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [DB]; have : 0 ≤ Real.pi ^ 4 / 90 - 1 := by linarith
    positivity
  have hc4 : 0 ≤ c4 v := by
    have := exp_neg_lt hv; have h0 := Real.exp_pos (-v)
    have : 0 < 1 - Real.exp (-v) := by linarith
    rw [c4]; positivity
  obtain ⟨K1, k1, H1⟩ := exp_second (-(c1 v) * Complex.I) (c2 v / 2) (C := |c3 v| / 6 + c4 v / 24) (by positivity)
  obtain ⟨K2, k2, H2⟩ := exp_second (-β * Complex.I) (B2 v) (C := |B3 v| / 6 + DB (1 / 3) 1) (by positivity)
  have t43 : ∀ t : ℝ, 0 < t → t ≤ 1 → t ^ 4 ≤ t ^ 3 := fun t h0 h1 =>
    pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have nI : ∀ r : ℝ, ‖(r : ℂ) * Complex.I‖ = |r| := fun r => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have main : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖(-(c1 v) * Complex.I + β * Complex.I + 1 / v * Complex.I) * t +
        ((c2 v / 2 + (-(c1 v) * Complex.I) ^ 2 / 2) - (B2 v + (-β * Complex.I) ^ 2 / 2) + β / v) * t ^ 2‖ ≤
      (K1 + (1 + 1 / v) * K2 + ‖(B2 v + (-β * Complex.I) ^ 2 / 2 : ℂ)‖ / v) * t ^ 3 := by
    intro t h0 h1
    obtain ⟨ρ1, a1, b1⟩ := facA hv h0.le
    obtain ⟨ρ2, a2, b2⟩ := facB_raw (W := 1 / 3) hv h0.le h1 (by linarith) (by norm_num)
      (by nlinarith [sq_nonneg v]) (by norm_num)
    rw [b1, mul_assoc] at b2
    have b3 := mul_left_cancel₀ hy b2
    have p1 := H1 t h0 h1 ((t ^ 3 / 6 * c3 v : ℝ) * Complex.I + ρ1) (by
      refine (norm_add_le _ _).trans ?_
      rw [nI, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 3 / 6)]
      nlinarith [mul_le_mul_of_nonneg_right (t43 t h0 h1) hc4])
    have p2 := H2 t h0 h1 ((t ^ 3 / 6 * B3 v : ℝ) * Complex.I + ρ2) (by
      refine (norm_add_le _ _).trans ?_
      rw [nI, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 3 / 6)]
      nlinarith [mul_le_mul_of_nonneg_right (t43 t h0 h1) hD0])
    have q1 : (-(c1 v) * Complex.I * t + c2 v / 2 * t ^ 2 + ((t ^ 3 / 6 * c3 v : ℝ) * Complex.I + ρ1) : ℂ) =
        -(t * c1 v : ℝ) * Complex.I + (t ^ 2 / 2 * c2 v : ℝ) + (t ^ 3 / 6 * c3 v : ℝ) * Complex.I + ρ1 := by
      push_cast; ring
    have q2 : (-β * Complex.I * t + B2 v * t ^ 2 + ((t ^ 3 / 6 * B3 v : ℝ) * Complex.I + ρ2) : ℂ) =
        -(t * β : ℝ) * Complex.I + (t ^ 2 * B2 v : ℝ) + (t ^ 3 / 6 * B3 v : ℝ) * Complex.I + ρ2 := by
      push_cast; ring
    rw [q1, b3] at p1
    rw [q2] at p2
    set E := Complex.exp (-(t * β : ℝ) * Complex.I + (t ^ 2 * B2 v : ℝ) + (t ^ 3 / 6 * B3 v : ℝ) * Complex.I + ρ2) with hE
    have nf : ‖(1 - t / v * Complex.I : ℂ)‖ ≤ 1 + 1 / v := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_of_nonneg h0.le, Complex.norm_of_nonneg hv.le]
      gcongr
    have p3 : ‖(1 - t / v * Complex.I : ℂ) * (E - (1 + -β * Complex.I * t + (B2 v + (-β * Complex.I) ^ 2 / 2) * t ^ 2))‖ ≤
        (1 + 1 / v) * (K2 * t ^ 3) := by
      rw [norm_mul]; exact mul_le_mul nf p2 (norm_nonneg _) (by positivity)
    have p4 : ‖(B2 v + (-β * Complex.I) ^ 2 / 2 : ℂ) * (t ^ 3 / v * Complex.I)‖ ≤
        ‖(B2 v + (-β * Complex.I) ^ 2 / 2 : ℂ)‖ / v * t ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_div, norm_pow, Complex.norm_of_nonneg h0.le, Complex.norm_of_nonneg hv.le]
      exact le_of_eq (by ring)
    have e : (-(c1 v) * Complex.I + β * Complex.I + 1 / v * Complex.I) * t +
        ((c2 v / 2 + (-(c1 v) * Complex.I) ^ 2 / 2) - (B2 v + (-β * Complex.I) ^ 2 / 2) + β / v) * t ^ 2 =
        -((1 - t / v * Complex.I) * E - (1 + -(c1 v) * Complex.I * t + (c2 v / 2 + (-(c1 v) * Complex.I) ^ 2 / 2) * t ^ 2))
        + (1 - t / v * Complex.I : ℂ) * (E - (1 + -β * Complex.I * t + (B2 v + (-β * Complex.I) ^ 2 / 2) * t ^ 2))
        - (B2 v + (-β * Complex.I) ^ 2 / 2 : ℂ) * (t ^ 3 / v * Complex.I) := by
      linear_combination (β / v * t ^ 2 : ℂ) * Complex.I_sq
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_neg]
    linarith
  obtain ⟨r1, r2⟩ := coeff_zero one_pos main
  have s1 : c1 v = β + 1 / v := by
    have := congrArg Complex.im r1
    simp at this
    rw [one_div]; linarith
  refine ⟨by linarith, ?_⟩
  have s2 : (((c2 v / 2 - c1 v ^ 2 / 2) - (B2 v - β ^ 2 / 2) + β / v : ℝ) : ℂ) = 0 := by
    rw [← r2]; push_cast
    linear_combination (-(c1 v : ℂ) ^ 2 / 2 + β ^ 2 / 2) * Complex.I_sq
  have s3 : (c2 v / 2 - c1 v ^ 2 / 2) - (B2 v - β ^ 2 / 2) + β / v = 0 := by exact_mod_cast s2
  rw [s1] at s3
  field_simp at s3 ⊢
  linarith

end QCat
