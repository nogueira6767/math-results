import QC.FarB1
import QC.Var

/-! # Lower bound for the exponent -/

open Finset

namespace QCat

/-- weight at distance `i + 1/2` from the middle -/
noncomputable def om (s : ℝ) (i : ℕ) : ℝ := 1 / (4 * Real.cosh (s / 2 * (i + 1 / 2)) ^ 2)

lemma weight_eq (y : ℝ) : Real.exp y / (1 + Real.exp y) ^ 2 = 1 / (4 * Real.cosh (y / 2) ^ 2) := by
  have h : Real.exp y = Real.exp (y / 2) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (y / 2)
  rw [h, Real.cosh_eq, div_eq_div_iff (by positivity) (by positivity)]
  have h4 : 4 * ((Real.exp (y / 2) + Real.exp (-(y / 2))) / 2) ^ 2 = (Real.exp (y / 2) + Real.exp (-(y / 2))) ^ 2 := by ring
  rw [h4, ← mul_pow, mul_add, h2]; ring

/-- pair the factors around the middle -/
lemma pair_mid (f : ℕ → ℝ) (n : ℕ) : ∑ j ∈ range (2 * n), f j = ∑ i ∈ range n, (f (n - 1 - i) + f (n + i)) := by
  rw [two_mul, sum_range_add, sum_add_distrib, sum_range_reflect]

lemma Ex_eq (n : ℕ) (s t η : ℝ) : Ex n s t η = ∑ i ∈ range n, om s i *
    ((1 - Real.cos (η + ((n:ℝ) - i) * t)) + (1 - Real.cos (η + ((n:ℝ) + 1 + i) * t))) := by
  rw [Ex, pair_mid]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  have c1 : ((n - 1 - i : ℕ) : ℝ) = n - 1 - i := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have a1 : η + ((n - 1 - i + 1 : ℕ) : ℝ) * t = η + ((n:ℝ) - i) * t := by push_cast [c1]; ring
  have a2 : η + ((n + i + 1 : ℕ) : ℝ) * t = η + ((n:ℝ) + 1 + i) * t := by push_cast; ring
  have b1 : s * ((n:ℝ) + 1 / 2 - (((n - 1 - i : ℕ) : ℝ) + 1)) / 2 = s / 2 * (i + 1 / 2) := by rw [c1]; ring
  have b2 : s * ((n:ℝ) + 1 / 2 - (((n + i : ℕ) : ℝ) + 1)) / 2 = -(s / 2 * (i + 1 / 2)) := by push_cast; ring
  rw [pj, pj, weight_eq, weight_eq, a1, a2, b1, b2, Real.cosh_neg, om]; ring

lemma om_pos (s : ℝ) (i : ℕ) : 0 < om s i := by
  have := Real.cosh_pos (s / 2 * (i + 1 / 2)); rw [om]; positivity

lemma om_anti {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') {i j : ℕ} (hij : i ≤ j) : om s' j ≤ om s i := by
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h1 : Real.cosh (s / 2 * (i + 1 / 2)) ≤ Real.cosh (s' / 2 * (j + 1 / 2)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by have := hs.trans h; positivity)]
    have := hs.trans h
    gcongr
  have := Real.cosh_pos (s / 2 * (i + 1 / 2))
  rw [om, om]
  gcongr

/-- Abel summation in the form needed -/
lemma abel {w d : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i) (hd : ∀ r, 0 ≤ ∑ i ∈ range r, d i) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, w i * d i := by
  have : ∀ n, w n * ∑ i ∈ range (n + 1), d i ≤ ∑ i ∈ range (n + 1), w i * d i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ (fun i => w i * d i), mul_add]
      have := mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hd (n + 1))
      linarith
  rcases n with _ | n
  · simp
  · exact (mul_nonneg (hw0 n) (hd _)).trans (this n)

lemma cos_window (n : ℕ) (t η : ℝ) (r : ℕ) : 2 * Real.sin (t / 2) * ∑ i ∈ range r,
    (Real.cos (η + ((n:ℝ) - i) * t) + Real.cos (η + ((n:ℝ) + 1 + i) * t)) =
    Real.sin (η + (n + r + 1 / 2) * t) - Real.sin (η + (n - r + 1 / 2) * t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih]
    have e1 : Real.sin (η + (n + (r + 1 : ℕ) + 1 / 2) * t) - Real.sin (η + (n + r + 1 / 2) * t) =
        2 * Real.sin (t / 2) * Real.cos (η + ((n:ℝ) + 1 + r) * t) := by
      rw [Real.sin_sub_sin, show (η + (n + (r + 1 : ℕ) + 1 / 2) * t - (η + (n + r + 1 / 2) * t)) / 2 = t / 2 by push_cast; ring,
        show (η + (n + (r + 1 : ℕ) + 1 / 2) * t + (η + (n + r + 1 / 2) * t)) / 2 = η + ((n:ℝ) + 1 + r) * t by push_cast; ring]
    have e2 : Real.sin (η + (n - r + 1 / 2) * t) - Real.sin (η + (n - (r + 1 : ℕ) + 1 / 2) * t) =
        2 * Real.sin (t / 2) * Real.cos (η + ((n:ℝ) - r) * t) := by
      rw [Real.sin_sub_sin, show (η + (n - r + 1 / 2) * t - (η + (n - (r + 1 : ℕ) + 1 / 2) * t)) / 2 = t / 2 by push_cast; ring,
        show (η + (n - r + 1 / 2) * t + (η + (n - (r + 1 : ℕ) + 1 / 2) * t)) / 2 = η + ((n:ℝ) - r) * t by push_cast; ring]
    linarith

/-- the exponent is at least the sum over the outer weights -/
lemma Ex_lower (n : ℕ) {s s' t η : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (ht : 0 < Real.sin (t / 2)) {R : ℕ}
    (hR : 1 / (2 * Real.sin (t / 2)) ≤ R) : ∑ i ∈ range n, (if R ≤ i then 2 * om s' i else 0) ≤ Ex n s t η := by
  rw [Ex_eq]
  have h1 := abel (w := om s) (d := fun i => (1 - Real.cos (η + ((n:ℝ) - i) * t)) + (1 - Real.cos (η + ((n:ℝ) + 1 + i) * t)) -
      (if R ≤ i then 2 else 0)) (fun i j h => om_anti hs le_rfl h) (fun i => (om_pos s i).le) (fun r => ?_) n
  · refine le_trans (b := ∑ i ∈ range n, om s i * (if R ≤ i then 2 else 0)) (sum_le_sum fun i _ => ?_)
      (sub_nonneg.1 (h1.trans (le_of_eq ?_)))
    · split_ifs
      · linarith [om_anti hs hss (le_refl i)]
      · simp
    · rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  · -- partial sums
    have hc : ∑ i ∈ range r, (if R ≤ i then (2:ℝ) else 0) = 2 * ((r - R : ℕ) : ℝ) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [sum_range_succ, ih]
        split_ifs with h
        · rw [show r + 1 - R = (r - R) + 1 by omega]; push_cast; ring
        · rw [show r + 1 - R = 0 by omega, show r - R = 0 by omega]; simp
    rw [sum_sub_distrib, hc]
    rcases le_or_gt r R with h | h
    · rw [show r - R = 0 by omega]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact sum_nonneg fun i _ => by linarith [Real.cos_le_one (η + ((n:ℝ) - i) * t), Real.cos_le_one (η + ((n:ℝ) + 1 + i) * t)]
    · have e : ∑ i ∈ range r, ((1 - Real.cos (η + ((n:ℝ) - i) * t)) + (1 - Real.cos (η + ((n:ℝ) + 1 + i) * t))) =
          2 * r - ∑ i ∈ range r, (Real.cos (η + ((n:ℝ) - i) * t) + Real.cos (η + ((n:ℝ) + 1 + i) * t)) := by
        rw [eq_sub_iff_add_eq, ← sum_add_distrib]
        rw [sum_congr rfl fun (i : ℕ) _ => show (1 - Real.cos (η + ((n:ℝ) - i) * t)) + (1 - Real.cos (η + ((n:ℝ) + 1 + i) * t)) +
          (Real.cos (η + ((n:ℝ) - i) * t) + Real.cos (η + ((n:ℝ) + 1 + i) * t)) = 2 by ring]
        simp [mul_comm]
      have w := cos_window n t η r
      set C := ∑ i ∈ range r, (Real.cos (η + ((n:ℝ) - i) * t) + Real.cos (η + ((n:ℝ) + 1 + i) * t))
      have b1 := Real.sin_le_one (η + (n + r + 1 / 2) * t)
      have b2 := Real.neg_one_le_sin (η + (n - r + 1 / 2) * t)
      have b3 : C ≤ 2 * R := by
        rw [div_le_iff₀ (by positivity)] at hR
        have : 2 * Real.sin (t / 2) * C ≤ 2 * Real.sin (t / 2) * (2 * R) := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      rw [e, Nat.cast_sub h.le]; linarith

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  have hd : ∀ x, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x => by
    refine (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv ?_
    simp
  have m : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := m Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  simp at this; linarith

lemma tanh_step {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) : Real.tanh (a + h) - Real.tanh a ≤ h / Real.cosh a ^ 2 := by
  have ca := Real.cosh_pos a
  have cb := Real.cosh_pos (a + h)
  have e : Real.tanh (a + h) - Real.tanh a = Real.sinh h / (Real.cosh a * Real.cosh (a + h)) := by
    have hs : Real.sinh h = Real.sinh (a + h) * Real.cosh a - Real.cosh (a + h) * Real.sinh a := by
      rw [← Real.sinh_sub]; congr 1; ring
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_sub_div _ _ cb.ne' ca.ne', hs, mul_comm (Real.cosh (a + h)) (Real.cosh a)]
  have h1 := sinh_le_mul_cosh hh
  have h2 : Real.cosh h * Real.cosh a ≤ Real.cosh (a + h) := by
    rw [Real.cosh_add]
    have := mul_nonneg (Real.sinh_nonneg_iff.2 ha) (Real.sinh_nonneg_iff.2 hh)
    linarith
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.sinh h * Real.cosh a ^ 2 ≤ h * Real.cosh h * Real.cosh a ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = h * Real.cosh a * (Real.cosh h * Real.cosh a) := by ring
    _ ≤ h * Real.cosh a * Real.cosh (a + h) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- telescoping bound -/
lemma om_sum {s : ℝ} (hs : 0 < s) (R n : ℕ) (hR : R ≤ n) :
    (1 / s) * (Real.tanh (s / 2 * (n + 1 / 2)) - Real.tanh (s / 2 * (R + 1 / 2))) ≤
    ∑ i ∈ range n, (if R ≤ i then 2 * om s i else 0) := by
  induction n, hR using Nat.le_induction with
  | base =>
    rw [sub_self, mul_zero]
    refine sum_nonneg fun i _ => ?_
    split_ifs
    · linarith [om_pos s i]
    · exact le_rfl
  | succ n hn ih =>
    rw [sum_range_succ, ite_eq_left hn]
    have hb : s / 2 * (((n + 1 : ℕ) : ℝ) + 1 / 2) = s / 2 * ((n:ℝ) + 1 / 2) + s / 2 := by push_cast; ring
    rw [hb]
    have key := tanh_step (a := s / 2 * ((n:ℝ) + 1 / 2)) (h := s / 2) (by positivity) (by positivity)
    have h3 : 2 * om s n = 1 / s * (s / 2 / Real.cosh (s / 2 * ((n:ℝ) + 1 / 2)) ^ 2) := by
      have := Real.cosh_pos (s / 2 * ((n:ℝ) + 1 / 2))
      rw [om]
      generalize Real.cosh (s / 2 * ((n:ℝ) + 1 / 2)) = c at *
      field_simp; norm_num
    have h4 := mul_le_mul_of_nonneg_left key (show 0 ≤ 1 / s by positivity)
    rw [h3]
    generalize Real.tanh (s / 2 * ((n:ℝ) + 1 / 2) + s / 2) = A at *
    generalize Real.tanh (s / 2 * ((n:ℝ) + 1 / 2)) = B at *
    linarith

end QCat
