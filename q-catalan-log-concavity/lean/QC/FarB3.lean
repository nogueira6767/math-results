import QC.FarB2

/-! # The bound on the circle when `n s ≤ 3.5`, in numbers -/

open Finset

namespace QCat

lemma tanh_ratio (x : ℝ) : Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have a := Real.exp_pos x
  have b := Real.exp_pos (-x)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h3, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination Real.exp (-x) * h2

lemma tanh_mono' {x y : ℝ} (h : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [tanh_ratio, tanh_ratio]
  have a := Real.exp_pos (-(2 * x))
  have b := Real.exp_pos (-(2 * y))
  have c : Real.exp (-(2 * y)) ≤ Real.exp (-(2 * x)) := Real.exp_le_exp.2 (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma tanh_le_of {x e τ : ℝ} (h : e ≤ Real.exp (-(2 * x))) (h2 : 1 - e ≤ τ * (1 + e)) (hτ : -1 ≤ τ) : Real.tanh x ≤ τ := by
  rw [tanh_ratio, div_le_iff₀ (by positivity)]
  nlinarith

lemma tanh_175 : 0.9413 ≤ Real.tanh 1.75 := by
  have h := (ehalf_pow 7).2
  have h5 : (0.606531:ℝ) ^ 7 ≤ 0.030199 := by norm_num
  have e : -(2 * (1.75:ℝ)) = -((7:ℕ) / 2 : ℝ) := by norm_num
  rw [tanh_ratio, e, le_div_iff₀ (by positivity)]
  linarith

lemma tanh_a : Real.tanh (1.75 / 1.8 + 0.0053) ≤ 0.7523 := by
  refine tanh_le_of (e := 0.14138) ?_ (by norm_num) (by norm_num)
  have h := (ehalf_pow 4).1
  have h2 := Real.add_one_le_exp (0.0449:ℝ)
  have h3 : Real.exp (-((4:ℕ) / 2 : ℝ)) * Real.exp 0.0449 ≤ Real.exp (-(2 * (1.75 / 1.8 + 0.0053))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
  refine le_trans ?_ h3
  calc (0.14138:ℝ) ≤ 0.60653 ^ 4 * (0.0449 + 1) := by norm_num
    _ ≤ _ := by gcongr

lemma tanh_b : Real.tanh (1.75 / 4 + 0.0053) ≤ 0.4188 := by
  refine tanh_le_of (e := 0.4098) ?_ (by norm_num) (by norm_num)
  have h := (ehalf_pow 2).1
  have h2 := Real.add_one_le_exp (0.1142:ℝ)
  have h3 : Real.exp (-((2:ℕ) / 2 : ℝ)) * Real.exp 0.1142 ≤ Real.exp (-(2 * (1.75 / 4 + 0.0053))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by norm_num)
  refine le_trans ?_ h3
  calc (0.4098:ℝ) ≤ 0.60653 ^ 2 * (0.1142 + 1) := by norm_num
    _ ≤ _ := by gcongr

lemma sin_low {n t0 t : ℝ} (hn : 501 ≤ n) (h1 : 1 ≤ t0) (h4 : t0 ≤ 4) (ht : t0 / n ≤ t) (htπ : t ≤ Real.pi) :
    0 < Real.sin (t / 2) ∧ 1 / (2 * Real.sin (t / 2)) ≤ n / t0 + 0.001 := by
  have hn0 : 0 < n := by linarith
  set x := t0 / (2 * n) with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 0.004 := by rw [hx, div_le_iff₀ (by positivity)]; linarith
  have h2 : x ≤ t / 2 := by rw [hx, show t0 / (2 * n) = t0 / n / 2 by field_simp]; linarith
  have h3 : x - x ^ 3 / 4 < Real.sin x := by
    have := Real.sin_gt_sub_cube x0
    have : 0 < x ^ 3 := by positivity
    linarith
  have h5 : Real.sin x ≤ Real.sin (t / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h2
  have h6 : x * (1 - x ^ 2 / 4) ≤ Real.sin (t / 2) := by
    calc _ = x - x ^ 3 / 4 := by ring
      _ ≤ _ := by linarith
  have h7 : 0 < 1 - x ^ 2 / 4 := by nlinarith
  have h8 : 0 < x * (1 - x ^ 2 / 4) := by positivity
  refine ⟨h8.trans_le h6, ?_⟩
  have h9 : n / t0 = 1 / (2 * x) := by rw [hx]; field_simp
  calc 1 / (2 * Real.sin (t / 2)) ≤ 1 / (2 * (x * (1 - x ^ 2 / 4))) := by gcongr
    _ ≤ 1 / (2 * x) + 0.001 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 / (2 * x) + 0.001) * (2 * (x * (1 - x ^ 2 / 4))) = (1 + 0.002 * x) * (1 - x ^ 2 / 4) := by field_simp; ring
        rw [this]
        have : 0 ≤ x * (0.004 - x) := mul_nonneg x0.le (by linarith)
        have h10 : 0.002 * x * (x ^ 2 / 4) ≤ 0.001 * x := by nlinarith [sq_nonneg x]
        nlinarith
    _ = _ := by rw [h9]

lemma gfB_pt {m : ℕ} (hm : 500 ≤ m) {s t t0 τ : ℝ} (hs : 0 < s) (hu : ((m + 1 : ℕ) : ℝ) * s ≤ 3.5) (h1 : 1.8 ≤ t0) (h4 : t0 ≤ 4)
    (ht : t0 / ((m + 1 : ℕ) : ℝ) ≤ t) (htπ : t ≤ Real.pi) (hτ : Real.tanh (1.75 / t0 + 0.0053) ≤ τ) :
    ‖gf m s t‖ ≤ 4.02 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((0.9413 - τ) / 3.5 * ((m + 1 : ℕ) : ℝ))) := by
  have hn : (501:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 501 ≤ m + 1)
  have key : ∀ η, (0.9413 - τ) / 3.5 * ((m + 1 : ℕ) : ℝ) ≤ Ex (m + 1) s t η := by
    intro η
    obtain ⟨p1, p2⟩ := sin_low hn (by linarith) h4 ht htπ
    set n : ℝ := ((m + 1 : ℕ) : ℝ) with hnd
    have hn0 : 0 < n := by linarith
    set R := ⌈n / t0 + 0.001⌉₊ with hR
    have t00 : 0 < t0 := by linarith
    have r1 : n / t0 + 0.001 ≤ R := Nat.le_ceil _
    have r2 : (R:ℝ) < n / t0 + 0.001 + 1 := Nat.ceil_lt_add_one (by positivity)
    have r3 : n / t0 ≤ 0.56 * n := by rw [div_le_iff₀ t00]; nlinarith
    have r4 : R ≤ m + 1 := by
      have : (R:ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by rw [← hnd]; linarith
      exact_mod_cast this
    have hs' : s ≤ 3.5 / n := by rw [le_div_iff₀ hn0]; linarith
    refine le_trans ?_ (Ex_lower (m + 1) hs.le hs' p1 (p2.trans r1))
    refine le_trans ?_ (om_sum (by positivity) R (m + 1) r4)
    rw [← hnd]
    have q1 : 0.9413 ≤ Real.tanh (3.5 / n / 2 * (n + 1 / 2)) := by
      refine tanh_175.trans (tanh_mono' ?_)
      rw [show 3.5 / n / 2 * (n + 1 / 2) = 1.75 + 0.875 / n by field_simp; ring]
      have : 0 < 0.875 / n := by positivity
      linarith
    have q2 : Real.tanh (3.5 / n / 2 * (R + 1 / 2)) ≤ τ := by
      refine (tanh_mono' ?_).trans hτ
      calc 3.5 / n / 2 * (R + 1 / 2) ≤ 3.5 / n / 2 * (n / t0 + 1.501) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1.75 / t0 + 2.62675 / n := by field_simp; ring
        _ ≤ _ := by
          have : 2.62675 / n ≤ 0.0053 := by rw [div_le_iff₀ hn0]; linarith
          linarith
    calc (0.9413 - τ) / 3.5 * n = 1 / (3.5 / n) * (0.9413 - τ) := by field_simp
      _ ≤ _ := by gcongr
  refine (gf_farB hs key).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  nlinarith

end QCat
