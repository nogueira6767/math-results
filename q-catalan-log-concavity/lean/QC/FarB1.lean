import QC.Near
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A bound for the `q`-Catalan polynomial on circles, from the `q`-binomial theorem -/

open Finset MeasureTheory

namespace QCat

lemma G_shift (a r : ℕ) : G a (r + 1) * (1 - Polynomial.X ^ (r + 1)) = (1 - Polynomial.X ^ (a + 1)) * G (a + 1) r := by
  have h1 := G_mul a (r + 1)
  have h2 := G_mul (a + 1) r
  rw [F_succ 0 r, F_succ' a r, ← h2, zero_add] at h1
  apply mul_right_cancel₀ (F_ne 0 r)
  linear_combination h1

/-- one coefficient of a polynomial in `y` is at most its maximum on a circle -/
lemma coeff_le_max (c : ℕ → ℂ) (N : ℕ) {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : ∀ η : ℝ, ‖∑ r ∈ range N, c r * (ρ * Complex.exp (η * Complex.I)) ^ r‖ ≤ M) {k : ℕ} (hk : k < N) :
    ‖c k‖ * ρ ^ k ≤ M := by
  have hp := Real.pi_pos
  have int0 : ∀ d : ℤ, ∫ η in (0:ℝ)..(2 * Real.pi), Complex.exp ((d : ℂ) * Complex.I * η) = if d = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    intro d
    split_ifs with h
    · subst h; simp
    · have hd : (d : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
      rw [integral_exp_mul_complex hd]
      have : Complex.exp ((d : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        rw [Complex.exp_eq_one_iff]; exact ⟨d, by push_cast; ring⟩
      rw [this]; simp
  have key : ∫ η in (0:ℝ)..(2 * Real.pi), (∑ r ∈ range N, c r * (ρ * Complex.exp (η * Complex.I)) ^ r) * Complex.exp (((-(k:ℤ) : ℤ) : ℂ) * Complex.I * η) =
      ((2 * Real.pi : ℝ) : ℂ) * (c k * ρ ^ k) := by
    have e : ∀ η : ℝ, (∑ r ∈ range N, c r * (ρ * Complex.exp (η * Complex.I)) ^ r) * Complex.exp (((-(k:ℤ) : ℤ) : ℂ) * Complex.I * η) =
        ∑ r ∈ range N, (c r * ρ ^ r) * Complex.exp ((((r:ℤ) - k : ℤ) : ℂ) * Complex.I * η) := by
      intro η
      rw [sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← Complex.exp_natCast_mul]
      rw [show ∀ A B C D : ℂ, A * (B * C) * D = A * B * (C * D) by intros; ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum fun r _ => (by fun_prop : Continuous fun η : ℝ => (c r * ρ ^ r) *
      Complex.exp ((((r:ℤ) - k : ℤ) : ℂ) * Complex.I * η)).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, int0]
    rw [sum_eq_single k]
    · simp; ring
    · intro r _ hr; rw [ite_eq_right (by omega), mul_zero]
    · intro h; exact absurd (mem_range.2 hk) h
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := M)
    (f := fun η : ℝ => (∑ r ∈ range N, c r * (ρ * Complex.exp (η * Complex.I)) ^ r) * Complex.exp (((-(k:ℤ) : ℤ) : ℂ) * Complex.I * η))
    fun η _ => by
      rw [norm_mul, show ((-(k:ℤ) : ℤ) : ℂ) * Complex.I * η = ((-(k:ℝ) * η : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hM η
  rw [key, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hρ.le, Complex.norm_of_nonneg (by positivity), sub_zero,
    abs_of_pos (by positivity)] at b
  have h2 : 0 < 2 * Real.pi := by positivity
  nlinarith

/-- `‖1 + p e^{iα}‖ ≤ (1+p) exp(-p(1-cos α)/(1+p)^2)` -/
lemma factor_exp {p α : ℝ} (hp : 0 < p) : ‖1 + (p : ℂ) * Complex.exp (α * Complex.I)‖ ≤
    (1 + p) * Real.exp (-(p / (1 + p) ^ 2 * (1 - Real.cos α))) := by
  have h1 : ‖1 + (p : ℂ) * Complex.exp (α * Complex.I)‖ ^ 2 = (1 + p) ^ 2 - 2 * p * (1 - Real.cos α) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    linear_combination p ^ 2 * Real.sin_sq_add_cos_sq α
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [h1, mul_pow, ← Real.exp_natCast_mul]
  have h2 := Real.add_one_le_exp (((2:ℕ):ℝ) * -(p / (1 + p) ^ 2 * (1 - Real.cos α)))
  have h3 : 0 < (1 + p) ^ 2 := by positivity
  calc (1 + p) ^ 2 - 2 * p * (1 - Real.cos α) = (1 + p) ^ 2 * (((2:ℕ):ℝ) * -(p / (1 + p) ^ 2 * (1 - Real.cos α)) + 1) := by
        push_cast; field_simp; ring
    _ ≤ _ := by gcongr

/-- the weights -/
noncomputable def pj (n : ℕ) (s : ℝ) (j : ℕ) : ℝ := Real.exp (s * (n + 1 / 2 - (j + 1)))
noncomputable def Ex (n : ℕ) (s t η : ℝ) : ℝ := ∑ j ∈ range (2 * n),
  pj n s j / (1 + pj n s j) ^ 2 * (1 - Real.cos (η + (j + 1 : ℕ) * t))

lemma aeval_G_nonneg {x : ℝ} (hx : 0 ≤ x) (a r : ℕ) : 0 ≤ Polynomial.aeval x (G a r) := by
  induction a generalizing r with
  | zero => simp
  | succ a iha =>
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [G_succ, map_add, map_mul, map_pow, Polynomial.aeval_X]
      exact add_nonneg (iha _) (mul_nonneg (by positivity) ihr)

lemma norm_gf' (m : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) : ‖gf m s t‖ =
    ‖Polynomial.aeval (((Real.exp (-s) : ℝ) : ℂ) * Complex.exp (t * Complex.I)) (P m)‖ / Polynomial.aeval (Real.exp (-s)) (P m) := by
  rw [gf, norm_div, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (P_exp_pos m hs).le]

/-- the bound on the circle -/
lemma gf_farB {m : ℕ} {s t E : ℝ} (hs : 0 < s) (hE : ∀ η, E ≤ Ex (m + 1) s t η) :
    ‖gf m s t‖ ≤ 2 * (2 * (m + 1 : ℕ) + 1) * ((m + 1 : ℕ) + 1) * Real.exp (-E) := by
  set n := m + 1 with hn
  set x := Real.exp (-s) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := exp_neg_lt hs
  set z : ℂ := (x : ℂ) * Complex.exp (t * Complex.I) with hz
  have nz : ‖z‖ = x := by rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg x0.le]
  set ρ := Real.exp (s * (n + 1 / 2)) with hρ
  have ρ0 : 0 < ρ := Real.exp_pos _
  have hpj : ∀ j : ℕ, ρ * x ^ (j + 1) = pj n s j := fun j => by
    rw [hx, xpow_eq, hρ, ← Real.exp_add, pj]; congr 1; push_cast; ring
  -- real side
  set Tr : ℕ → ℝ := fun r => x ^ (r * (r + 1) / 2) * Polynomial.aeval x (G (2 * n - r) r) * ρ ^ r with hTr
  have T0 : ∀ r, 0 ≤ Tr r := fun r => mul_nonneg (mul_nonneg (by positivity) (aeval_G_nonneg x0.le _ _)) (by positivity)
  have hprod : ∏ j ∈ range (2 * n), (1 + pj n s j) = ∑ r ∈ range (2 * n + 1), Tr r := by
    rw [← qbinom x ρ (2 * n)]; exact prod_congr rfl fun j _ => by rw [hpj]
  have hrec : ∀ r, r < 2 * n → Tr (r + 1) * (1 - x ^ (r + 1)) = pj n s r * (1 - x ^ (2 * n - r)) * Tr r := by
    intro r hr
    have hg := congrArg (Polynomial.aeval x) (G_shift (2 * n - (r + 1)) r)
    simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X] at hg
    rw [show 2 * n - (r + 1) + 1 = 2 * n - r by omega] at hg
    have ht : (r + 1) * (r + 1 + 1) / 2 = r * (r + 1) / 2 + (r + 1) := by
      rw [show (r + 1) * (r + 1 + 1) = r * (r + 1) + (r + 1) * 2 by ring]
      exact Nat.add_mul_div_right _ _ (by norm_num)
    rw [← hpj]
    simp only [hTr]
    rw [ht]
    linear_combination (x ^ (r * (r + 1) / 2) * x ^ (r + 1) * ρ ^ r * ρ) * hg
  have hup : ∀ k, n + k ≤ 2 * n → Tr (n + k) ≤ Tr n := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      refine le_trans ?_ (ih (by omega))
      have h1 := hrec (n + k) (by omega)
      have p1 : pj n s (n + k) ≤ 1 := by
        rw [pj, Real.exp_le_one_iff]; push_cast
        have : (0:ℝ) ≤ k := by positivity
        nlinarith
      have p2 : 1 - x ^ (2 * n - (n + k)) ≤ 1 - x ^ (n + k + 1) := by
        have := pow_le_pow_of_le_one x0.le x1.le (show 2 * n - (n + k) ≤ n + k + 1 by omega); linarith
      have p3 : 0 < 1 - x ^ (n + k + 1) := one_sub_exp_pos hs (by omega)
      have p4 : 0 < 1 - x ^ (2 * n - (n + k)) := one_sub_exp_pos hs (by omega)
      have p5 : pj n s (n + k) * (1 - x ^ (2 * n - (n + k))) ≤ 1 - x ^ (n + k + 1) := by nlinarith
      refine le_of_mul_le_mul_right ?_ p3
      rw [show n + (k + 1) = n + k + 1 by omega, h1, mul_comm (Tr (n + k))]
      exact mul_le_mul_of_nonneg_right p5 (T0 _)
  have hdn : ∀ k, k ≤ n → Tr (n - k) ≤ Tr n := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      refine le_trans ?_ (ih (by omega))
      have h1 := hrec (n - (k + 1)) (by omega)
      rw [show n - (k + 1) + 1 = n - k by omega] at h1
      have p1 : 1 ≤ pj n s (n - (k + 1)) := by
        rw [pj, Real.one_le_exp_iff]
        have : ((n - (k + 1) : ℕ) : ℝ) = n - (k + 1) := by push_cast [Nat.cast_sub hk]; ring
        rw [this]
        have : (0:ℝ) ≤ k := by positivity
        nlinarith
      have p2 : 1 - x ^ (n - k) ≤ 1 - x ^ (2 * n - (n - (k + 1))) := by
        have := pow_le_pow_of_le_one x0.le x1.le (show n - k ≤ 2 * n - (n - (k + 1)) by omega); linarith
      have p3 : 0 < 1 - x ^ (n - k) := one_sub_exp_pos hs (by omega)
      have p5 : 1 - x ^ (n - k) ≤ pj n s (n - (k + 1)) * (1 - x ^ (2 * n - (n - (k + 1)))) := by nlinarith
      refine le_of_mul_le_mul_right ?_ p3
      rw [h1, mul_comm (Tr (n - (k + 1)))]
      exact mul_le_mul_of_nonneg_right p5 (T0 _)
  have hmax : ∀ r ∈ range (2 * n + 1), Tr r ≤ Tr n := by
    intro r hr
    have hr := mem_range.1 hr
    rcases le_total r n with h | h
    · have := hdn (n - r) (by omega); rwa [show n - (n - r) = r by omega] at this
    · have := hup (r - n) (by omega); rwa [show n + (r - n) = r by omega] at this
  have hsum : ∏ j ∈ range (2 * n), (1 + pj n s j) ≤ (2 * n + 1) * Tr n := by
    rw [hprod]
    refine (sum_le_sum hmax).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- complex side
  set M := (2 * n + 1) * Tr n * Real.exp (-E) with hM
  have hcirc : ∀ η : ℝ, ‖∑ r ∈ range (2 * n + 1), (z ^ (r * (r + 1) / 2) * Polynomial.aeval z (G (2 * n - r) r)) *
      ((ρ : ℂ) * Complex.exp (η * Complex.I)) ^ r‖ ≤ M := by
    intro η
    rw [← qbinom z, norm_prod]
    have h1 : ∀ j ∈ range (2 * n), ‖1 + (ρ : ℂ) * Complex.exp (η * Complex.I) * z ^ (j + 1)‖ ≤
        (1 + pj n s j) * Real.exp (-(pj n s j / (1 + pj n s j) ^ 2 * (1 - Real.cos (η + (j + 1 : ℕ) * t)))) := by
      intro j _
      have e : (ρ : ℂ) * Complex.exp (η * Complex.I) * z ^ (j + 1) = ((pj n s j : ℝ) : ℂ) * Complex.exp ((η + (j + 1 : ℕ) * t : ℝ) * Complex.I) := by
        rw [← hpj, hz, mul_pow, ← Complex.exp_natCast_mul]
        rw [show ((η + (j + 1 : ℕ) * t : ℝ) : ℂ) * Complex.I = η * Complex.I + ((j + 1 : ℕ) : ℂ) * (t * Complex.I) by push_cast; ring,
          Complex.exp_add]
        push_cast; ring
      rw [e]; exact factor_exp (Real.exp_pos _)
    refine (prod_le_prod₀ (fun j _ => norm_nonneg _) h1).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
    have h2 : Real.exp (-∑ j ∈ range (2 * n), pj n s j / (1 + pj n s j) ^ 2 * (1 - Real.cos (η + (j + 1 : ℕ) * t))) ≤ Real.exp (-E) :=
      Real.exp_le_exp.2 (neg_le_neg (hE η))
    exact mul_le_mul hsum h2 (Real.exp_pos _).le (mul_nonneg (by positivity) (T0 _))
  have c1 := coeff_le_max _ _ ρ0 hcirc (k := n) (by omega)
  have c2 := coeff_le_max _ _ ρ0 hcirc (k := n + 1) (by omega)
  simp only [norm_mul, norm_pow, nz] at c1 c2
  rw [show 2 * n - n = n by omega] at c1
  rw [show 2 * n - (n + 1) = m by omega] at c2
  have Tn : Tr n = x ^ (n * (n + 1) / 2) * ρ ^ n * Polynomial.aeval x (G n n) := by
    simp only [hTr]; rw [show 2 * n - n = n by omega]; ring
  set Q := x ^ (n * (n + 1) / 2) * ρ ^ n with hQ
  have Q0 : 0 < Q := by positivity
  set g0 := Polynomial.aeval x (G n n) with hg0
  have g00 : 0 ≤ g0 := aeval_G_nonneg x0.le _ _
  have b1 : ‖Polynomial.aeval z (G n n)‖ ≤ (2 * n + 1) * g0 * Real.exp (-E) := by
    refine le_of_mul_le_mul_left ?_ Q0
    rw [hM, Tn] at c1
    calc _ = x ^ (n * (n + 1) / 2) * ‖Polynomial.aeval z (G n n)‖ * ρ ^ n := by rw [hQ]; ring
      _ ≤ _ := c1
      _ = _ := by ring
  have b2 : x * ‖Polynomial.aeval z (G m (m + 2))‖ ≤ (2 * n + 1) * g0 * Real.exp (-E) := by
    have ht : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring]
      exact Nat.add_mul_div_right _ _ (by norm_num)
    rw [hM, Tn, ht] at c2
    have h1 : 1 ≤ ρ * x ^ n := by
      rw [hx, xpow_eq, hρ, ← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    refine le_of_mul_le_mul_left ?_ Q0
    calc Q * (x * ‖Polynomial.aeval z (G m (m + 2))‖) ≤ Q * (x * ‖Polynomial.aeval z (G m (m + 2))‖) * (ρ * x ^ n) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = x ^ (n * (n + 1) / 2 + (n + 1)) * ‖Polynomial.aeval z (G m (n + 1))‖ * ρ ^ (n + 1) := by
          rw [hQ, show m + 2 = n + 1 by omega]; ring
      _ ≤ _ := c2
      _ = _ := by ring
  have b3 : ‖Polynomial.aeval z (P m)‖ ≤ 2 * ((2 * n + 1) * g0 * Real.exp (-E)) := by
    rw [P, map_sub, map_mul, Polynomial.aeval_X]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, nz]; linarith
  -- compare with `P(x)`
  have hPx : Polynomial.aeval x (P m) * (1 - x ^ (n + 1)) = g0 * (1 - x) := by
    have hg := congrArg (Polynomial.aeval x) (G_shift m (m + 1))
    simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X] at hg
    rw [P, map_sub, map_mul, Polynomial.aeval_X]
    rw [show m + 1 + 1 = m + 2 by omega] at hg
    rw [show n + 1 = m + 2 by omega, hg0, hn, sub_mul, mul_assoc, hg]; ring
  have hgeo : 1 - x ^ (n + 1) ≤ (n + 1) * (1 - x) := by
    have := one_add_mul_le_pow (a := x - 1) (by linarith) (n + 1)
    rw [show 1 + (x - 1) = x by ring] at this
    push_cast at this; linarith
  have hP0 := P_exp_pos m hs
  rw [← hx] at hP0
  have hg1 : g0 ≤ (n + 1) * Polynomial.aeval x (P m) := by
    have h1x : 0 < 1 - x := by linarith
    refine le_of_mul_le_mul_right ?_ h1x
    rw [← hPx]; nlinarith
  rw [norm_gf' m hs, div_le_iff₀ hP0]
  refine b3.trans ?_
  have : 0 ≤ (2 * (n:ℝ) + 1) * Real.exp (-E) := by positivity
  nlinarith

end QCat
