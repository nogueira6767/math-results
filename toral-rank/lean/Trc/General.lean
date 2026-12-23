import Trc.Graded

/-!
# General exponent version of F3 (arithmetic core of GRADING Cor. 2.5 / Thm 2.4)

For exponents `e j` (`j ∈ s`) none divisible by `2c`, some primitive `2c`-th root `ζ` satisfies
`∏_j ‖1 - ζ^{e j}‖ ≥ 2^{#{j : e j ≡ c mod 2c}}`. Combined with F1 this bounds the cohomology of
any complex whose weighted Euler characteristic polynomial is `∏_j (1 - X^{e j})`.

Also: the binomial tail used in SMALLCENTER Thm 2.
-/

open Polynomial Finset Module

universe u v

namespace TRC

theorem pow_eq_neg_one_of_mod {μ : ℂ} {c e : ℕ} (hc : 0 < c) (hμ : IsPrimitiveRoot μ (2 * c))
    (he : e % (2 * c) = c) : μ ^ e = -1 := by
  have h := Nat.div_add_mod e (2 * c)
  rw [he] at h
  rw [← h, pow_add, pow_mul, hμ.pow_eq_one, one_pow, one_mul, pow_half_eq_neg_one hc hμ]

/-- **F3, general exponents.** -/
theorem exists_primitiveRoot_prod_ge {ι : Type*} (c : ℕ) (hc : 1 ≤ c) (s : Finset ι)
    (e : ι → ℕ) (he : ∀ j ∈ s, ¬ 2 * c ∣ e j) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 * c) ∧
      (2 : ℝ) ^ (s.filter fun j => e j % (2 * c) = c).card ≤ ‖∏ j ∈ s, (1 - ζ ^ e j)‖ := by
  classical
  have hN : 0 < 2 * c := by omega
  set S := primitiveRoots (2 * c) ℂ
  have hS : S.Nonempty :=
    ⟨_, (mem_primitiveRoots hN).2 (Complex.isPrimitiveRoot_exp (2 * c) hN.ne')⟩
  set T := s.filter fun j => e j % (2 * c) = c
  set F : ℂ → ℝ := fun ζ => ‖∏ j ∈ s, (1 - ζ ^ e j)‖ with hF
  obtain ⟨ζ₀, hζ₀S, hmax⟩ := S.exists_max_image F hS
  refine ⟨ζ₀, (mem_primitiveRoots hN).1 hζ₀S, ?_⟩
  have hlow : ((2 : ℝ) ^ T.card) ^ S.card ≤ ∏ ζ ∈ S, F ζ := by
    have e1 : ∏ ζ ∈ S, F ζ = ∏ j ∈ s, ∏ ζ ∈ S, ‖1 - ζ ^ e j‖ := by
      simp only [hF, norm_prod]
      exact Finset.prod_comm
    rw [e1, ← Finset.prod_filter_mul_prod_filter_not s (fun j => e j % (2 * c) = c)]
    have hT : ∏ j ∈ T, ∏ ζ ∈ S, ‖1 - ζ ^ e j‖ = ((2 : ℝ) ^ T.card) ^ S.card := by
      rw [← pow_mul, mul_comm, pow_mul, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)), Finset.prod_const]
      intro ζ hζ
      rw [pow_eq_neg_one_of_mod (by omega) ((mem_primitiveRoots hN).1 hζ)
        (Finset.mem_filter.1 hj).2]
      norm_num
    rw [hT]
    have hrest : 1 ≤ ∏ j ∈ s.filter (fun j => ¬ e j % (2 * c) = c), ∏ ζ ∈ S, ‖1 - ζ ^ e j‖ := by
      have := Finset.prod_le_prod₀ (s := s.filter (fun j => ¬ e j % (2 * c) = c))
        (f := fun _ => (1 : ℝ)) (g := fun j => ∏ ζ ∈ S, ‖1 - ζ ^ e j‖)
        (fun _ _ => zero_le_one) (fun j hj =>
          one_le_prod_norm_one_sub_pow (2 * c) hN (e j) (he j (Finset.mem_filter.1 hj).1))
      simpa using this
    have h2pos : (0 : ℝ) ≤ ((2 : ℝ) ^ T.card) ^ S.card := by positivity
    nlinarith
  have hup : ∏ ζ ∈ S, F ζ ≤ F ζ₀ ^ S.card := by
    have := Finset.prod_le_prod₀ (s := S) (f := F) (g := fun _ => F ζ₀)
      (fun _ _ => norm_nonneg _) hmax
    simpa using this
  have hcard : S.card ≠ 0 := (Finset.card_pos.2 hS).ne'
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hcard).1 (hlow.trans hup)

/-- **F1 + general F3.** If a finite direct sum of bounded complexes `C_i` (weights `w i`) has
weighted Euler characteristic `Σ_i χ(C_i) X^{w i} = ∏_{j ∈ s} (1 - X^{e j})` with no `e j`
divisible by `2c`, then `dim H(⊕ C_i) ≥ 2^{#{j : e j ≡ c mod 2c}}`. -/
theorem graded_bound_general {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
    {κ : Type*} (C : ι → BCC.{u, v} K) (w : ι → ℕ) (c : ℕ) (hc : 1 ≤ c) (s : Finset κ)
    (e : κ → ℕ) (he : ∀ j ∈ s, ¬ 2 * c ∣ e j)
    (hP : ∑ i, Polynomial.C ((C i).euler) * X ^ (w i) = ∏ j ∈ s, (1 - X ^ e j)) :
    2 ^ (s.filter fun j => e j % (2 * c) = c).card ≤ (BCC.pi C).totalH := by
  obtain ⟨ζ, hprim, hζ⟩ := exists_primitiveRoot_prod_ge c hc s e he
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by omega)
  have hev := congrArg (Polynomial.aeval ζ) hP
  simp only [map_sum, map_mul, map_pow, aeval_X, map_prod, map_sub, map_one, eq_intCast,
    map_intCast] at hev
  obtain ⟨h1, h2, h3⟩ := F1_full C w ζ hnorm
  have key : (2 : ℝ) ^ (s.filter fun j => e j % (2 * c) = c).card ≤
      ((BCC.pi C).totalH : ℝ) := by
    calc _ ≤ ‖∏ j ∈ s, (1 - ζ ^ e j)‖ := hζ
      _ = ‖∑ i, ζ ^ (w i) * ((C i).euler : ℂ)‖ := by
          rw [← hev]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ _ := h1.trans (h2.trans h3.le)
  exact_mod_cast key

/-- Binomial tail from SMALLCENTER Thm 2: if `s + 1 ≤ n` then
`2^{s+1} ≤ 2 Σ_{j<n} max(1, C(s,j), C(s,n-1-j))`. -/
theorem smallcenter_binomial_tail (s n : ℕ) (h : s + 1 ≤ n) :
    2 ^ (s + 1) ≤ 2 * ∑ j ∈ range n, max 1 (max (s.choose j) (s.choose (n - 1 - j))) := by
  have h1 : ∑ j ∈ range (s + 1), s.choose j ≤
      ∑ j ∈ range n, max 1 (max (s.choose j) (s.choose (n - 1 - j))) := by
    calc ∑ j ∈ range (s + 1), s.choose j ≤ ∑ j ∈ range n, s.choose j :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)
      _ ≤ _ := Finset.sum_le_sum fun j _ => le_max_of_le_right (le_max_left _ _)
  rw [Nat.sum_range_choose] at h1
  rw [pow_succ]
  omega

/-- Second binomial bound from SMALLCENTER Thm 2: if `n ≥ 2s + 2` then
`2 Σ_{j<n} max(1, C(s,j), C(s,n-1-j)) ≥ 2^{s+2} + 2(n - 2 - 2s)`. -/
theorem smallcenter_binomial_tail' (s n : ℕ) (h : 2 * s + 2 ≤ n) :
    2 ^ (s + 2) + 2 * (n - 2 - 2 * s) ≤
      2 * ∑ j ∈ range n, max 1 (max (s.choose j) (s.choose (n - 1 - j))) := by
  set f : ℕ → ℕ := fun j => max 1 (max (s.choose j) (s.choose (n - 1 - j))) with hf
  have hsplit1 := Finset.sum_range_add_sum_Ico f (show s + 1 ≤ n - 1 - s by omega)
  have hsplit2 := Finset.sum_range_add_sum_Ico f (show n - 1 - s ≤ n by omega)
  -- first block: j ≤ s
  have hA : 2 ^ s ≤ ∑ j ∈ range (s + 1), f j := by
    rw [← Nat.sum_range_choose]
    exact Finset.sum_le_sum fun j _ => le_max_of_le_right (le_max_left _ _)
  -- middle block: each term ≥ 1
  have hB : n - 1 - s - (s + 1) ≤ ∑ j ∈ Ico (s + 1) (n - 1 - s), f j := by
    have := Finset.card_nsmul_le_sum (Ico (s + 1) (n - 1 - s)) f 1
      (fun j _ => le_max_left _ _)
    simpa using this
  -- last block: j ≥ n - 1 - s, reflect
  have hC : 2 ^ s ≤ ∑ j ∈ Ico (n - 1 - s) n, f j := by
    rw [Finset.sum_Ico_eq_sum_range, show n - (n - 1 - s) = s + 1 by omega,
      ← Nat.sum_range_choose, ← Finset.sum_range_reflect]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    refine le_max_of_le_right (le_max_of_le_right (le_of_eq ?_))
    congr 1
    omega
  rw [pow_succ, pow_succ]
  have : ∑ j ∈ range n, f j = ∑ j ∈ range (s + 1), f j + ∑ j ∈ Ico (s + 1) (n - 1 - s), f j +
      ∑ j ∈ Ico (n - 1 - s) n, f j := by omega
  rw [this]
  omega

end TRC
