import Mathlib

/-!
# F3: the cyclotomic lemma

For `c ≥ 1` and natural numbers `l i`, the polynomial `P(z) = ∏_{i=1}^c (1 - z^i)^{l i}`
satisfies `‖P ζ‖ ≥ 2 ^ (l c)` for some primitive `2c`-th root of unity `ζ ∈ ℂ`.

Proof: integrality of `∏_{μ primitive N-th root} g(μ)` for `g ∈ ℤ[X]` comes from
`Polynomial.resultant_eq_prod_eval` (it is the resultant of `Φ_N` and `g`).
-/

open Polynomial Finset

namespace TRC

/-- The product of `g(μ)` over the primitive `N`-th roots of unity `μ ∈ ℂ` is the integer
`Res(Φ_N, g)`. -/
theorem prod_primitiveRoots_eval_eq_resultant (N : ℕ) (hN : 0 < N) (g : ℤ[X]) :
    ∏ μ ∈ primitiveRoots N ℂ, (g.map (Int.castRingHom ℂ)).eval μ =
      ((resultant (cyclotomic N ℤ) g (cyclotomic N ℤ).natDegree g.natDegree : ℤ) : ℂ) := by
  have : NeZero (N : ℂ) := ⟨by exact_mod_cast hN.ne'⟩
  have h1 := resultant_eq_prod_eval (cyclotomic N ℂ) (g.map (Int.castRingHom ℂ)) g.natDegree
    natDegree_map_le (IsAlgClosed.splits _)
  rw [(cyclotomic.monic N ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val] at h1
  rw [Finset.prod_eq_multiset_prod, ← h1, natDegree_cyclotomic, natDegree_cyclotomic,
    ← map_cyclotomic N (Int.castRingHom ℂ), resultant_map_map]
  simp

/-- If `μ` is a primitive `N`-th root of unity and `N ∤ i`, the integer
`∏_μ (1 - μ^i)` is nonzero, hence `∏_μ ‖1 - μ^i‖ ≥ 1`. -/
theorem one_le_prod_norm_one_sub_pow (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : ¬ N ∣ i) :
    1 ≤ ∏ μ ∈ primitiveRoots N ℂ, ‖1 - μ ^ i‖ := by
  have h := prod_primitiveRoots_eval_eq_resultant N hN (1 - X ^ i)
  simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, map_X, eval_sub,
    eval_one, eval_pow, eval_X] at h
  set R : ℤ := resultant (cyclotomic N ℤ) (1 - X ^ i) (cyclotomic N ℤ).natDegree
    (1 - X ^ i : ℤ[X]).natDegree
  have hne : (∏ μ ∈ primitiveRoots N ℂ, (1 - μ ^ i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro μ hμ
    have hp : IsPrimitiveRoot μ N := (mem_primitiveRoots hN).1 hμ
    intro h0
    apply hi
    rw [← hp.pow_eq_one_iff_dvd]
    linear_combination -h0
  have hR : R ≠ 0 := by
    intro h0
    apply hne
    rw [h, h0, Int.cast_zero]
  rw [← norm_prod, h, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hR

/-- For a primitive `2c`-th root of unity, `μ ^ c = -1`. -/
theorem pow_half_eq_neg_one {μ : ℂ} {c : ℕ} (hc : 0 < c) (hμ : IsPrimitiveRoot μ (2 * c)) :
    μ ^ c = -1 := by
  have h2 : IsPrimitiveRoot (μ ^ c) (2 * c / c) :=
    hμ.pow_of_dvd hc.ne' (Dvd.intro_left 2 rfl)
  rw [Nat.mul_div_cancel _ hc] at h2
  exact h2.eq_neg_one_of_two_right

/-- **F3.** For `c ≥ 1` and any exponents `l`, there is a primitive `2c`-th root of unity `ζ`
with `‖∏_{i=1}^c (1 - ζ^i)^{l i}‖ ≥ 2 ^ (l c)`. -/
theorem exists_primitiveRoot_two_pow_le_norm (c : ℕ) (hc : 1 ≤ c) (l : ℕ → ℕ) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 * c) ∧
      (2 : ℝ) ^ l c ≤ ‖∏ i ∈ Icc 1 c, (1 - ζ ^ i) ^ l i‖ := by
  have hN : 0 < 2 * c := by omega
  set S := primitiveRoots (2 * c) ℂ with hSdef
  have hS : S.Nonempty :=
    ⟨_, (mem_primitiveRoots hN).2 (Complex.isPrimitiveRoot_exp (2 * c) hN.ne')⟩
  set F : ℂ → ℝ := fun ζ => ‖∏ i ∈ Icc 1 c, (1 - ζ ^ i) ^ l i‖ with hF
  obtain ⟨ζ₀, hζ₀S, hmax⟩ := S.exists_max_image F hS
  refine ⟨ζ₀, (mem_primitiveRoots hN).1 hζ₀S, ?_⟩
  -- lower bound for the product over all primitive roots
  have hlow : ((2 : ℝ) ^ l c) ^ S.card ≤ ∏ ζ ∈ S, F ζ := by
    have e1 : ∏ ζ ∈ S, F ζ = ∏ i ∈ Icc 1 c, (∏ ζ ∈ S, ‖1 - ζ ^ i‖) ^ l i := by
      simp only [hF, norm_prod, norm_pow]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_pow]
    rw [e1, ← Finset.insert_right_Ico hc, Finset.prod_insert (by simp)]
    have hcterm : ∏ ζ ∈ S, ‖1 - ζ ^ c‖ = 2 ^ S.card := by
      rw [Finset.prod_congr rfl (g := fun _ => (2 : ℝ)), Finset.prod_const]
      intro ζ hζ
      rw [pow_half_eq_neg_one (by omega) ((mem_primitiveRoots hN).1 hζ)]
      norm_num
    rw [hcterm, ← pow_mul, ← pow_mul, mul_comm (l c)]
    have hrest : 1 ≤ ∏ i ∈ Ico 1 c, (∏ ζ ∈ S, ‖1 - ζ ^ i‖) ^ l i := by
      have := Finset.prod_le_prod₀ (s := Ico 1 c) (f := fun _ => (1 : ℝ))
        (g := fun i => (∏ ζ ∈ S, ‖1 - ζ ^ i‖) ^ l i) (fun _ _ => zero_le_one) (fun i hi => by
          have hi' := Finset.mem_Ico.1 hi
          have hnd : ¬ 2 * c ∣ i := fun hd => by
            have := Nat.le_of_dvd (by omega) hd
            omega
          exact one_le_pow₀ (one_le_prod_norm_one_sub_pow (2 * c) hN i hnd))
      simpa using this
    have h2pos : (0 : ℝ) ≤ 2 ^ (S.card * l c) := by positivity
    nlinarith
  have hup : ∏ ζ ∈ S, F ζ ≤ F ζ₀ ^ S.card := by
    have := Finset.prod_le_prod₀ (s := S) (f := F) (g := fun _ => F ζ₀)
      (fun _ _ => norm_nonneg _) hmax
    simpa using this
  have hcard : S.card ≠ 0 := (Finset.card_pos.2 hS).ne'
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hcard).1 (hlow.trans hup)

end TRC
