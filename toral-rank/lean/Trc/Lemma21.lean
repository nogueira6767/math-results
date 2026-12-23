import Mathlib

/-!
# GRADING Lemma 2.1

Let `m ∣ N`, `m ≥ 2`, and `λ` a primitive `m`-th root of unity. Then
`∏_{a ∈ (ℤ/N)^×} (1 - λ^a) = Φ_m(1)^{φ(N)/φ(m)}`.
-/

open Polynomial Finset

namespace TRC

/-- `∏_{b ∈ (ℤ/m)^×} (1 - λ^b) = Φ_m(1)` for a primitive `m`-th root `λ`. -/
theorem prod_units_one_sub_pow_eq_cyclotomic (m : ℕ) [NeZero m] {l : ℂ}
    (hl : IsPrimitiveRoot l m) :
    ∏ b : (ZMod m)ˣ, (1 - l ^ (b : ZMod m).val) = eval 1 (cyclotomic m ℂ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hl, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  refine Finset.prod_bij (fun b _ => l ^ (b : ZMod m).val) ?_ ?_ ?_ ?_
  · intro b _
    rw [mem_primitiveRoots hm]
    exact hl.pow_of_coprime _ (ZMod.val_coe_unit_coprime b)
  · intro b₁ _ b₂ _ h
    have h' := hl.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h
    exact Units.ext (ZMod.val_injective m h')
  · intro μ hμ
    have hμ' := (mem_primitiveRoots hm).1 hμ
    obtain ⟨k, hk, rfl⟩ := hl.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    have hcop : k.Coprime m := (hl.pow_iff_coprime hm k).1 hμ'
    refine ⟨ZMod.unitOfCoprime k hcop, Finset.mem_univ _, ?_⟩
    simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  · intro b _
    rfl

/-- **GRADING Lemma 2.1.** -/
theorem grading_lemma_2_1 (N m : ℕ) [NeZero N] [NeZero m] (hmN : m ∣ N) {l : ℂ}
    (hl : IsPrimitiveRoot l m) :
    ∏ a : (ZMod N)ˣ, (1 - l ^ (a : ZMod N).val) =
      (eval 1 (cyclotomic m ℂ)) ^ (N.totient / m.totient) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  classical
  set π := ZMod.unitsMap hmN
  -- step a: the exponent only matters mod m
  have ha : ∀ a : (ZMod N)ˣ, l ^ (a : ZMod N).val = l ^ (π a : ZMod m).val := by
    intro a
    have hv : (π a : ZMod m).val = (a : ZMod N).val % m := by
      rw [ZMod.unitsMap_val]
      conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod N)]
      rw [ZMod.cast_natCast hmN, ZMod.val_natCast]
    rw [hv]
    conv_lhs => rw [← Nat.mod_add_div (a : ZMod N).val m]
    rw [pow_add, pow_mul, hl.pow_eq_one, one_pow, mul_one]
  simp_rw [ha]
  -- step b: group by fibers of `π`
  rw [Finset.prod_comp (fun b : (ZMod m)ˣ => 1 - l ^ (b : ZMod m).val) π]
  have himg : (Finset.univ : Finset (ZMod N)ˣ).image π = Finset.univ := by
    rw [Finset.image_univ_of_surjective (ZMod.unitsMap_surjective hmN)]
  rw [himg]
  -- step c: all fibers have size φ(N)/φ(m)
  set k := #{a : (ZMod N)ˣ | π a = 1} with hk
  have hfib : ∀ b : (ZMod m)ˣ, #{a : (ZMod N)ˣ | π a = b} = k := by
    intro b
    exact MonoidHom.card_fiber_eq_of_mem_range π (ZMod.unitsMap_surjective hmN b)
      (ZMod.unitsMap_surjective hmN 1)
  have hsum : Fintype.card (ZMod N)ˣ = ∑ b : (ZMod m)ˣ, #{a : (ZMod N)ˣ | π a = b} := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (π a))
  simp_rw [hfib] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    ZMod.card_units_eq_totient, smul_eq_mul] at hsum
  have hkval : k = N.totient / m.totient := by
    rw [hsum, Nat.mul_div_cancel_left _ (Nat.totient_pos.2 hm)]
  simp_rw [hfib]
  rw [Finset.prod_pow, prod_units_one_sub_pow_eq_cyclotomic m hl, hkval]

/-- Lemma 2.1 when `m = p^(k+1)` is a prime power: the product is `p^{φ(N)/φ(m)}`. -/
theorem grading_lemma_2_1_prime_pow (N p k : ℕ) [NeZero N] [hp : Fact p.Prime]
    (hmN : p ^ (k + 1) ∣ N) {l : ℂ} (hl : IsPrimitiveRoot l (p ^ (k + 1))) :
    ∏ a : (ZMod N)ˣ, (1 - l ^ (a : ZMod N).val) =
      (p : ℂ) ^ (N.totient / (p ^ (k + 1)).totient) := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [grading_lemma_2_1 N (p ^ (k + 1)) hmN hl, eval_one_cyclotomic_prime_pow]

/-- Lemma 2.1 when `m ≥ 2` is not a prime power: the product is `1`. -/
theorem grading_lemma_2_1_not_prime_pow (N m : ℕ) [NeZero N] [NeZero m] (hm1 : m ≠ 1)
    (hpp : ¬ IsPrimePow m) (hmN : m ∣ N) {l : ℂ} (hl : IsPrimitiveRoot l m) :
    ∏ a : (ZMod N)ˣ, (1 - l ^ (a : ZMod N).val) = 1 := by
  rw [grading_lemma_2_1 N m hmN hl, eval_one_cyclotomic_of_not_isPrimePow hm1 hpp, one_pow]

end TRC
