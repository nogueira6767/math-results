import Trc.Cyclotomic
import Trc.Euler

/-!
# Combining F1 and F3

* `signed_subset_sum`: the combinatorial core of `Σ_w χ(C_w) t^w = ∏ (1 - t^i)^{l_i}`
  for an exterior algebra on a graded basis (basis of `Λ` = subsets of the basis `B`,
  cohomological degree = size, weight = sum of degrees).
* `graded_bound`: if a finite family of bounded complexes `C_w` has weighted Euler
  characteristic polynomial `∏_{i=1}^c (1 - X^i)^{l_i}`, then
  `dim H(⊕ C_w) ≥ 2^{l_c}`.
-/

open Polynomial Finset Module

universe u v

namespace TRC

/-- `Σ_{S ⊆ B} (-1)^{|S|} X^{deg S} = ∏_{b ∈ B} (1 - X^{deg b})`. -/
theorem signed_subset_sum {B : Type*} [Fintype B] [DecidableEq B] (deg : B → ℕ) :
    ∑ S : Finset B, (-1 : ℤ[X]) ^ S.card * X ^ (∑ b ∈ S, deg b) =
      ∏ b, (1 - X ^ deg b) := by
  have h := Finset.prod_add (fun b => -(X : ℤ[X]) ^ deg b) (fun _ => (1 : ℤ[X])) Finset.univ
  simp only [prod_const_one, mul_one] at h
  rw [show (∏ b, (1 - (X : ℤ[X]) ^ deg b)) = ∏ b, (-(X : ℤ[X]) ^ deg b + 1) from
    Finset.prod_congr rfl fun b _ => by ring, h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg, Finset.prod_pow_eq_pow_sum]

/-- Grouping the factors by degree: `∏_b (1 - X^{deg b}) = ∏_{j=1}^c (1 - X^j)^{#{b : deg b = j}}`. -/
theorem prod_group_by_degree {B : Type*} [Fintype B] [DecidableEq B] (deg : B → ℕ) (c : ℕ)
    (hdeg : ∀ b, deg b ∈ Icc 1 c) :
    ∏ b, (1 - (X : ℤ[X]) ^ deg b) =
      ∏ j ∈ Icc 1 c, (1 - X ^ j) ^ (Finset.univ.filter fun b => deg b = j).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := deg) (t := Icc 1 c) (fun b _ => hdeg b)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => (1 - (X : ℤ[X]) ^ j)), Finset.prod_const]
  intro b hb
  rw [(Finset.mem_filter.1 hb).2]

/-- **F1 + F3.** Let `C = ⊕_i C_i` be a finite direct sum of bounded complexes of
finite-dimensional spaces, `C_i` of weight `w i`, such that
`Σ_i χ(C_i) X^{w i} = ∏_{j=1}^c (1 - X^j)^{l j}` in `ℤ[X]`. Then `dim H(C) ≥ 2^{l c}`. -/
theorem graded_bound {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (C : ι → BCC.{u, v} K) (w : ι → ℕ) (c : ℕ) (hc : 1 ≤ c) (l : ℕ → ℕ)
    (hP : ∑ i, Polynomial.C ((C i).euler) * X ^ (w i) = ∏ j ∈ Icc 1 c, (1 - X ^ j) ^ (l j)) :
    2 ^ (l c) ≤ (BCC.pi C).totalH := by
  obtain ⟨ζ, hprim, hζ⟩ := exists_primitiveRoot_two_pow_le_norm c hc l
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by omega)
  have hev := congrArg (Polynomial.aeval ζ) hP
  simp only [map_sum, map_mul, map_pow, aeval_X, map_prod, map_sub, map_one, eq_intCast,
    map_intCast] at hev
  obtain ⟨h1, h2, h3⟩ := F1_full C w ζ hnorm
  have key : (2 : ℝ) ^ l c ≤ ((BCC.pi C).totalH : ℝ) := by
    calc (2 : ℝ) ^ l c ≤ ‖∏ j ∈ Icc 1 c, (1 - ζ ^ j) ^ l j‖ := hζ
      _ = ‖∑ i, ζ ^ (w i) * ((C i).euler : ℂ)‖ := by
          rw [← hev]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ _ := h1.trans (h2.trans h3.le)
  exact_mod_cast key

/-- Signed count of subsets by size. -/
theorem sum_range_signed_card {B : Type*} [Fintype B] [DecidableEq B]
    (P : Finset B → Prop) [DecidablePred P] (R : ℕ) (hR : Fintype.card B < R) :
    ∑ k ∈ range R, (-1 : ℤ) ^ k *
        ((univ.filter fun S : Finset B => S.card = k ∧ P S).card : ℤ) =
      ∑ S ∈ univ.filter P, (-1 : ℤ) ^ S.card := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hS : S.card < R := lt_of_le_of_lt (Finset.card_le_univ S) hR
  by_cases hP : P S
  · rw [ite_eq_left hP, Finset.sum_eq_single S.card]
    · simp [hP]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact absurd (Finset.mem_range.2 hS) h
  · rw [ite_eq_right hP]
    exact Finset.sum_eq_zero fun k _ => by simp [hP]

/-- **Abstract graded TRC bound for exterior algebras (F1 + F3).** Let `B` be a finite set
(a homogeneous basis of `V = ⊕_{j=1}^c V_j`) with degrees `deg b ∈ [1, c]`. Suppose that for each
weight `i < M` we are given a bounded complex `C i` of finite-dimensional spaces whose degree-`k`
term has dimension `#{S ⊆ B : |S| = k, deg S = i}` (as for the weight-`i` part of the exterior
algebra `Λ V` with any weight-preserving differential, e.g. the Chevalley-Eilenberg complex of a
graded Lie algebra). Then `dim H(⊕_i C i) ≥ 2^{dim V_c}`. -/
theorem exterior_bound {K : Type u} [Field K] {B : Type*} [Fintype B] [DecidableEq B]
    (deg : B → ℕ) (c : ℕ) (hc : 1 ≤ c) (hdeg : ∀ b, deg b ∈ Icc 1 c)
    (M : ℕ) (hM : ∀ S : Finset B, ∑ b ∈ S, deg b < M) (C : Fin M → BCC.{u, 0} K)
    (hdim : ∀ (i : Fin M) (k : ℕ), finrank K ((C i).X k) =
      (univ.filter fun S : Finset B => S.card = k ∧ ∑ b ∈ S, deg b = (i : ℕ)).card) :
    2 ^ (univ.filter fun b => deg b = c).card ≤ (BCC.pi C).totalH := by
  set l : ℕ → ℕ := fun j => (univ.filter fun b => deg b = j).card with hl
  -- Euler characteristic of each weight piece
  have hχ : ∀ i : Fin M, (C i).euler =
      ∑ S ∈ univ.filter (fun S : Finset B => ∑ b ∈ S, deg b = (i : ℕ)), (-1 : ℤ) ^ S.card := by
    intro i
    rw [← sum_range_signed_card _ ((C i).len + Fintype.card B + 1) (by omega)]
    unfold BCC.euler
    simp_rw [← hdim i]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    rw [(C i).vanish k (by simpa using hk), Nat.cast_zero, mul_zero]
  have hP : ∑ i : Fin M, Polynomial.C ((C i).euler) * X ^ (i : ℕ) =
      ∏ j ∈ Icc 1 c, (1 - X ^ j) ^ (l j) := by
    rw [← prod_group_by_degree deg c hdeg, ← signed_subset_sum deg]
    simp_rw [hχ, map_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset B)))
      (t := (univ : Finset (Fin M))) (g := fun S => (⟨∑ b ∈ S, deg b, hM S⟩ : Fin M))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfil : (univ.filter fun S : Finset B => ∑ b ∈ S, deg b = (i : ℕ)) =
        (univ.filter fun S : Finset B => (⟨∑ b ∈ S, deg b, hM S⟩ : Fin M) = i) := by
      ext S; simp [Fin.ext_iff]
    rw [hfil]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSi : ∑ b ∈ S, deg b = (i : ℕ) := by
      have := (Finset.mem_filter.1 hS).2
      rw [Fin.ext_iff] at this
      exact this
    rw [hSi]
    simp
  exact graded_bound C (fun i => (i : ℕ)) c hc l hP

end TRC
