import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Two questions on averaged matching polynomials

From J. J. Mira-Albanés, *On matching polynomials and matching matrices of graphs*,
arXiv:2612.29742v1 (December 17, 2026).

For a graph `G` on `n` vertices and a labelling `σ`, let `B` be the skew-adjacency matrix of the
orientation of `G` from smaller to larger labels. The paper studies the average `Ā(G; w₁, w₂)` of
`det (w₁ I + s B)`, `s² = w₂`, over all `n!` labellings. Here `avg G` is this average at `w₂ = 1`,
as a polynomial in `x = w₁`. Nothing is lost: `Ā` is homogeneous of degree `n` when `w₂` is given
degree 2, so `avg G` and `n` determine it.

* `deck_determines_avg` (Remark 6.10): if two unicyclic graphs have the same vertex deck, the
  multiset of the `avg (G - v)`, then they have the same `avg`.
* `no_canonical_matrix` (Remark 6.7): for the 4-cycle, no real skew-symmetric matrix `M` that is
  supported on the edges and is preserved by all automorphisms, up to the signs of its entries,
  satisfies `det (x I + M) = avg`.
* `no_canonical_matrix_even`: the same for every cycle of even length `n ≥ 4`.
* `realRooted_iff`: a real skew-symmetric matrix `M` supported on the edges of `G` with
  `det (x I + M) = avg` exists if and only if `Ā(G; x, -1)` has only real roots.

Everything is derived from the definition of the average. No theorem of the paper is assumed. In
particular the derivative formula of its Remark 6.10 is proved here (`derivative_avg`), and its
Theorem 6.3 is not used.

Proofs and code by Claude (Anthropic).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Polynomial Finset Equiv SimpleGraph

namespace AvgMatching

noncomputable section
open scoped Classical


/-- The skew-adjacency matrix of the orientation of `G` induced by the labelling `σ`. -/
def B {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then (if σ i < σ j then 1 else -1) else 0

/-- `x I + M` as a matrix of polynomials in `x`. -/
def pencil {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ[X] :=
  (X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) + M.map C

/-- The average of `det (x I + B)` over all labellings of `G`. -/
def avg {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ[X] :=
  C ((n.factorial : ℝ)⁻¹) * ∑ σ : Perm (Fin n), (pencil (B G σ)).det

/-! ### Relabelling and deleting a vertex -/

lemma pencil_submatrix {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (f : Fin m → Fin n)
    (hf : Function.Injective f) : (pencil M).submatrix f f = pencil (M.submatrix f f) := by
  ext1 i j
  simp [pencil, Matrix.one_apply, hf.eq_iff]

lemma avg_comap_perm {n : ℕ} (G : SimpleGraph (Fin n)) (e : Perm (Fin n)) :
    avg (G.comap e) = avg G := by
  unfold avg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight e⁻¹) _ _ fun σ => ?_
  have : B (G.comap e) σ = (B G (σ * e⁻¹)).submatrix e e := by
    ext i j; simp [B]
  simp only [Equiv.coe_mulRight]
  rw [this, ← pencil_submatrix _ _ e.injective, Matrix.det_submatrix_equiv_self]

/-- Glue a value at `v` and a labelling of the rest. -/
def glue {n : ℕ} (v : Fin (n + 1)) (p : Fin (n + 1) × Perm (Fin n)) : Perm (Fin (n + 1)) :=
  (finSuccEquiv' v).trans ((Equiv.optionCongr p.2).trans (finSuccEquiv' p.1).symm)

lemma glue_at {n : ℕ} (v : Fin (n + 1)) (p) : glue v p v = p.1 := by simp [glue]

lemma glue_succAbove {n : ℕ} (v : Fin (n + 1)) (p) (i : Fin n) :
    glue v p (v.succAbove i) = p.1.succAbove (p.2 i) := by simp [glue]

lemma glue_bijective {n : ℕ} (v : Fin (n + 1)) : Function.Bijective (glue v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨a, s⟩ ⟨b, t⟩ h
    have h1 : a = b := by have := congrArg (· v) h; simpa [glue_at] using this
    subst h1
    have h2 : s = t := by
      ext1 i
      have := congrArg (· (v.succAbove i)) h
      simpa [glue_succAbove] using this
    rw [h2]
  · simp [Fintype.card_perm, Nat.factorial_succ]

lemma B_glue {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) (p) :
    (B G (glue v p)).submatrix v.succAbove v.succAbove = B (G.comap v.succAbove) p.2 := by
  ext i j
  simp [B, glue_succAbove]

lemma sum_minor {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    ∑ σ : Perm (Fin (n + 1)), (pencil ((B G σ).submatrix v.succAbove v.succAbove)).det =
      ((n : ℝ[X]) + 1) * ∑ τ : Perm (Fin n), (pencil (B (G.comap v.succAbove) τ)).det := by
  rw [← (Equiv.ofBijective _ (glue_bijective v)).sum_comp]
  simp only [Equiv.ofBijective_apply, B_glue]
  rw [Fintype.sum_prod_type]
  simp

lemma avg_minor {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    C (((n + 1).factorial : ℝ)⁻¹) *
      ∑ σ : Perm (Fin (n + 1)), (pencil ((B G σ).submatrix v.succAbove v.succAbove)).det =
      avg (G.comap v.succAbove) := by
  rw [sum_minor, avg, ← mul_assoc]
  congr 1
  have h : ((n : ℝ[X]) + 1) = C ((n : ℝ) + 1) := by simp
  rw [h, ← C_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma avg_minor_two {n : ℕ} (G : SimpleGraph (Fin (n + 2))) :
    C (((n + 2).factorial : ℝ)⁻¹) * ∑ σ : Perm (Fin (n + 2)),
      (pencil (((B G σ).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).submatrix
        (Fin.succAbove 0) (Fin.succAbove 0))).det = avg ((G.comap Fin.succ).comap Fin.succ) := by
  have e : ∑ σ : Perm (Fin (n + 2)),
      (pencil (((B G σ).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).submatrix
        (Fin.succAbove 0) (Fin.succAbove 0))).det =
      ((n + 2 : ℕ) : ℝ[X]) * ∑ τ : Perm (Fin (n + 1)), (pencil ((B (G.comap (Fin.succAbove 0))
        τ).submatrix (Fin.succAbove 0) (Fin.succAbove 0))).det := by
    rw [← (Equiv.ofBijective _ (glue_bijective (0 : Fin (n + 2)))).sum_comp]
    simp only [Equiv.ofBijective_apply, B_glue]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := avg_minor (G.comap (Fin.succAbove 0)) 0
  rw [e, ← mul_assoc]
  rw [show avg ((G.comap Fin.succ).comap Fin.succ) =
    avg ((G.comap (Fin.succAbove 0)).comap (Fin.succAbove 0)) by simp only [Fin.succAbove_zero],
    ← h2]
  congr 1
  rw [show ((n + 2 : ℕ) : ℝ[X]) = C ((n + 2 : ℕ) : ℝ) from
    (map_natCast C _).symm, ← C_mul]
  congr 1
  rw [Nat.factorial_succ (n + 1)]
  push_cast
  have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### The derivative -/

lemma derivative_det {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    derivative (pencil M).det =
      ∑ v : Fin (n + 1), (pencil (M.submatrix v.succAbove v.succAbove)).det := by
  have h1 : ∀ v : Fin (n + 1), (pencil (M.submatrix v.succAbove v.succAbove)).det =
      ((pencil M).updateCol v (Pi.single v 1)).det := by
    intro v
    rw [← pencil_submatrix _ _ Fin.succAbove_right_injective, Matrix.det_succ_column _ v]
    rw [Finset.sum_eq_single v]
    · simp only [Matrix.updateCol_self, Pi.single_eq_same, mul_one]
      rw [Even.neg_one_pow (by simp), one_mul]
      congr 1
      ext1 i j
      simp [Matrix.updateCol_apply]
    · intro b _ hb
      simp [Matrix.updateCol_self, hb]
    · simp
  simp_rw [h1, Matrix.det_apply', derivative_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, show ((Perm.sign σ : ℤ) : ℝ[X]) = C ((Perm.sign σ : ℤ) : ℝ) by simp,
    derivative_C_mul, derivative_prod_finset]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_prod_erase univ _ (mem_univ v), Matrix.updateCol_self, mul_comm]
  congr 1
  · simp only [pencil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      derivative_add, derivative_C, add_zero, Matrix.one_apply, Pi.single_apply]
    split <;> simp
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

lemma derivative_avg {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    derivative (avg G) = ∑ v, avg (G.comap (Fin.succAbove v)) := by
  simp_rw [← avg_minor]
  rw [avg, derivative_C_mul, derivative_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [derivative_det]

/-! ### Leaves and isolated vertices -/

lemma avg_isolated {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (h : ∀ j, ¬ G.Adj 0 j) :
    avg G = X * avg (G.comap Fin.succ) := by
  have key : ∀ σ, (pencil (B G σ)).det =
      X * (pencil ((B G σ).submatrix (Fin.succAbove 0) (Fin.succAbove 0))).det := by
    intro σ
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [← pencil_submatrix _ _ Fin.succAbove_right_injective]
      simp [pencil, B, h]
    · intro b _ hb
      have : pencil (B G σ) 0 b = 0 := by
        simp [pencil, B, h, Matrix.one_apply, hb.symm]
      rw [this]; ring
    · simp
  have := avg_minor G 0
  rw [Fin.succAbove_zero] at this
  rw [← this, avg]
  simp_rw [key, Fin.succAbove_zero, ← Finset.mul_sum]
  ring

lemma avg_leaf {n : ℕ} (G : SimpleGraph (Fin (n + 2))) (h : ∀ j, G.Adj 0 j ↔ j = 1) :
    avg G = X * avg (G.comap Fin.succ) + avg ((G.comap Fin.succ).comap Fin.succ) := by
  have key : ∀ σ, (pencil (B G σ)).det =
      X * (pencil ((B G σ).submatrix (Fin.succAbove 0) (Fin.succAbove 0))).det +
      (pencil (((B G σ).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).submatrix
        (Fin.succAbove 0) (Fin.succAbove 0))).det := by
    intro σ
    have e0 : ∀ j, pencil (B G σ) 0 (Fin.succ j) = if j = 0 then C (B G σ 0 1) else 0 := by
      intro j
      have : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      by_cases hj : j = 0
      · subst hj; simp [pencil, Matrix.one_apply, this]
      · have h2 : ¬ G.Adj 0 j.succ := by
          rw [h]; intro h3; exact hj (Fin.succ_injective _ (by simpa using h3))
        simp [pencil, Matrix.one_apply, this, B, h2, hj]
    have e1 : ∀ i : Fin (n + 1), pencil (B G σ) (Fin.succ i) 0 =
        if i = 0 then C (B G σ 1 0) else 0 := by
      intro i
      by_cases hj : i = 0
      · subst hj; simp [pencil, Matrix.one_apply]
      · have h2 : ¬ G.Adj i.succ 0 := by
          rw [G.adj_comm, h]; intro h3; exact hj (Fin.succ_injective _ (by simpa using h3))
        simp [pencil, Matrix.one_apply, B, h2, hj]
    have hb : B G σ 0 1 * B G σ 1 0 = -1 := by
      have h1 : G.Adj 0 1 := (h 1).2 rfl
      have hne : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
      simp only [B, h1, h1.symm, if_true]
      rcases lt_or_gt_of_ne hne with h2 | h2
      · simp [h2, h2.le]
      · simp [h2, h2.le]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp_rw [e0]
    rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · have hs : ((pencil (B G σ)).submatrix Fin.succ (Fin.succAbove (Fin.succ 0))).det =
          C (B G σ 1 0) * (pencil (((B G σ).submatrix (Fin.succAbove 0)
            (Fin.succAbove 0)).submatrix (Fin.succAbove 0) (Fin.succAbove 0))).det := by
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
        · rw [← pencil_submatrix _ _ Fin.succAbove_right_injective,
            ← pencil_submatrix _ _ Fin.succAbove_right_injective]
          have := e1 0
          simp only [if_true] at this
          simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix]
          rw [show (Fin.succ (0 : Fin (n+1))).succAbove 0 = 0 by simp, this]
          simp only [Fin.val_zero, pow_zero, one_mul]
          congr 2
        · intro i _ hi
          have := e1 i
          simp only [hi, if_false] at this
          simp only [Matrix.submatrix_apply]
          rw [show (Fin.succ (0 : Fin (n+1))).succAbove 0 = 0 by simp, this]; ring
        · simp
      rw [hs, ← pencil_submatrix (B G σ) _ Fin.succAbove_right_injective]
      have h00 : pencil (B G σ) 0 0 = X := by simp [pencil, B]
      rw [h00]
      have hC : C (B G σ 0 1) * C (B G σ 1 0) = (-1 : ℝ[X]) := by rw [← C_mul, hb]; simp
      simp only [Fin.val_zero, pow_zero, one_mul, if_true, Fin.val_succ, zero_add, pow_one]
      rw [show (Fin.succAbove (0 : Fin (n + 2))) = Fin.succ from Fin.succAbove_zero]
      linear_combination (-(pencil (((B G σ).submatrix Fin.succ Fin.succ).submatrix
        (Fin.succAbove 0) (Fin.succAbove 0))).det) * hC
    · intro i _ hi
      simp [hi]
    · simp
  have a1 := avg_minor G 0
  have a2 := avg_minor_two G
  rw [← a2]
  rw [Fin.succAbove_zero] at a1
  rw [← a1, avg]
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum, Fin.succAbove_zero]
  ring

/-! ### Signs -/

lemma skew_det_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = -M) :
    0 ≤ M.det := by
  set p : ℝ[X] := (pencil M).det with hp
  have ev : ∀ t : ℝ, p.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) + M).det := by
    intro t
    rw [hp, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [pencil, Matrix.one_apply]
    split <;> simp
  have hq : ∀ x : Fin n → ℝ, x ⬝ᵥ (M.mulVec x) = 0 := by
    intro x
    have h1 : x ⬝ᵥ (M.mulVec x) = x ⬝ᵥ (M.transpose.mulVec x) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm x (Matrix.vecMul x M),
        ← Matrix.dotProduct_mulVec]
    rw [hM, Matrix.neg_mulVec, dotProduct_neg] at h1
    linarith
  have hne : ∀ t : ℝ, 0 < t → p.eval t ≠ 0 := by
    intro t ht h0
    rw [ev] at h0
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : x ⬝ᵥ ((t • (1 : Matrix (Fin n) (Fin n) ℝ) + M).mulVec x) = 0 := by
      rw [hx0]; simp
    rw [Matrix.add_mulVec, dotProduct_add, hq, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact hx (dotProduct_self_eq_zero.1 h)
  have hmonic : p.Monic ∧ p.natDegree = n := by
    have : p = (-M).charpoly := by
      rw [hp, Matrix.charpoly]
      congr 1
      ext1 i j
      simp [pencil, Matrix.charmatrix_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [this]
    exact ⟨Matrix.charpoly_monic _, by simp [Matrix.charpoly_natDegree_eq_dim]⟩
  by_contra hneg
  push Not at hneg
  have h0 : p.eval 0 < 0 := by rw [ev]; simpa using hneg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hneg; linarith
  have htop : Filter.Tendsto (fun x => p.eval x) Filter.atTop Filter.atTop :=
    p.tendsto_atTop_of_leadingCoeff_nonneg
      (by rw [degree_eq_natDegree hmonic.1.ne_zero, hmonic.2]; exact_mod_cast hn)
      (by rw [hmonic.1.leadingCoeff]; norm_num)
  obtain ⟨T, hT1, hT2⟩ := ((htop.eventually_ge_atTop 1).and
    (Filter.eventually_gt_atTop 0)).exists
  have := intermediate_value_Icc hT2.le (p.continuous.continuousOn (s := Set.Icc 0 T))
  obtain ⟨t, ht, ht0⟩ := this (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h0.le, by linarith⟩)
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h; simp only at ht0; linarith
  · exact hne t h ht0

lemma B_skew {n : ℕ} (G : SimpleGraph (Fin n)) (σ) : (B G σ).transpose = -(B G σ) := by
  ext i j
  simp only [B, Matrix.transpose_apply, Matrix.neg_apply, G.adj_comm j i]
  by_cases h : G.Adj i j
  · have hne : σ i ≠ σ j := fun e => h.ne (σ.injective e)
    rcases lt_or_gt_of_ne hne with h2 | h2 <;> simp [h, h2, not_lt_of_gt h2]
  · simp [h]

lemma coeff_zero_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : (pencil M).det.coeff 0 = M.det := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [pencil, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_C]
  split <;> simp

lemma avg_coeff_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    (avg G).coeff 0 = (n.factorial : ℝ)⁻¹ * ∑ σ, (B G σ).det := by
  simp [avg, coeff_C_mul, Polynomial.finsetSum_coeff, coeff_zero_det]

lemma avg_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ (avg G).coeff 0 := by
  rw [avg_coeff_zero]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => skew_det_nonneg _ (B_skew G σ))

lemma avg_odd {n : ℕ} (G : SimpleGraph (Fin n)) (hn : Odd n) : (avg G).coeff 0 = 0 := by
  rw [avg_coeff_zero, Finset.sum_eq_zero, mul_zero]
  intro σ _
  have h1 : (B G σ).det = (-(B G σ)).det := by rw [← B_skew, Matrix.det_transpose]
  rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow] at h1
  linarith


/-! ### The average for a set of vertices -/

variable {V : Type*} (G : SimpleGraph V)

/-- The averaged polynomial of the subgraph of `G` induced on `S`. -/
def av (S : Finset V) : ℝ[X] := avg (G.comap fun i => ((S.equivFin.symm i : S) : V))

lemma av_eq {n : ℕ} (S : Finset V) (f : Fin n → V) (hf : Function.Injective f)
    (hS : ∀ v, v ∈ S ↔ ∃ i, f i = v) : av G S = avg (G.comap f) := by
  have hc : n = S.card := by
    have : S = univ.image f := by ext v; simp [hS]
    rw [this, Finset.card_image_of_injective _ hf]; simp
  subst hc
  have hg : Function.Injective (fun i => S.equivFin ⟨f i, (hS _).2 ⟨i, rfl⟩⟩) := by
    intro i j h
    have := S.equivFin.injective h
    exact hf (congrArg Subtype.val this)
  let e : Perm (Fin S.card) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hg)
  have : G.comap f = (G.comap fun i => ((S.equivFin.symm i : S) : V)).comap e := by
    ext i j
    simp [e]
  rw [this, avg_comap_perm, av]

lemma exists_enum (S : Finset V) : ∃ f : Fin S.card → V, Function.Injective f ∧
    ∀ v, v ∈ S ↔ ∃ i, f i = v := by
  refine ⟨fun i => ((S.equivFin.symm i : S) : V), ?_, ?_⟩
  · intro i j h; exact S.equivFin.symm.injective (Subtype.ext h)
  · intro v
    constructor
    · intro hv; exact ⟨S.equivFin ⟨v, hv⟩, by simp⟩
    · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2

lemma exists_enum' {n : ℕ} (S : Finset V) (h : S.card = n) : ∃ f : Fin n → V,
    Function.Injective f ∧ ∀ v, v ∈ S ↔ ∃ i, f i = v := by
  subst h; exact exists_enum S

lemma exists_enum_cons {n : ℕ} (S : Finset V) {u : V} (hu : u ∈ S) (g : Fin n → V)
    (hg : Function.Injective g) (hS : ∀ v, v ∈ S.erase u ↔ ∃ i, g i = v) :
    Function.Injective (Fin.cons u g : Fin (n + 1) → V) ∧
      ∀ v, v ∈ S ↔ ∃ i, (Fin.cons u g : Fin (n + 1) → V) i = v := by
  constructor
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, hg⟩
    rintro ⟨i, hi⟩
    exact Finset.notMem_erase u S ((hS u).2 ⟨i, hi⟩)
  · intro v
    rw [Fin.exists_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hS]
    by_cases h : v = u
    · subst h; simp [hu]
    · simp [h, Ne.symm h]

lemma av_empty : av G ∅ = 1 := by
  rw [av_eq G ∅ (Fin.elim0 : Fin 0 → V) (fun i => i.elim0) (by simp)]
  simp [avg]

lemma derivative_av (S : Finset V) : derivative (av G S) = ∑ v ∈ S, av G (S.erase v) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [av_empty]
  obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by have := hne.card_pos; omega⟩
  obtain ⟨f, hf, hS⟩ := exists_enum' S hn
  rw [av_eq G S f hf hS, derivative_avg]
  have hSim : S = univ.image f := by ext v; simp [hS]
  have : ∑ v ∈ S, av G (S.erase v) = ∑ i, av G (S.erase (f i)) := by
    conv_lhs => rw [hSim]
    rw [Finset.sum_image (fun a _ b _ h => hf h), ← hSim]
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [av_eq G (S.erase (f i)) (f ∘ i.succAbove) (hf.comp Fin.succAbove_right_injective)]
  · rfl
  · intro v
    rw [Finset.mem_erase, hS]
    constructor
    · rintro ⟨h1, j, rfl⟩
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (fun e => h1 (by rw [e]))
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fun e => Fin.succAbove_ne i k (hf e), _, rfl⟩

lemma av_isolated (S : Finset V) {u : V} (hu : u ∈ S) (h : ∀ x ∈ S, ¬ G.Adj u x) :
    av G S = X * av G (S.erase u) := by
  obtain ⟨g, hg, hS⟩ := exists_enum (S.erase u)
  obtain ⟨h1, h2⟩ := exists_enum_cons S hu g hg hS
  rw [av_eq G S _ h1 h2, av_eq G _ g hg hS, avg_isolated]
  · rfl
  · intro j
    simp only [SimpleGraph.comap_adj, Fin.cons_zero]
    exact h _ ((h2 _).2 ⟨j, rfl⟩)

lemma av_leaf (S : Finset V) {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (h : ∀ x ∈ S, G.Adj u x ↔ x = w) :
    av G S = X * av G (S.erase u) + av G ((S.erase u).erase w) := by
  have huw : w ≠ u := fun e => by have := (h w hw).2 rfl; rw [e] at this; exact this.ne rfl
  have hw' : w ∈ S.erase u := Finset.mem_erase.2 ⟨huw, hw⟩
  obtain ⟨g, hg, hS⟩ := exists_enum ((S.erase u).erase w)
  obtain ⟨h1, h2⟩ := exists_enum_cons (S.erase u) hw' g hg hS
  obtain ⟨h3, h4⟩ := exists_enum_cons S hu _ h1 h2
  rw [av_eq G S _ h3 h4, av_eq G _ _ h1 h2, av_eq G _ g hg hS, avg_leaf]
  · rfl
  · intro j
    simp only [SimpleGraph.comap_adj, Fin.cons_zero]
    rw [h _ ((h4 _).2 ⟨j, rfl⟩)]
    constructor
    · intro e
      apply h3
      rw [e]; rfl
    · rintro rfl; rfl

/-! ### The two coefficients that matter -/

/-- The term of the averaged polynomial that is free of `x`. -/
def c0 (S : Finset V) : ℝ := (av G S).coeff 0
/-- The coefficient of `x`. -/
def c1 (S : Finset V) : ℝ := (av G S).coeff 1

lemma c0_nonneg (S : Finset V) : 0 ≤ c0 G S := avg_nonneg _

lemma c1_eq (S : Finset V) : c1 G S = ∑ v ∈ S, c0 G (S.erase v) := by
  have := congrArg (fun p => p.coeff 0) (derivative_av G S)
  simp only [coeff_derivative, Polynomial.finsetSum_coeff] at this
  simpa [c1, c0] using this

lemma c1_nonneg (S : Finset V) : 0 ≤ c1 G S := by
  rw [c1_eq]; exact Finset.sum_nonneg fun _ _ => c0_nonneg G _

lemma c0_empty : c0 G ∅ = 1 := by simp [c0, av_empty]

lemma c0_isolated (S : Finset V) {u : V} (hu : u ∈ S) (h : ∀ x ∈ S, ¬ G.Adj u x) :
    c0 G S = 0 := by simp [c0, av_isolated G S hu h]

lemma c0_leaf (S : Finset V) {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (h : ∀ x ∈ S, G.Adj u x ↔ x = w) : c0 G S = c0 G ((S.erase u).erase w) := by
  simp [c0, av_leaf G S hu hw h]

lemma c1_leaf (S : Finset V) {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (h : ∀ x ∈ S, G.Adj u x ↔ x = w) :
    c1 G S = c0 G (S.erase u) + c1 G ((S.erase u).erase w) := by
  have := coeff_X_mul (av G (S.erase u)) 0
  simp only [zero_add] at this
  simp [c1, c0, av_leaf G S hu hw h, this]

/-- Deleting the neighbour of a leaf: the coefficient of `x` is the constant term of the whole. -/
lemma c1_support (S : Finset V) {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (h : ∀ x ∈ S, G.Adj u x ↔ x = w) : c1 G (S.erase w) = c0 G S := by
  have huw : u ≠ w := fun e => by have := (h w hw).2 rfl; rw [e] at this; exact this.ne rfl
  have hu' : u ∈ S.erase w := Finset.mem_erase.2 ⟨huw, hu⟩
  rw [c1_eq, Finset.sum_eq_single u]
  · rw [c0_leaf G S hu hw h, Finset.erase_right_comm]
  · intro x hx hxu
    refine c0_isolated G _ (u := u) (Finset.mem_erase.2 ⟨hxu.symm, hu'⟩) ?_
    intro y hy
    rw [Finset.mem_erase, Finset.mem_erase] at hy
    rw [h y hy.2.2]; exact hy.2.1
  · intro h; exact absurd hu' h

/-- Degree of `v` inside `S`. -/
def dg (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

/-- What the induction needs to know about sets with all inner degrees at least two. -/
def Base : Prop := ∀ S : Finset V, S.Nonempty → Even S.card → (∀ v ∈ S, 2 ≤ dg G S v) →
  c0 G S ≤ S.card / 2 ∧ ∀ v ∈ S, (S.card : ℝ) / 2 ≤ c1 G (S.erase v)

lemma trichotomy (S : Finset V) : (∃ u ∈ S, ∀ x ∈ S, ¬ G.Adj u x) ∨
    (∃ u ∈ S, ∃ w ∈ S, ∀ x ∈ S, G.Adj u x ↔ x = w) ∨ (∀ v ∈ S, 2 ≤ dg G S v) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, u, hu, h3⟩ := hcon
  have h4 : dg G S u = 0 ∨ dg G S u = 1 := by omega
  rcases h4 with h4 | h4
  · rw [dg, Finset.card_eq_zero] at h4
    obtain ⟨x, hx, hax⟩ := h1 u hu
    have : x ∈ S.filter (G.Adj u) := Finset.mem_filter.2 ⟨hx, hax⟩
    rw [h4] at this; simp at this
  · rw [dg, Finset.card_eq_one] at h4
    obtain ⟨w, hw⟩ := h4
    have hwS : w ∈ S.filter (G.Adj u) := by rw [hw]; simp
    obtain ⟨x, hx, hx2⟩ := h2 u hu w (Finset.mem_filter.1 hwS).1
    rcases hx2 with ⟨ha, hne⟩ | ⟨ha, rfl⟩
    · have : x ∈ S.filter (G.Adj u) := Finset.mem_filter.2 ⟨hx, ha⟩
      rw [hw] at this; exact hne (by simpa using this)
    · exact ha (Finset.mem_filter.1 hwS).2

lemma erase2_card (S : Finset V) {u w : V} (hu : u ∈ S) (hw : w ∈ S) (huw : u ≠ w) :
    ((S.erase u).erase w).card + 2 = S.card := by
  have h1 := Finset.card_erase_add_one hu
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨huw.symm, hw⟩)
  omega

lemma leaf_ne (S : Finset V) {u w : V} (hw : w ∈ S)
    (h : ∀ x ∈ S, G.Adj u x ↔ x = w) : u ≠ w := fun e => by
  have := (h w hw).2 rfl; rw [e] at this; exact this.ne rfl

/-- The constant term is at most `max 1 (|S| / 2)`. -/
lemma c0_le (hB : Base G) : ∀ (k : ℕ) (S : Finset V), S.card = 2 * k → c0 G S ≤ max 1 (k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [this, c0_empty]; exact le_max_left _ _
  | succ k ih =>
    intro S hS
    rcases trichotomy G S with ⟨u, hu, h⟩ | ⟨u, hu, w, hw, h⟩ | h
    · rw [c0_isolated G S hu h]; positivity
    · rw [c0_leaf G S hu hw h]
      have := erase2_card S hu hw (leaf_ne G S hw h)
      refine (ih _ (by omega)).trans (max_le_max le_rfl ?_)
      push_cast; linarith
    · have := (hB S (Finset.card_pos.1 (by omega)) ⟨k + 1, by omega⟩ h).1
      rw [hS] at this
      refine this.trans (le_max_of_le_right ?_)
      push_cast; linarith

/-- With a leaf present the bound improves. -/
lemma c0_lt_of_leaf (hB : Base G) (k : ℕ) (hk : 2 ≤ k) (S : Finset V) (hS : S.card = 2 * k)
    {u w : V} (hu : u ∈ S) (hw : w ∈ S) (h : ∀ x ∈ S, G.Adj u x ↔ x = w) :
    c0 G S < k := by
  rw [c0_leaf G S hu hw h]
  have := erase2_card S hu hw (leaf_ne G S hw h)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (c0_le G hB j _ (by omega)).trans_lt ?_
  have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  rw [max_eq_right this]; push_cast; linarith

/-- The constant term of `S` is at most the coefficient of `x` for every card. -/
lemma c0_le_c1 (hB : Base G) : ∀ (k : ℕ) (S : Finset V), S.card = 2 * k → ∀ v ∈ S,
    c0 G S ≤ c1 G (S.erase v) := by
  intro k
  induction k with
  | zero =>
    intro S hS v hv
    have : S = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [this] at hv; simp at hv
  | succ k ih =>
    intro S hS v hv
    rcases trichotomy G S with ⟨u, hu, h⟩ | ⟨u, hu, w, hw, h⟩ | h
    · rw [c0_isolated G S hu h]; exact c1_nonneg G _
    · have huw := leaf_ne G S hw h
      have hcard := erase2_card S hu hw huw
      by_cases hvw : v = w
      · subst hvw; rw [c1_support G S hu hw h]
      by_cases hvu : v = u
      · subst hvu
        rw [c0_leaf G S hu hw h, c1_eq]
        exact Finset.single_le_sum (f := fun x => c0 G ((S.erase v).erase x))
          (fun x _ => c0_nonneg G _) (Finset.mem_erase.2 ⟨huw.symm, hw⟩)
      · have hu' : u ∈ S.erase v := Finset.mem_erase.2 ⟨Ne.symm hvu, hu⟩
        have hw' : w ∈ S.erase v := Finset.mem_erase.2 ⟨Ne.symm hvw, hw⟩
        have h' : ∀ x ∈ S.erase v, G.Adj u x ↔ x = w :=
          fun x hx => h x (Finset.mem_of_mem_erase hx)
        rw [c0_leaf G S hu hw h, c1_leaf G _ hu' hw' h']
        have h1 := ih ((S.erase u).erase w) (by omega) v
          (Finset.mem_erase.2 ⟨hvw, Finset.mem_erase.2 ⟨hvu, hv⟩⟩)
        have h2 : ((S.erase v).erase u).erase w = ((S.erase u).erase w).erase v := by
          rw [Finset.erase_right_comm (a := v), Finset.erase_right_comm (a := v)]
        rw [h2]
        have := c0_nonneg G ((S.erase v).erase u)
        linarith
    · obtain ⟨h1, h2⟩ := hB S (Finset.card_pos.1 (by omega)) ⟨k + 1, by omega⟩ h
      exact h1.trans (h2 v hv)


/-! ### One cycle and no leaves means a cycle graph -/

/-- `G` becomes acyclic after deleting at most one edge. -/
def OneCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b, (G.deleteEdges {s(a, b)}).IsAcyclic

lemma closed_eq_univ {W : Type*} {K : SimpleGraph W} (hK : K.Connected) (T : Set W)
    (hne : T.Nonempty) (hT : ∀ x ∈ T, ∀ y, K.Adj x y → y ∈ T) : T = Set.univ := by
  obtain ⟨x, hx⟩ := hne
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨p⟩ := hK.preconnected x y
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hT _ hx _ h)

lemma cycle_of_degrees {V : Type*} (G : SimpleGraph V) (hG : OneCycle G) (S : Finset V)
    (hne : S.Nonempty) (hd : ∀ v ∈ S, 2 ≤ dg G S v) :
    3 ≤ S.card ∧ ∃ f : Fin S.card → V, Function.Injective f ∧ (∀ v, v ∈ S ↔ ∃ i, f i = v) ∧
      G.comap f = cycleGraph S.card := by
  obtain ⟨a, b, hab⟩ := hG
  set K : SimpleGraph S := G.comap (Subtype.val : S → V) with hKdef
  set K' : SimpleGraph S := (G.deleteEdges {s(a, b)}).comap (Subtype.val : S → V) with hK'def
  have : Nonempty S := ⟨⟨_, hne.choose_spec⟩⟩
  have hKK' : K' ≤ K := by
    intro x y h
    simp only [hK'def, hKdef, SimpleGraph.comap_adj, deleteEdges_adj] at h ⊢
    exact h.1
  have hac : K'.IsAcyclic :=
    hab.comap (⟨Subtype.val, fun {x y} h => h⟩ : K' →g G.deleteEdges {s(a, b)})
      Subtype.val_injective
  have hcard : Nat.card S = S.card := by simp
  have e' : K'.edgeSet.ncard + 1 ≤ S.card := by
    have := hac.ncard_edgeSet_add_one_le_card; rwa [hcard] at this
  have e1 : K.edgeSet.ncard ≤ K'.edgeSet.ncard + 1 := by
    have hsub : K.edgeSet ⊆ K'.edgeSet ∪ (Sym2.map Subtype.val) ⁻¹' {s(a, b)} := by
      intro e he
      induction e with
      | _ x y =>
        by_cases h : s((x : V), (y : V)) = s(a, b)
        · right; simpa using h
        · left
          simp only [mem_edgeSet, hK'def, hKdef, SimpleGraph.comap_adj, deleteEdges_adj] at he ⊢
          exact ⟨he, by simpa using h⟩
    have h1 : ((Sym2.map (Subtype.val : S → V)) ⁻¹' {s(a, b)}).ncard ≤ 1 := by
      rw [Set.ncard_le_one]
      intro x hx y hy
      exact Sym2.map.injective Subtype.val_injective (hx.trans hy.symm)
    calc K.edgeSet.ncard ≤ _ := Set.ncard_le_ncard hsub
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ _ := by omega
  have hdeg : ∀ v : S, K.degree v = dg G S v := by
    intro v
    rw [dg, ← card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext x
    simp [hKdef]
    tauto
  have hsum : ∑ v : S, K.degree v = 2 * K.edgeSet.ncard := by
    rw [sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]
  have hge : ∑ v : S, 2 ≤ ∑ v : S, K.degree v :=
    Finset.sum_le_sum fun v _ => by rw [hdeg]; exact hd v v.2
  have hcs : ∑ v : S, 2 = 2 * S.card := by simp [mul_comm]
  have hdeg2 : ∀ v : S, K.degree v = 2 := by
    have : ∑ v : S, 2 = ∑ v : S, K.degree v := le_antisymm hge (by omega)
    have h := (Finset.sum_eq_sum_iff_of_le (fun v _ => by rw [hdeg]; exact hd v v.2)).1 this
    exact fun v => (h v (mem_univ v)).symm
  have hconn : K.Connected := by
    have ht : K'.IsTree := by
      rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, hcard]
      exact ⟨hac, by omega⟩
    exact ht.connected.mono hKK'
  have hnac : ¬ K.IsAcyclic := by
    intro h
    have := h.ncard_edgeSet_add_one_le_card
    rw [hcard] at this; omega
  rw [isAcyclic_iff_free_cycleGraph] at hnac
  push Not at hnac
  obtain ⟨n, hn, hfree⟩ := hnac
  obtain ⟨c⟩ : (cycleGraph n).IsContained K := by simpa [SimpleGraph.Free] using hfree
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hinj : Function.Injective c := c.injective
  have hnb : ∀ i, K.neighborFinset (c i) = {c (i - 1), c (i + 1)} := by
    intro i
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact c.toHom.map_adj (by rw [cycleGraph_adj]; left; abel)
      · exact c.toHom.map_adj (by rw [cycleGraph_adj]; right; abel)
    · rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair]
      intro h
      have h1 := hinj h
      have h2 : (cycleGraph (k + 3)).degree i = 2 := cycleGraph_degree_three_le
      rw [cycleGraph_degree_two_le, h1] at h2
      simp at h2
  have hsurj : Function.Surjective c := by
    have := closed_eq_univ hconn (Set.range c) ⟨_, 0, rfl⟩ (by
      rintro _ ⟨i, rfl⟩ y hy
      rw [← mem_neighborFinset, hnb] at hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact ⟨_, rfl⟩)
    exact Set.range_eq_univ.1 this
  have hm : S.card = k + 3 := by
    have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    simpa using this.symm
  rw [hm]
  refine ⟨by omega, fun i => (c i : V), fun i j h => hinj (Subtype.ext h), ?_, ?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := hsurj ⟨v, hv⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩; exact (c i).2
  · ext i j
    have h1 : (G.comap fun i => ((c i : S) : V)).Adj i j ↔ c j ∈ K.neighborFinset (c i) := by
      rw [mem_neighborFinset]; rfl
    rw [h1, hnb, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff, hinj.eq_iff,
      cycleGraph_adj]
    constructor
    · rintro (rfl | rfl)
      · left; abel
      · right; abel
    · rintro (h | h)
      · left; rw [← h]; abel
      · right; rw [← h]; abel

/-- A connected graph with as many edges as vertices. -/
def Unicyclic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := G.Connected ∧ G.edgeSet.ncard = n

lemma Unicyclic.oneCycle {n : ℕ} {G : SimpleGraph (Fin n)} (h : Unicyclic G) : OneCycle G := by
  obtain ⟨hc, he⟩ := h
  have hnac : ¬ G.IsAcyclic := by
    intro h
    have := hc.nonempty
    have := h.ncard_edgeSet_add_one_le_card
    simp at this; omega
  rw [isAcyclic_iff_forall_adj_isBridge] at hnac
  push Not at hnac
  obtain ⟨a, b, hab, hbr⟩ := hnac
  refine ⟨a, b, ?_⟩
  have hc' := hc.preconnected.connected_deleteEdges_of_not_isBridge hbr
  have : (G.deleteEdges {s(a, b)}).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hc', ?_⟩
    have h1 : (G.deleteEdges {s(a, b)}).edgeSet = G.edgeSet \ {s(a, b)} := edgeSet_deleteEdges _
    have h2 := Set.ncard_diff_singleton_add_one (s := G.edgeSet) (a := s(a, b)) hab
    rw [Nat.card_coe_set_eq, h1, h2, he]; simp
  exact this.isAcyclic


/-! ### Paths -/

lemma avg_zero (G : SimpleGraph (Fin 0)) : avg G = 1 := by simp [avg]

lemma path_step (k : ℕ) :
    avg (pathGraph (k + 2)) = X * avg (pathGraph (k + 1)) + avg (pathGraph k) := by
  have h1 : (pathGraph (k + 2)).comap Fin.succ = pathGraph (k + 1) := by
    ext i j; simp [pathGraph_adj]
  have h2 : (pathGraph (k + 1)).comap Fin.succ = pathGraph k := by
    ext i j; simp [pathGraph_adj]
  rw [avg_leaf, h1, h2]
  intro j
  rw [pathGraph_adj, Fin.ext_iff]
  simp [eq_comm]

lemma path_one : avg (pathGraph 1) = X := by
  rw [avg_isolated, avg_zero, mul_one]
  intro j; rw [pathGraph_adj]; omega

lemma path_coeffs (j : ℕ) : (avg (pathGraph (2 * j))).coeff 0 = 1 ∧
    (avg (pathGraph (2 * j + 1))).coeff 0 = 0 ∧ (avg (pathGraph (2 * j + 1))).coeff 1 = j + 1 := by
  induction j with
  | zero => simp [avg_zero, path_one]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have a : avg (pathGraph (2 * (j + 1))) =
        X * avg (pathGraph (2 * j + 1)) + avg (pathGraph (2 * j)) := path_step (2 * j)
    have e0 : (avg (pathGraph (2 * (j + 1)))).coeff 0 = 1 := by rw [a]; simp [h1]
    have b : avg (pathGraph (2 * (j + 1) + 1)) =
        X * avg (pathGraph (2 * (j + 1))) + avg (pathGraph (2 * j + 1)) := path_step (2 * j + 1)
    refine ⟨e0, by rw [b]; simp [h2], ?_⟩
    have := coeff_X_mul (avg (pathGraph (2 * (j + 1)))) 0
    simp only [zero_add] at this
    rw [b, coeff_add, this, e0, h3]; push_cast; ring

/-! ### Cycles -/

lemma cycle_card (k : ℕ) (hk : 2 ≤ k) : (cycleGraph (k + 1)).comap Fin.succ = pathGraph k := by
  ext i j
  have hi := i.2; have hj := j.2
  simp only [SimpleGraph.comap_adj, cycleGraph_adj', pathGraph_adj, Fin.sub_def, Fin.val_succ]
  have key : ∀ x y : ℕ, x < k → y < k → ((k + 1 - (y + 1) + (x + 1)) % (k + 1) = 1 ↔ y + 1 = x) := by
    intro x y hx hy
    rcases Nat.lt_or_ge (k + 1 - (y + 1) + (x + 1)) (k + 1) with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  rw [key _ _ hi hj, key _ _ hj hi]
  tauto

/-- A permutation moving every point one step around the cycle. -/
def Good {m : ℕ} (π : Perm (Fin (m + 2))) : Prop := ∀ i, π i = i + 1 ∨ π i = i - 1

lemma good_up {m : ℕ} {π : Perm (Fin (m + 2))} (h : Good π) (i : Fin (m + 2)) (hi : π i = i + 1)
    (t : ℕ) : π (i + t • (1 + 1)) = i + t • (1 + 1) + 1 := by
  induction t with
  | zero => simpa using hi
  | succ t ih =>
    have e : i + (t + 1) • (1 + 1 : Fin (m + 2)) = i + t • (1 + 1) + 1 + 1 := by
      rw [succ_nsmul]; abel
    rw [e]
    rcases h (i + t • (1 + 1) + 1 + 1) with h1 | h1
    · exact h1
    · have h2 : π (i + t • (1 + 1) + 1 + 1) = π (i + t • (1 + 1)) := by rw [h1, ih]; abel
      have h3 := π.injective h2
      rw [h1]
      have h4 : i + t • (1 + 1 : Fin (m + 2)) + 1 + 1 - 1 = i + t • (1 + 1) + 1 := by abel
      rw [h4]
      nth_rewrite 1 [← h3]; rfl

lemma good_down {m : ℕ} {π : Perm (Fin (m + 2))} (h : Good π) (i : Fin (m + 2)) (hi : π i = i - 1)
    (t : ℕ) : π (i - t • (1 + 1)) = i - t • (1 + 1) - 1 := by
  induction t with
  | zero => simpa using hi
  | succ t ih =>
    have e : i - (t + 1) • (1 + 1 : Fin (m + 2)) = i - t • (1 + 1) - 1 - 1 := by
      rw [succ_nsmul]; abel
    rw [e]
    rcases h (i - t • (1 + 1) - 1 - 1) with h1 | h1
    · have h2 : π (i - t • (1 + 1) - 1 - 1) = π (i - t • (1 + 1)) := by rw [h1, ih]; abel
      have h3 := π.injective h2
      rw [h1]
      have h4 : i - t • (1 + 1 : Fin (m + 2)) - 1 - 1 + 1 = i - t • (1 + 1) - 1 := by abel
      rw [h4]
      nth_rewrite 1 [← h3]; rfl
    · exact h1

lemma fin_nsmul_one {m : ℕ} (j : Fin (m + 2)) : j = j.val • (1 : Fin (m + 2)) := by
  ext
  have : ∀ t : ℕ, ((t • (1 : Fin (m + 2)) : Fin (m + 2)) : ℕ) = t % (m + 2) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [succ_nsmul, Fin.val_add, ih]; simp [Nat.add_mod]
  rw [this, Nat.mod_eq_of_lt j.2]

lemma fin_period {m : ℕ} (x : Fin (m + 2)) : (m + 2) • x = 0 := by
  have := card_nsmul_eq_zero (x := x); simpa using this

lemma fin_cases_two {m : ℕ} (j : Fin (m + 2)) :
    ∃ t : ℕ, j = 0 + t • (1 + 1) ∨ j = 1 + t • (1 + 1) := by
  refine ⟨j.val / 2, ?_⟩
  have h := fin_nsmul_one j
  have h2 : ∀ t : ℕ, t • (1 + 1 : Fin (m + 2)) = (2 * t) • (1 : Fin (m + 2)) := by
    intro t; rw [mul_comm, mul_nsmul', two_nsmul]
  rcases Nat.even_or_odd' j.val with ⟨c, hc | hc⟩
  · left
    rw [h2, zero_add, show 2 * (j.val / 2) = j.val by omega]; exact h
  · right
    rw [h2, ← succ_nsmul', show 2 * (j.val / 2) + 1 = j.val by omega]; exact h

lemma up_eq_down {m : ℕ} (i : Fin (m + 2)) (t : ℕ) :
    ∃ t' : ℕ, i + t • (1 + 1) = i - t' • (1 + 1) := by
  refine ⟨(m + 1) * t, ?_⟩
  have h := fin_period (t • (1 + 1 : Fin (m + 2)))
  have : ((m + 1) * t) • (1 + 1 : Fin (m + 2)) + t • (1 + 1) = 0 := by
    rw [← h, mul_nsmul', ← succ_nsmul]
  rw [eq_sub_iff_add_eq, add_assoc, add_comm (t • _), this, add_zero]

lemma good_agree {m : ℕ} {π ρ : Perm (Fin (m + 2))} (h : Good π) (g : Good ρ) (i : Fin (m + 2))
    (e : π i = ρ i) (t : ℕ) : π (i + t • (1 + 1)) = ρ (i + t • (1 + 1)) := by
  rcases h i with h1 | h1
  · rw [good_up h i h1, good_up g i (e ▸ h1)]
  · obtain ⟨t', ht'⟩ := up_eq_down i t
    rw [ht', good_down h i h1, good_down g i (e ▸ h1)]

lemma good_card (m : ℕ) : (univ.filter (fun π : Perm (Fin (m + 2)) => Good π)).card ≤ 4 := by
  let T : Finset (Fin (m + 2) × Fin (m + 2)) := {0 + 1, 0 - 1} ×ˢ {1 + 1, 1 - 1}
  have hT : T.card ≤ 4 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
  refine (Finset.card_le_card_of_injOn (fun π => (π 0, π 1)) ?_ ?_).trans hT
  · intro π hπ
    have h : Good π := by simpa using hπ
    have h0 := h 0; have h1 := h 1
    simp only [T, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨h0, h1⟩
  · intro π hπ ρ hρ e
    have h : Good π := by simpa using hπ
    have g : Good ρ := by simpa using hρ
    simp only [Prod.mk.injEq] at e
    ext1 j
    obtain ⟨t, rfl | rfl⟩ := fin_cases_two j
    · exact good_agree h g 0 e.1 t
    · exact good_agree h g 1 e.2 t

lemma cycle_det_le {m : ℕ} (σ : Perm (Fin (m + 2))) : (B (cycleGraph (m + 2)) σ).det ≤ 4 := by
  rw [Matrix.det_apply']
  have key : ∀ π : Perm (Fin (m + 2)), ((Perm.sign π : ℤ) : ℝ) *
      ∏ i, B (cycleGraph (m + 2)) σ (π i) i ≤ if Good π then 1 else 0 := by
    intro π
    split
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, Finset.abs_prod]
      have h1 : |((Perm.sign π : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
      rw [h1, one_mul]
      apply Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
      intro i _
      unfold B; split <;> [split; skip] <;> simp
    · next h =>
      have : ∃ i, ¬ (cycleGraph (m + 2)).Adj (π i) i := by
        by_contra hc
        push Not at hc
        apply h
        intro i
        rcases cycleGraph_adj.1 (hc i) with h1 | h1
        · left; rw [← h1]; abel
        · right; rw [← h1]; abel
      obtain ⟨i, hi⟩ := this
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [B, hi]), mul_zero]
  refine (Finset.sum_le_sum fun π _ => key π).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast good_card m

/-- An integer copy of the matrix, for evaluation. -/
def Bz {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ := fun i j => if G.Adj i j then (if σ i < σ j then 1 else -1) else 0

lemma B_eq_Bz {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Perm (Fin n)) :
    (B G σ).det = ((Bz G σ).det : ℤ) := by
  rw [show ((Bz G σ).det : ℝ) = (Int.castRingHom ℝ) (Bz G σ).det from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp only [B, Bz, RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases h : G.Adj i j <;> by_cases h2 : σ i < σ j <;> simp [h, h2]

lemma sum4 : ∑ σ : Perm (Fin 4), (Bz (cycleGraph 4) σ).det = 32 := by decide +kernel

/-- The skew-symmetric matrix of a weighted 6-cycle. -/
def M6 (a b c d e f : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,a,0,0,0,-f; -a,0,b,0,0,0; 0,-b,0,c,0,0; 0,0,-c,0,d,0; 0,0,0,-d,0,e; f,0,0,0,-e,0]

lemma M6_det (a b c d e f : ℤ) : (M6 a b c d e f).det = (a * c * e - b * d * f) ^ 2 := by
  simp [M6, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring

/-- The sign of the step from `i` to `j`. -/
def sg (σ : Perm (Fin 6)) (i j : Fin 6) : ℤ := if σ i < σ j then 1 else -1

set_option maxRecDepth 100000 in
lemma sum6_aux : ∑ σ : Perm (Fin 6), (sg σ 0 1 * sg σ 2 3 * sg σ 4 5 -
    sg σ 1 2 * sg σ 3 4 * sg σ 5 0) ^ 2 = 1632 := by decide +kernel

lemma sg_symm (σ : Perm (Fin 6)) {i j : Fin 6} (h : i ≠ j) : sg σ j i = - sg σ i j := by
  have hne : σ i ≠ σ j := fun e => h (σ.injective e)
  unfold sg
  rcases lt_or_gt_of_ne hne with h2 | h2 <;> simp [h2, not_lt_of_gt h2]

lemma Bz6 (σ : Perm (Fin 6)) : Bz (cycleGraph 6) σ =
    M6 (sg σ 0 1) (sg σ 1 2) (sg σ 2 3) (sg σ 3 4) (sg σ 4 5) (sg σ 5 0) := by
  have h : ∀ i j : Fin 6, Bz (cycleGraph 6) σ i j =
      if (cycleGraph 6).Adj i j then sg σ i j else 0 := fun i j => rfl
  have a : ∀ i j : Fin 6, (cycleGraph 6).Adj i j ↔ (i - j = 1 ∨ j - i = 1) := fun i j => Iff.rfl
  ext i j
  rw [h]
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [if_neg (by decide)]; rfl)
    | (rw [if_pos (by decide)]; rfl)
    | (rw [if_pos (by decide)]; exact sg_symm σ (by decide))

lemma sum6 : ∑ σ : Perm (Fin 6), (Bz (cycleGraph 6) σ).det = 1632 := by
  rw [← sum6_aux]
  exact Finset.sum_congr rfl fun σ _ => by rw [Bz6, M6_det]

/-- The constant term for an even cycle is at most half its length. -/
lemma cycle_c0_le (k : ℕ) (hk : 2 ≤ k) : (avg (cycleGraph (2 * k))).coeff 0 ≤ k := by
  rw [avg_coeff_zero]
  rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | h
  · simp_rw [B_eq_Bz]
    have : ∑ σ : Perm (Fin (2 * 2)), (((Bz (cycleGraph 4) σ).det : ℤ) : ℝ) = 32 := by
      exact_mod_cast sum4
    rw [show (∑ σ : Perm (Fin (2 * 2)), (((Bz (cycleGraph (2 * 2)) σ).det : ℤ) : ℝ)) = 32 from this]
    norm_num [Nat.factorial]
  · simp_rw [B_eq_Bz]
    have : ∑ σ : Perm (Fin (2 * 3)), (((Bz (cycleGraph 6) σ).det : ℤ) : ℝ) = 1632 := by
      exact_mod_cast sum6
    rw [show (∑ σ : Perm (Fin (2 * 3)), (((Bz (cycleGraph (2 * 3)) σ).det : ℤ) : ℝ)) = 1632
      from this]
    norm_num [Nat.factorial]
  · obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 2 := ⟨2 * k - 2, by omega⟩
    rw [hm]
    have h1 : ∑ σ : Perm (Fin (m + 2)), (B (cycleGraph (m + 2)) σ).det ≤
        ∑ σ : Perm (Fin (m + 2)), 4 := Finset.sum_le_sum fun σ _ => cycle_det_le σ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (0 : ℝ) < ((m + 2).factorial : ℝ) := by positivity
    have h3 : (4 : ℝ) ≤ k := by exact_mod_cast h
    calc _ ≤ ((m + 2).factorial : ℝ)⁻¹ * (((m + 2).factorial : ℝ) * 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 := by field_simp
      _ ≤ k := h3


/-! ### Remark 6.10 -/

lemma cycle_erase {V : Type*} (G : SimpleGraph V) (S : Finset V) {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 2) → V) (hf : Function.Injective f) (hS : ∀ v, v ∈ S ↔ ∃ i, f i = v)
    (hG : G.comap f = cycleGraph (n + 2)) {v : V} (hv : v ∈ S) :
    av G (S.erase v) = avg (pathGraph (n + 1)) := by
  obtain ⟨i, rfl⟩ := (hS _).1 hv
  let g : Fin (n + 2) → V := fun j => f (j + i)
  have hg : Function.Injective g := fun a b h => add_right_cancel (hf h)
  have hg0 : g 0 = f i := by simp [g]
  have hgS : ∀ v, v ∈ S ↔ ∃ j, g j = v := by
    intro v
    rw [hS]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j - i, by simp [g]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j + i, rfl⟩
  have hgG : G.comap g = cycleGraph (n + 2) := by
    ext a b
    have : (G.comap g).Adj a b ↔ (G.comap f).Adj (a + i) (b + i) := Iff.rfl
    rw [this, hG, cycleGraph_adj, cycleGraph_adj]
    simp
  rw [av_eq G (S.erase (f i)) (g ∘ Fin.succ) (hg.comp (Fin.succ_injective _))]
  · rw [← cycle_card (n + 1) (by omega), ← hgG]; rfl
  · intro v
    rw [Finset.mem_erase, hgS, ← hg0]
    constructor
    · rintro ⟨h1, j, rfl⟩
      have : j ≠ 0 := fun e => h1 (by rw [e])
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 this
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨fun e => Fin.succ_ne_zero k (hg e), _, rfl⟩

lemma cycle_facts {V : Type*} (G : SimpleGraph V) (hG : OneCycle G) (S : Finset V) (k : ℕ)
    (hk : S.card = 2 * k) (hne : S.Nonempty) (hd : ∀ v ∈ S, 2 ≤ dg G S v) :
    2 ≤ k ∧ av G S = avg (cycleGraph (2 * k)) ∧ ∀ v ∈ S, c1 G (S.erase v) = k := by
  obtain ⟨h3, f, hf, hS, hc⟩ := cycle_of_degrees G hG S hne hd
  have hk2 : 2 ≤ k := by omega
  refine ⟨hk2, ?_, ?_⟩
  · rw [av_eq G S f hf hS, hc, hk]
  · intro v hv
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hn : S.card = 2 * j + 2 := by omega
    have hx : ∃ g : Fin (2 * j + 2) → V, Function.Injective g ∧ (∀ v, v ∈ S ↔ ∃ i, g i = v) ∧
        G.comap g = cycleGraph (2 * j + 2) := by rw [← hn]; exact ⟨f, hf, hS, hc⟩
    obtain ⟨g, hg, hgS, hgc⟩ := hx
    have := cycle_erase G S (n := 2 * j) (by omega) g hg hgS hgc hv
    rw [c1, this, (path_coeffs j).2.2]; push_cast; ring

lemma base {V : Type*} (G : SimpleGraph V) (hG : OneCycle G) : Base G := by
  intro S hne hev hd
  obtain ⟨k, hk⟩ := hev
  have hk' : S.card = 2 * k := by omega
  obtain ⟨h2, h3, h4⟩ := cycle_facts G hG S k hk' hne hd
  have e : (S.card : ℝ) / 2 = k := by rw [hk']; push_cast; ring
  rw [e]
  refine ⟨?_, fun v hv => (h4 v hv).ge⟩
  rw [c0, h3]; exact cycle_c0_le k h2

/-- `S` without `v`, for vertices of any type. -/
def del {V : Type*} (S : Finset V) (v : V) : Finset V := S.erase v

/-- The vertex deck: the averaged polynomials of the graphs `G - v`. -/
def deck {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : Multiset ℝ[X] :=
  (univ : Finset (Fin (n + 1))).val.map fun v => avg (G.comap v.succAbove)

lemma av_univ {n : ℕ} (G : SimpleGraph (Fin n)) : av G univ = avg G := by
  rw [av_eq G univ id Function.injective_id (by simp)]; rfl

lemma av_erase {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    av G (del univ v) = avg (G.comap v.succAbove) := by
  refine av_eq G _ _ Fin.succAbove_right_injective ?_
  intro x
  simp only [del, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h => Fin.exists_succAbove_eq h, by rintro ⟨i, rfl⟩; exact Fin.succAbove_ne v i⟩

lemma mem_deck {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (p : ℝ[X]) :
    p ∈ deck G ↔ ∃ v, av G (del univ v) = p := by
  rw [deck, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_univ, true_and, av_erase]

lemma deck_sum {n : ℕ} (G : SimpleGraph (Fin (n + 1))) : (deck G).sum = derivative (avg G) := by
  rw [derivative_avg]; rfl

/-- What the deck says about a unicyclic graph of even order. -/
lemma even_cases {n k : ℕ} (G : SimpleGraph (Fin (n + 1))) (hG : Unicyclic G) (hk : n + 1 = 2 * k) :
    (∀ p ∈ deck G, (avg G).coeff 0 ≤ p.coeff 1) ∧
    (((∃ p ∈ deck G, p.coeff 1 = (avg G).coeff 0) ∧ (avg G).coeff 0 < k) ∨
      ((∀ p ∈ deck G, p.coeff 1 = k) ∧ avg G = avg (cycleGraph (2 * k)))) := by
  have hO := hG.oneCycle
  have hB := base G hO
  have hc : (univ : Finset (Fin (n + 1))).card = 2 * k := by simpa using hk
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hn : n = 1 := by omega
    subst hn
    have h1 := G.card_edgeFinset_le_card_choose_two
    have h2 := hG.2
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at h2
    rw [h2] at h1
    simp at h1
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨v, rfl⟩ := (mem_deck G p).1 hp
    have := c0_le_c1 G hB k univ hc v (mem_univ v)
    rw [c0, av_univ, c1] at this
    exact this
  rcases trichotomy G univ with ⟨u, hu, h⟩ | ⟨u, hu, w, hw, h⟩ | h
  · exfalso
    have := closed_eq_univ hG.1 {u} ⟨u, rfl⟩ (by
      rintro x hx y hy
      rw [Set.mem_singleton_iff] at hx
      subst hx; exact absurd hy (h y (mem_univ y)))
    have h1 := congrArg Set.ncard this
    rw [Set.ncard_singleton, Set.ncard_univ] at h1
    simp at h1; omega
  · left
    have h1 := c1_support G univ hu hw h
    have h2 := c0_lt_of_leaf G hB k hk2 univ hc hu hw h
    rw [c0, av_univ, c1] at h1
    rw [c0, av_univ] at h2
    exact ⟨⟨av G (del univ w), (mem_deck G _).2 ⟨w, rfl⟩, h1⟩, h2⟩
  · right
    obtain ⟨_, h3, h4⟩ := cycle_facts G hO univ k hc ⟨0, mem_univ _⟩ h
    refine ⟨?_, by rw [← av_univ, h3]⟩
    intro p hp
    obtain ⟨v, rfl⟩ := (mem_deck G p).1 hp
    have := h4 v (mem_univ v)
    rw [c1] at this
    exact this

/-- **Remark 6.10.** Within the class of unicyclic graphs, the vertex deck of the averaged
polynomial determines the averaged polynomial. -/
theorem deck_determines_avg {n : ℕ} (G H : SimpleGraph (Fin (n + 1))) (hG : Unicyclic G)
    (hH : Unicyclic H) (h : deck G = deck H) : avg G = avg H := by
  have hder : derivative (avg G) = derivative (avg H) := by rw [← deck_sum, ← deck_sum, h]
  have h0 : (avg G).coeff 0 = (avg H).coeff 0 := by
    rcases Nat.even_or_odd' (n + 1) with ⟨k, hk | hk⟩
    · obtain ⟨g1, g2⟩ := even_cases G hG hk
      obtain ⟨k1, k2⟩ := even_cases H hH hk
      rcases g2 with ⟨⟨p, hp, hpc⟩, hlt⟩ | ⟨g3, g4⟩ <;>
        rcases k2 with ⟨⟨q, hq, hqc⟩, hlt'⟩ | ⟨k3, k4⟩
      · have a := g1 q (h ▸ hq)
        have b := k1 p (h ▸ hp)
        linarith
      · have := k3 p (h ▸ hp); linarith
      · have := g3 q (h ▸ hq); linarith
      · rw [g4, k4]
    · rw [avg_odd G ⟨k, hk⟩, avg_odd H ⟨k, hk⟩]
  ext j
  cases j with
  | zero => exact h0
  | succ j =>
    have := congrArg (fun p => p.coeff j) hder
    simp only [coeff_derivative] at this
    exact mul_right_cancel₀ (by positivity) this

/-! ### Remark 6.7 -/

lemma eval_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (pencil M).det.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) + M).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [pencil, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, coe_evalRingHom, eval_add, eval_C]
  split <;> simp

lemma sum4' : ∑ σ : Perm (Fin 4), (1 + Bz (cycleGraph 4) σ).det = 152 := by decide +kernel

lemma avg4_zero : (avg (cycleGraph 4)).eval 0 = 4 / 3 := by
  rw [← coeff_zero_eq_eval_zero, avg_coeff_zero]
  simp_rw [B_eq_Bz]
  have : ∑ σ : Perm (Fin 4), (((Bz (cycleGraph 4) σ).det : ℤ) : ℝ) = 32 := by exact_mod_cast sum4
  rw [this]; norm_num [Nat.factorial]

lemma avg4_one : (avg (cycleGraph 4)).eval 1 = 19 / 3 := by
  have key : ∀ σ : Perm (Fin 4), (pencil (B (cycleGraph 4) σ)).det.eval 1 =
      ((1 + Bz (cycleGraph 4) σ).det : ℤ) := by
    intro σ
    rw [eval_det, show (((1 + Bz (cycleGraph 4) σ).det : ℤ) : ℝ) =
      (Int.castRingHom ℝ) (1 + Bz (cycleGraph 4) σ).det from rfl, RingHom.map_det]
    congr 1
    ext i j
    simp only [B, Bz, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, one_smul]
    by_cases h : (cycleGraph 4).Adj i j <;> by_cases h2 : σ i < σ j <;> by_cases h3 : i = j <;>
      simp [h, h2, h3, Matrix.one_apply]
  have : ∑ σ : Perm (Fin 4), (((1 + Bz (cycleGraph 4) σ).det : ℤ) : ℝ) = 152 := by
    exact_mod_cast sum4'
  rw [avg, eval_mul, eval_C, eval_finsetSum]
  simp_rw [key]
  rw [this]; norm_num [Nat.factorial]

/-- Rotation of the 4-cycle. -/
def rot : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by intro a b; revert a b; decide

/-- **Remark 6.7.** For the 4-cycle, no real skew-symmetric matrix that is supported on the edges
and preserved by the automorphisms, up to the signs of its entries, has the averaged polynomial as
its determinant `det (x I + M)`. -/
theorem no_canonical_matrix : ¬ ∃ M : Matrix (Fin 4) (Fin 4) ℝ, M.transpose = -M ∧
    (∀ i j, ¬ (cycleGraph 4).Adj i j → M i j = 0) ∧
    (∀ φ : cycleGraph 4 ≃g cycleGraph 4, ∀ i j, |M (φ i) (φ j)| = |M i j|) ∧
    (pencil M).det = avg (cycleGraph 4) := by
  rintro ⟨M, hsk, hsupp, hsym, hdet⟩
  have sk : ∀ i j, M j i = - M i j := fun i j => congrFun (congrFun hsk i) j
  have r : ∀ i j : Fin 4, M (i + 1) (j + 1) ^ 2 = M i j ^ 2 := by
    intro i j
    have := hsym rot i j
    rw [← sq_abs, ← sq_abs (M i j)]
    exact congrArg (· ^ 2) this
  have r1 : M 1 2 ^ 2 = M 0 1 ^ 2 := r 0 1
  have r2 : M 2 3 ^ 2 = M 1 2 ^ 2 := r 1 2
  have r3 : M 3 0 ^ 2 = M 2 3 ^ 2 := r 2 3
  have d : ∀ i, M i i = 0 := fun i => by have := sk i i; linarith
  have z02 : M 0 2 = 0 := hsupp 0 2 (by decide)
  have z13 : M 1 3 = 0 := hsupp 1 3 (by decide)
  have z20 : M 2 0 = 0 := hsupp 2 0 (by decide)
  have z31 : M 3 1 = 0 := hsupp 3 1 (by decide)
  have D : ∀ t : ℝ, (t • (1 : Matrix (Fin 4) (Fin 4) ℝ) + M).det =
      t ^ 4 + (M 0 1 ^ 2 + M 1 2 ^ 2 + M 2 3 ^ 2 + M 3 0 ^ 2) * t ^ 2 +
        (M 0 1 * M 2 3 - M 1 2 * M 3 0) ^ 2 := by
    intro t
    have e : t • (1 : Matrix (Fin 4) (Fin 4) ℝ) + M =
        !![t, M 0 1, 0, -M 3 0; -M 0 1, t, M 1 2, 0; 0, -M 1 2, t, M 2 3; M 3 0, 0, -M 2 3, t] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.one_apply, d, z02, z13, z20, z31, sk 0 1, sk 1 2, sk 2 3, sk 3 0]
    rw [e]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have h0 := congrArg (eval 0) hdet
  have h1 := congrArg (eval 1) hdet
  rw [eval_det, D, avg4_zero] at h0
  rw [eval_det, D, avg4_one] at h1
  have ha : M 0 1 ^ 2 = 1 := by nlinarith
  have hb : M 1 2 ^ 2 = 1 := by linarith
  have hc : M 2 3 ^ 2 = 1 := by linarith
  have he : M 3 0 ^ 2 = 1 := by linarith
  have hp : (M 0 1 * M 2 3) ^ 2 = 1 := by rw [mul_pow, ha, hc]; norm_num
  have hq : (M 1 2 * M 3 0) ^ 2 = 1 := by rw [mul_pow, hb, he]; norm_num
  rcases sq_eq_one_iff.1 hp with h | h <;>
    rcases sq_eq_one_iff.1 hq with h' | h' <;>
    rw [h, h'] at h0 <;> norm_num at h0

/-! ### Nonsingular skew-symmetric matrices and perfect matchings -/

/-- If a skew-symmetric matrix is nonsingular, its index set splits into pairs `u, v` with
`M u v ≠ 0`. -/
lemma exists_perfect : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ),
    Fintype.card ι = n → (∀ i j, M j i = - M i j) → M.det ≠ 0 →
    ∃ (k : ℕ) (g : Fin 2 × Fin k → ι), Function.Bijective g ∧ ∀ a, M (g (0, a)) (g (1, a)) ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ _ M hn hsk hdet
  rcases isEmpty_or_nonempty ι with he | ⟨⟨u⟩⟩
  · exact ⟨0, fun x => x.2.elim0, ⟨fun x => x.2.elim0, fun x => he.elim x⟩, fun a => a.elim0⟩
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  set N := M⁻¹ with hNdef
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hu
  have hNM : N * M = 1 := Matrix.nonsing_inv_mul M hu
  have hNsk : ∀ i j, N j i = - N i j := by
    have h1 : (-N.transpose) * M = 1 := by
      have h2 : M = - M.transpose := by ext i j; simp [hsk j i]
      calc (-N.transpose) * M = (-N.transpose) * (- M.transpose) := by rw [← h2]
        _ = (M * N).transpose := by rw [Matrix.transpose_mul]; simp
        _ = 1 := by rw [hMN]; simp
    have h3 : N = -N.transpose := Matrix.inv_eq_left_inv h1
    intro i j
    have := congrFun (congrFun h3 j) i
    simpa using this
  obtain ⟨v, hMv, hNv⟩ : ∃ v, M u v ≠ 0 ∧ N v u ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := congrFun (congrFun hMN u) u
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero] at h1
    · norm_num at h1
    · intro v _
      by_cases h : M u v = 0
      · simp [h]
      · simp [hc v h]
  have huv : v ≠ u := by
    rintro rfl
    have := hsk v v
    exact hMv (by linarith)
  have hNd : ∀ i, N i i = 0 := fun i => by have := hNsk i i; linarith
  let κ := {x : ι // x ≠ u ∧ x ≠ v}
  let D : Matrix κ κ ℝ := M.submatrix Subtype.val Subtype.val
  have hD : D.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hDw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let W : ι → ℝ := fun x => if h : x ≠ u ∧ x ≠ v then w ⟨x, h⟩ else 0
    have hsum : ∀ i, (M.mulVec W) i = ∑ x : κ, M i x * w x := by
      intro i
      calc (M.mulVec W) i = ∑ x, M i x * W x := rfl
        _ = ∑ x ∈ univ.filter (fun x => x ≠ u ∧ x ≠ v), M i x * W x := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
          have : ¬(x ≠ u ∧ x ≠ v) := fun h => hx (by simp [h])
          simp only [W]; rw [dif_neg this, mul_zero]
        _ = ∑ x : κ, M i x.1 * W x.1 := Finset.sum_subtype _ (by simp) _
        _ = _ := Finset.sum_congr rfl fun x _ => by simp only [W]; rw [dif_pos x.2]
    set y := M.mulVec W with hy
    have hy0 : ∀ x, x ≠ u ∧ x ≠ v → y x = 0 := by
      intro x hx
      rw [hsum]
      exact congrFun hDw ⟨x, hx⟩
    have hWy : ∀ x, W x = N x u * y u + N x v * y v := by
      intro x
      have h1 : W = N.mulVec y := by
        rw [hy, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
      rw [congrFun h1 x]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ {u, v}), Finset.sum_pair huv.symm]
      intro z _ hz
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      rw [hy0 z hz, mul_zero]
    have hWu : W u = 0 := by simp [W]
    have hWv : W v = 0 := by simp [W]
    have e1 := hWy u
    have e2 := hWy v
    rw [hWu, hNd, zero_mul, zero_add, hNsk v u] at e1
    rw [hWv, hNd, zero_mul, add_zero] at e2
    have hyu : y u = 0 := by
      rcases mul_eq_zero.1 e2.symm with h | h
      · exact absurd h hNv
      · exact h
    have hyv : y v = 0 := by
      rcases mul_eq_zero.1 e1.symm with h | h
      · exact absurd (neg_eq_zero.1 h) hNv
      · exact h
    apply hw
    funext x
    have := hWy x.1
    rw [hyu, hyv, mul_zero, mul_zero, add_zero] at this
    simp only [W] at this
    rw [dif_pos x.2] at this
    exact this
  have hcard : Fintype.card κ < n := by
    rw [← hn]
    exact Fintype.card_subtype_lt (x := u) (by simp)
  obtain ⟨k, g, hg, hgM⟩ := ih _ hcard κ D rfl (fun i j => hsk _ _) hD
  refine ⟨k + 1, fun x => Fin.cases (if x.1 = 0 then u else v) (fun a => (g (x.1, a)).1) x.2,
    ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact absurd h huv | exact absurd h huv.symm
      | succ j =>
        exfalso
        have := (g (b, j)).2
        simp only [Fin.cases_zero, Fin.cases_succ] at h
        rw [← h] at this
        split_ifs at this <;> simp at this
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exfalso
        have := (g (a, i)).2
        simp only [Fin.cases_zero, Fin.cases_succ] at h
        rw [h] at this
        split_ifs at this <;> simp at this
      | succ j =>
        simp only [Fin.cases_succ] at h
        have := hg.1 (Subtype.ext h)
        simp only [Prod.mk.injEq] at this ⊢
        exact ⟨this.1, by rw [this.2]⟩
  · intro x
    by_cases h1 : x = u
    · exact ⟨(0, 0), by simp [h1]⟩
    by_cases h2 : x = v
    · exact ⟨(1, 0), by simp [h2]⟩
    obtain ⟨⟨a, i⟩, hi⟩ := hg.2 ⟨x, h1, h2⟩
    exact ⟨(a, i.succ), by simp [hi]⟩
  · intro a
    induction a using Fin.cases with
    | zero => simpa using hMv
    | succ a => exact hgM a

lemma exists_sub {V : Type*} (G : SimpleGraph V) : ∀ (m : ℕ) (S : Finset V),
    (av G S).coeff m ≠ 0 → ∃ T ⊆ S, T.card + m = S.card ∧ c0 G T ≠ 0 := by
  intro m
  induction m with
  | zero => exact fun S hS => ⟨S, subset_rfl, rfl, hS⟩
  | succ m ih =>
    intro S hS
    have h1 : (derivative (av G S)).coeff m ≠ 0 := by
      rw [coeff_derivative]
      exact mul_ne_zero hS (by positivity)
    rw [derivative_av, Polynomial.finsetSum_coeff] at h1
    obtain ⟨v, hv, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨T, hT, hc, h0⟩ := ih _ hv0
    refine ⟨T, hT.trans (erase_subset _ _), ?_, h0⟩
    have := card_erase_add_one hv
    omega

/-- If the coefficient of `x ^ m` in the averaged polynomial is not zero, then `G` has a matching
that misses exactly `m` vertices. -/
lemma exists_matching {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (h : (avg G).coeff m ≠ 0) :
    ∃ (k : ℕ) (g : Fin 2 × Fin k → Fin n), 2 * k + m = n ∧ Function.Injective g ∧
      ∀ a, G.Adj (g (0, a)) (g (1, a)) := by
  rw [← av_univ] at h
  obtain ⟨T, -, hc, h0⟩ := exists_sub G m _ h
  rw [c0, av, avg_coeff_zero] at h0
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h0)
  set K := G.comap fun i => ((T.equivFin.symm i : T) : Fin n) with hK
  obtain ⟨k, g, hg, hgB⟩ := exists_perfect _ (Fin T.card) (B K σ) rfl
    (fun i j => congrFun (congrFun (B_skew K σ) i) j) hσ
  refine ⟨k, fun x => ((T.equivFin.symm (g x) : T) : Fin n), ?_, ?_, fun a => ?_⟩
  · have := Fintype.card_of_bijective hg
    simp at this hc
    omega
  · exact (Subtype.val_injective.comp T.equivFin.symm.injective).comp hg.1
  · by_contra hna
    apply hgB a
    have : ¬ K.Adj (g (0, a)) (g (1, a)) := hna
    simp [B, this]

/-! ### The averaged polynomial as a determinant -/

/-- The averaged polynomial at `w₁ = z`, `w₂ = -1`, straight from the definition: the average of
`det (z I + i B)` over all labellings. -/
def avgNeg {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℂ) : ℂ :=
  ((n.factorial : ℂ))⁻¹ * ∑ σ : Perm (Fin n),
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (B G σ).map Complex.ofReal).det

lemma aeval_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w : ℂ) :
    aeval w (pencil M).det = (w • (1 : Matrix (Fin n) (Fin n) ℂ) + M.map Complex.ofReal).det := by
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [pencil, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

lemma avgNeg_eq {n : ℕ} (G : SimpleGraph (Fin n)) (z : ℂ) :
    avgNeg G z = Complex.I ^ n * aeval (-Complex.I * z) (avg G) := by
  have h : ∀ σ : Perm (Fin n),
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (B G σ).map Complex.ofReal).det =
      Complex.I ^ n * aeval (-Complex.I * z) (pencil (B G σ)).det := by
    intro σ
    rw [aeval_det]
    have hs := Matrix.det_smul ((-Complex.I * z) • (1 : Matrix (Fin n) (Fin n) ℂ) +
      (B G σ).map Complex.ofReal) Complex.I
    rw [Fintype.card_fin] at hs
    rw [← hs]
    congr 1
    rw [smul_add, smul_smul]
    congr 2
    rw [← mul_assoc, mul_neg, Complex.I_mul_I]; simp
  simp only [avgNeg, avg, h, map_mul, map_sum, aeval_C, ← Finset.mul_sum]
  simp
  ring

/-- A real polynomial whose complex roots are all purely imaginary is a product of a power of `x`
and factors `x² + μ²`. -/
lemma imag_factor : ∀ (n : ℕ) (p : ℝ[X]), p.Monic → p.natDegree = n →
    (∀ z : ℂ, aeval z p = 0 → z.re = 0) →
    ∃ (m r : ℕ) (μ : Fin r → ℝ), (∀ j, μ j ≠ 0) ∧ p = X ^ m * ∏ j, (X ^ 2 + C (μ j ^ 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp hn hz
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine ⟨0, 0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    rw [hp.natDegree_eq_zero.1 (hn.trans h0)]; simp
  have hdeg : p.degree ≠ 0 := by
    rw [degree_eq_natDegree hp.ne_zero, hn]; exact_mod_cast hpos.ne'
  obtain ⟨z, hz0⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p hdeg
  have hre := hz z hz0
  by_cases him : z.im = 0
  · -- the root 0
    have hzz : z = 0 := Complex.ext hre him
    have h1 : X ∣ p := by
      rw [X_dvd_iff]
      rw [hzz, ← coeff_zero_eq_aeval_zero'] at hz0
      exact Complex.ofReal_eq_zero.1 hz0
    obtain ⟨q, rfl⟩ := h1
    have hq : q.Monic := monic_X.of_mul_monic_left hp
    have hqn : q.natDegree + 1 = n := by
      rw [← hn, natDegree_X_mul hq.ne_zero]
    obtain ⟨m, r, μ, hμ, hqe⟩ := ih _ (by omega) q hq rfl (fun w hw => hz w (by simp [hw]))
    exact ⟨m + 1, r, μ, hμ, by rw [hqe]; ring⟩
  · have hI : aeval z (X ^ 2 + C (z.im ^ 2) : ℝ[X]) = 0 := by
      have : z = z.im * Complex.I := Complex.ext (by simp [hre]) (by simp)
      simp only [map_add, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      rw [this]; simp [mul_pow]
    have hqm : (X ^ 2 + C (z.im ^ 2) : ℝ[X]).Monic := monic_X_pow_add_C _ (by norm_num)
    have hqd : (X ^ 2 + C (z.im ^ 2) : ℝ[X]).natDegree = 2 := natDegree_X_pow_add_C
    have h1 : (X ^ 2 + C (z.im ^ 2) : ℝ[X]) ∣ p := by
      rw [← modByMonic_eq_zero_iff_dvd hqm]
      set t := p %ₘ (X ^ 2 + C (z.im ^ 2) : ℝ[X]) with ht
      have h2 : aeval z t = 0 := by
        rw [ht, aeval_modByMonic_eq_self_of_root hI, hz0]
      have h3 : t.natDegree ≤ 1 := by
        have := natDegree_modByMonic_lt p hqm (by intro h; rw [h] at hqd; simp at hqd)
        rw [hqd] at this
        exact Nat.le_of_lt_succ this
      obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one h3
      rw [hab] at h2 ⊢
      simp only [map_add, map_mul, aeval_X, aeval_C, Complex.coe_algebraMap] at h2
      have h4 := congrArg Complex.im h2
      have h5 := congrArg Complex.re h2
      simp [hre] at h4 h5
      have ha : a = 0 := h4.resolve_right him
      rw [ha, h5]; simp
    obtain ⟨q, rfl⟩ := h1
    have hq : q.Monic := hqm.of_mul_monic_left hp
    have hqn : 2 + q.natDegree = n := by
      rw [← hn, hqm.natDegree_mul hq, hqd]
    obtain ⟨m, r, μ, hμ, hqe⟩ := ih _ (by omega) q hq rfl
      (fun w hw => hz w (by rw [map_mul, hw, mul_zero]))
    refine ⟨m, r + 1, Fin.cons z.im μ, fun j => ?_, ?_⟩
    · induction j using Fin.cases with
      | zero => simpa using him
      | succ j => simpa using hμ j
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      conv_lhs => rw [hqe]
      ring

lemma avg_monic {n : ℕ} (G : SimpleGraph (Fin n)) : (avg G).Monic ∧ (avg G).natDegree = n := by
  have h : ∀ M : Matrix (Fin n) (Fin n) ℝ, (pencil M).det.Monic ∧ (pencil M).det.natDegree = n := by
    intro M
    have : (pencil M).det = (-M).charpoly := by
      rw [Matrix.charpoly]
      congr 1
      ext1 i j
      simp [pencil, Matrix.charmatrix_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [this]
    exact ⟨Matrix.charpoly_monic _, by simp [Matrix.charpoly_natDegree_eq_dim]⟩
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have h1 : (avg G).coeff n = 1 := by
    rw [avg, coeff_C_mul, Polynomial.finsetSum_coeff]
    rw [Finset.sum_congr rfl fun σ _ => (show _ = (1 : ℝ) by
      have := (h (B G σ)).1.coeff_natDegree
      rwa [(h (B G σ)).2] at this)]
    simp [Fintype.card_perm, hf]
  have h2 : (avg G).natDegree ≤ n := by
    rw [avg]
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_)
    exact (h _).2.le
  have h3 : (avg G).natDegree = n := le_antisymm h2 (le_natDegree_of_ne_zero (by rw [h1]; simp))
  exact ⟨by rw [Monic, leadingCoeff, h3, h1], h3⟩

/-- Pairs `g (0, a), g (1, a)` with numbers `μ a` give a skew-symmetric matrix supported on the
pairs, and its determinant is `x ^ m * ∏ (x² + μ²)`. -/
lemma pair_matrix {n r : ℕ} (g : Fin 2 × Fin r → Fin n) (hg : Function.Injective g)
    (μ : Fin r → ℝ) : ∃ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M ∧
      (∀ i j, M i j ≠ 0 → ∃ a, (i = g (0, a) ∧ j = g (1, a)) ∨ (i = g (1, a) ∧ j = g (0, a))) ∧
      (pencil M).det = (∏ a, (X ^ 2 + C (μ a ^ 2))) * X ^ (n - 2 * r) := by
  let e : (Fin 2 × Fin r) ⊕ {x // x ∉ Set.range g} ≃ Fin n :=
    ((Equiv.ofInjective g hg).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range g))
  have he : ∀ x, e (Sum.inl x) = g x := fun x => rfl
  let K : Fin r → Matrix (Fin 2) (Fin 2) ℝ := fun a => !![0, μ a; -μ a, 0]
  let N : Matrix ((Fin 2 × Fin r) ⊕ {x // x ∉ Set.range g})
      ((Fin 2 × Fin r) ⊕ {x // x ∉ Set.range g}) ℝ :=
    Matrix.fromBlocks (Matrix.blockDiagonal K) 0 0 0
  refine ⟨N.submatrix e.symm e.symm, ?_, ?_, ?_⟩
  · have : N.transpose = -N := by
      ext x y
      rcases x with ⟨a, i⟩ | x <;> rcases y with ⟨b, j⟩ | y <;>
        simp [N, Matrix.blockDiagonal_apply]
      by_cases h : i = j
      · subst h; fin_cases a <;> fin_cases b <;> simp [K]
      · simp [h, Ne.symm h]
    rw [Matrix.transpose_submatrix, this]; rfl
  · intro i j hij
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply] at hij
    rcases x with ⟨a, i⟩ | x <;> rcases y with ⟨b, j⟩ | y <;>
      simp [N, Matrix.blockDiagonal_apply] at hij
    obtain ⟨rfl, hij⟩ := hij
    refine ⟨i, ?_⟩
    fin_cases a <;> fin_cases b <;> simp [K, he] at hij ⊢
  · have h1 : pencil (N.submatrix e.symm e.symm) =
        ((Matrix.fromBlocks (Matrix.blockDiagonal fun a => !![X, C (μ a); -C (μ a), X]) 0 0
          ((X : ℝ[X]) • 1) : Matrix _ _ ℝ[X])).submatrix e.symm e.symm := by
      ext1 i j
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨y, rfl⟩ := e.surjective j
      simp only [pencil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply, e.injective.eq_iff]
      rcases x with ⟨a, i⟩ | x <;> rcases y with ⟨b, j⟩ | y <;>
        simp [N, Matrix.blockDiagonal_apply, Matrix.one_apply]
      by_cases h : i = j
      · subst h; fin_cases a <;> fin_cases b <;> simp [K]
      · simp [h]
    rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [Matrix.det_fin_two_of, C_pow]; ring
    · have hc : Fintype.card {x // x ∉ Set.range g} = n - 2 * r := by
        have := Fintype.card_congr e
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
        omega
      rw [Matrix.det_smul, Matrix.det_one, mul_one, hc]

/-- **Proposition 2 of the note.** The averaged polynomial of `G` is `det (w₁ I + s M)` for some real
skew-symmetric matrix `M` supported on the edges of `G` exactly when `Ā(G; x, -1)` has only real
roots. -/
theorem realRooted_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ z : ℂ, avgNeg G z = 0 → z.im = 0) ↔
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M ∧ (∀ i j, ¬ G.Adj i j → M i j = 0) ∧
      (pencil M).det = avg G := by
  have hiff : (∀ z : ℂ, avgNeg G z = 0 → z.im = 0) ↔ ∀ w : ℂ, aeval w (avg G) = 0 → w.re = 0 := by
    constructor
    · intro h w hw
      have := h (Complex.I * w) (by
        rw [avgNeg_eq, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, hw, mul_zero])
      simpa using this
    · intro h z hz
      rw [avgNeg_eq] at hz
      have := h _ ((mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ Complex.I_ne_zero))
      simpa using this
  rw [hiff]
  constructor
  · intro h
    obtain ⟨m, r, μ, hμ, hp⟩ := imag_factor n (avg G) (avg_monic G).1 (avg_monic G).2 h
    have hc : (avg G).coeff m ≠ 0 := by
      rw [hp, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
      simpa using hμ j
    obtain ⟨k, g, hk, hg, hadj⟩ := exists_matching G m hc
    have hd : m + 2 * r = n := by
      have h1 := (avg_monic G).2
      have h2 : (∏ j, (X ^ 2 + C (μ j ^ 2)) : ℝ[X]).Monic :=
        monic_prod_of_monic _ _ fun j _ => monic_X_pow_add_C _ (by norm_num)
      rw [hp, (monic_X_pow m).natDegree_mul h2, natDegree_X_pow,
        natDegree_prod_of_monic _ _ fun j _ => monic_X_pow_add_C _ (by norm_num)] at h1
      simp only [natDegree_X_pow_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at h1
      omega
    obtain rfl : k = r := by omega
    obtain ⟨M, hM1, hM2, hM3⟩ := pair_matrix g hg μ
    refine ⟨M, hM1, fun i j hij => ?_, ?_⟩
    · by_contra h0
      obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hM2 i j h0
      · exact hij (hadj a)
      · exact hij (hadj a).symm
    · rw [hM3, hp, show n - 2 * k = m by omega, mul_comm]
  · rintro ⟨M, hsk, -, hdet⟩ w hw
    rw [← hdet, aeval_det] at hw
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hw
    have sk : ∀ i j, M j i = - M i j := fun i j => congrFun (congrFun hsk i) j
    have hq : ∀ x : Fin n → ℝ, ∑ i, x i * ∑ j, M i j * x j = 0 := by
      intro x
      have h1 : ∑ i, x i * ∑ j, M i j * x j = - ∑ i, x i * ∑ j, M i j * x j := by
        simp_rw [Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sk i j]; ring
      linarith
    have hrow : ∀ i, w * v i + ∑ j, (M i j : ℂ) * v j = 0 := by
      intro i
      have := congrFun hv0 i
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
      simpa [Matrix.mulVec, dotProduct] using this
    have hR : ∀ i, (w.re * (v i).re - w.im * (v i).im) + ∑ j, M i j * (v j).re = 0 := by
      intro i
      have := congrArg Complex.re (hrow i)
      simpa using this
    have hI : ∀ i, (w.re * (v i).im + w.im * (v i).re) + ∑ j, M i j * (v j).im = 0 := by
      intro i
      have := congrArg Complex.im (hrow i)
      simpa using this
    have key : w.re * ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) = 0 := by
      have h1 := hq fun i => (v i).re
      have h2 := hq fun i => (v i).im
      have h3 : ∑ i, ((v i).re * ((w.re * (v i).re - w.im * (v i).im) + ∑ j, M i j * (v j).re) +
          (v i).im * ((w.re * (v i).im + w.im * (v i).re) + ∑ j, M i j * (v j).im)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hR, hI]; ring
      calc _ = ∑ i, ((v i).re * ((w.re * (v i).re - w.im * (v i).im) + ∑ j, M i j * (v j).re) +
          (v i).im * ((w.re * (v i).im + w.im * (v i).re) + ∑ j, M i j * (v j).im)) -
          ∑ i, (v i).re * ∑ j, M i j * (v j).re - ∑ i, (v i).im * ∑ j, M i j * (v j).im := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [h1, h2, h3]; ring
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exfalso
      apply hv
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h i (mem_univ i)
      exact Complex.ext (by simp; nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im])
        (by simp; nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im])

/-! ### Even cycles: no canonical matrix -/

/-- The second coefficient of `det (x I + M)` for skew-symmetric `M`. -/
lemma coeff_second : ∀ (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ),
    (∀ i j, M j i = - M i j) → 2 * (pencil M).det.coeff n = ∑ i, ∑ j, M i j ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro M sk
    have d : ∀ i, M i i = 0 := fun i => by have := sk i i; linarith
    rw [coeff_zero_det, Matrix.det_fin_two]
    change _ = ∑ i : Fin 2, ∑ j : Fin 2, M i j ^ 2
    simp only [Fin.sum_univ_two]
    rw [show M 0 0 = 0 from d 0, show M 1 1 = 0 from d 1, show M 1 0 = - M 0 1 from sk 0 1]
    ring
  | succ n ih =>
    intro M sk
    have d : ∀ i, M i i = 0 := fun i => by have := sk i i; linarith
    have h1 : (derivative (pencil M).det).coeff n =
        ∑ v : Fin (n + 3), (pencil (M.submatrix v.succAbove v.succAbove)).det.coeff n := by
      rw [derivative_det, Polynomial.finsetSum_coeff]
    rw [coeff_derivative] at h1
    have h2 : ∀ v : Fin (n + 3), 2 * (pencil (M.submatrix v.succAbove v.succAbove)).det.coeff n =
        (∑ i, ∑ j, M i j ^ 2) - 2 * ∑ j, M v j ^ 2 := by
      intro v
      rw [ih (M.submatrix v.succAbove v.succAbove) fun i j => sk _ _]
      have e1 : ∀ f : Fin (n + 3) → ℝ, ∑ i : Fin (n + 2), f (v.succAbove i) = (∑ i, f i) - f v :=
        fun f => by rw [Fin.sum_univ_succAbove f v]; ring
      simp only [Matrix.submatrix_apply]
      rw [Finset.sum_congr rfl fun i _ => e1 fun j : Fin (n + 3) => M (v.succAbove i) j ^ 2]
      rw [e1 fun i : Fin (n + 3) => (∑ j, M i j ^ 2) - M i v ^ 2, Finset.sum_sub_distrib, d v]
      rw [Finset.sum_congr rfl fun i _ => (show M i v ^ 2 = M v i ^ 2 by rw [sk v i]; ring)]
      ring
    have h3 : 2 * ((pencil M).det.coeff (n + 1) * ((n : ℝ) + 1)) =
        ((n : ℝ) + 1) * ∑ i, ∑ j, M i j ^ 2 := by
      rw [h1, Finset.mul_sum, Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ h4
    linarith

/-- Skew-symmetric, supported on the cycle, with entries `1` or `-1` on the edges. -/
structure Unit' {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : Prop where
  sk : ∀ i j, M j i = - M i j
  supp : ∀ i j, ¬ (cycleGraph (m + 2)).Adj i j → M i j = 0
  one : ∀ i, M i (i + 1) ^ 2 = 1

/-- The product of the entries going once around the cycle. -/
def around {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) : ℝ := ∏ i, M i (i + 1)

lemma up_ne_down {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 2)) : i + 1 ≠ i - 1 := by
  intro h
  have h2 : (2 : ℕ) • (1 : Fin (m + 2)) = 0 := by
    rw [two_nsmul]
    have := congrArg (fun x => x - i + 1) h
    simpa [add_comm, add_sub_cancel_left, sub_eq_add_neg, add_assoc, add_left_comm] using this
  have h3 := congrArg Fin.val h2
  have h4 : ((⟨2, by omega⟩ : Fin (m + 2))) = 2 • (1 : Fin (m + 2)) := fin_nsmul_one ⟨2, by omega⟩
  rw [← h4] at h3
  simp at h3

lemma Unit'.zero {m : ℕ} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (h : Unit' M)
    {i j : Fin (m + 2)} (h1 : j ≠ i + 1) (h2 : j ≠ i - 1) : M i j = 0 := by
  apply h.supp
  intro e
  rcases cycleGraph_adj.1 e with e | e
  · exact h2 (by rw [← e]; abel)
  · exact h1 (by rw [← e]; abel)

lemma Unit'.row {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (h : Unit' M)
    (w : Fin (m + 2) → ℝ) (i : Fin (m + 2)) :
    (M.mulVec w) i = M i (i + 1) * w (i + 1) - M (i - 1) i * w (i - 1) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ {i + 1, i - 1}), Finset.sum_pair (up_ne_down hm i),
    h.sk (i - 1) i]
  · ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [h.zero hj.1 hj.2, zero_mul]

/-- A function on the cycle with prescribed ratios `c i = d (i + 1) / d i`. -/
lemma exists_gauge {m : ℕ} (c : Fin (m + 2) → ℝ) (h1 : ∀ i, c i ^ 2 = 1) (h : ∏ i, c i = 1) :
    ∃ d : Fin (m + 2) → ℝ, (∀ i, d i ^ 2 = 1) ∧ ∀ i, d (i + 1) = d i * c i := by
  let D : ℕ → ℝ := fun t => ∏ s ∈ Finset.range t, c (s • 1)
  have hD : ∀ t, D t ^ 2 = 1 := fun t => by
    simp only [D]; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun s _ => h1 _
  refine ⟨fun i => D i.val, fun i => hD _, fun i => ?_⟩
  have hs : D i.val * c i = D (i.val + 1) := by
    simp only [D]; rw [Finset.prod_range_succ, ← fin_nsmul_one]
  rw [hs]
  by_cases hi : i.val = m + 1
  · have e : i + 1 = 0 := by
      have := fin_period (m := m) 1
      rw [fin_nsmul_one i, hi, ← succ_nsmul]; exact this
    rw [e, hi]
    have : D (m + 2) = ∏ i : Fin (m + 2), c i := by
      simp only [D]; rw [Finset.prod_range]
      exact Finset.prod_congr rfl fun s _ => by rw [← fin_nsmul_one]
    simp only [Fin.val_zero]
    rw [this, h]; simp [D]
  · have : (i + 1).val = i.val + 1 := by
      have := i.isLt
      rw [Fin.val_add_one_of_lt]
      rw [Fin.lt_def, Fin.val_last]; omega
    show D (i + 1).val = _
    rw [this]

lemma Unit'.around_sq {m : ℕ} {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (h : Unit' M) :
    around M = 1 ∨ around M = -1 := by
  rw [← sq_eq_one_iff, around, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => h.one i

/-- If the product around the cycle is `1`, the matrix is singular. -/
lemma Unit'.det_pos {m : ℕ} (hm : 1 ≤ m) {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ} (h : Unit' M)
    (ha : around M = 1) : M.det = 0 := by
  obtain ⟨d, hd1, hd⟩ := exists_gauge (fun i => M i (i + 1)) h.one ha
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨d, ?_, ?_⟩
  · intro h0
    have := hd1 0
    rw [h0] at this; simp at this
  · funext i
    rw [h.row hm]
    have e1 := hd i
    have e2 := hd (i - 1)
    simp only [sub_add_cancel] at e1 e2
    have h1 := h.one i
    have h2 : M (i - 1) i * d (i - 1) = d i := by rw [e2]; ring
    rw [h2, e1]
    simp only [Pi.zero_apply]
    linear_combination d i * h1

/-- The determinant depends only on the product around the cycle. -/
lemma Unit'.det_eq {m : ℕ} {M N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (h : Unit' M) (g : Unit' N) (ha : around M = around N) : M.det = N.det := by
  obtain ⟨d, hd1, hd⟩ := exists_gauge (fun i => M i (i + 1) * N i (i + 1))
    (fun i => by rw [mul_pow, h.one, g.one, one_mul]) (by
      rw [Finset.prod_mul_distrib]
      change around M * around N = 1
      rw [← ha]; rcases h.around_sq with e | e <;> rw [e] <;> norm_num)
  have up : ∀ i, N i (i + 1) = d i * M i (i + 1) * d (i + 1) := by
    intro i
    rw [hd i]
    linear_combination (-(N i (i + 1)) * M i (i + 1) ^ 2) * hd1 i - N i (i + 1) * h.one i
  have e : N = Matrix.diagonal d * M * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h1 : j = i + 1
    · subst h1; exact up i
    by_cases h2 : j = i - 1
    · have h3 : i = j + 1 := by rw [h2]; simp
      subst h3
      rw [g.sk j, h.sk j, up j]; ring
    · rw [h.zero h1 h2, g.zero h1 h2]; ring
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have : (∏ i, d i) * (∏ i, d i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by have := hd1 i; rwa [sq] at this
  linear_combination (-M.det) * this

/-- For even length, if the product around the cycle is `-1`, the matrix is nonsingular. -/
lemma Unit'.det_neg {m : ℕ} (hm : 1 ≤ m) (he : Even m) {M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (h : Unit' M) (ha : around M = -1) : M.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let a : ℕ → ℝ := fun s => M (s • 1) (s • 1 + 1)
  let D : ℕ → ℝ := fun t => ∏ s ∈ Finset.range t, a s
  let U : ℕ → ℝ := fun t => D t * w (t • 1)
  have ha1 : ∀ s, a s ^ 2 = 1 := fun s => h.one _
  have hstep : ∀ t, U (t + 2) = U t := by
    intro t
    have h1 := congrFun hMw ((t + 1) • 1)
    rw [h.row hm, Pi.zero_apply] at h1
    have e1 : (t + 1) • (1 : Fin (m + 2)) - 1 = t • 1 := by rw [succ_nsmul]; simp
    have e2 : (t + 1) • (1 : Fin (m + 2)) + 1 = (t + 2) • 1 := (succ_nsmul _ _).symm
    have e3 : a (t + 1) * w ((t + 2) • 1) = a t * w (t • 1) := by
      have h2 : M (t • 1) ((t + 1) • 1) = a t := by simp only [a]; rw [← succ_nsmul]
      have h3 : M ((t + 1) • 1) ((t + 2) • 1) = a (t + 1) := by simp only [a]; rw [← succ_nsmul]
      rw [e1, e2, h2, h3] at h1
      linarith
    simp only [U, D]
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    linear_combination (∏ s ∈ Finset.range t, a s) * a t * e3 +
      (∏ s ∈ Finset.range t, a s) * w (t • 1) * ha1 t
  have hper : ∀ t : ℕ, (t + (m + 2)) • (1 : Fin (m + 2)) = t • 1 := fun t => by
    rw [add_nsmul, fin_period, add_zero]
  have hDn : ∀ t, D (t + (m + 2)) = - D t := by
    intro t
    induction t with
    | zero =>
      have : D (m + 2) = around M := by
        simp only [D, around]; rw [Finset.prod_range]
        exact Finset.prod_congr rfl fun s _ => by simp only [a]; rw [← fin_nsmul_one]
      rw [zero_add, this, ha]; simp [D]
    | succ t ih =>
      have h1 : D (t + 1 + (m + 2)) = D (t + (m + 2)) * a (t + (m + 2)) := by
        rw [show t + 1 + (m + 2) = (t + (m + 2)) + 1 by ring]; exact Finset.prod_range_succ _ _
      have h2 : D (t + 1) = D t * a t := Finset.prod_range_succ _ _
      have h3 : a (t + (m + 2)) = a t := by
        simp only [a, hper]
      rw [h1, h2, h3, ih]; ring
  have hUn : ∀ t, U (t + (m + 2)) = - U t := by
    intro t; simp only [U]; rw [hDn, hper]; ring
  have hU2 : ∀ k t, U (t + 2 * k) = U t := by
    intro k
    induction k with
    | zero => intro t; rfl
    | succ k ih => intro t; rw [show t + 2 * (k + 1) = (t + 2 * k) + 2 by ring, hstep, ih]
  obtain ⟨k, hk⟩ := he
  apply hw
  funext i
  have h1 := hU2 (k + 1) i.val
  rw [show i.val + 2 * (k + 1) = i.val + (m + 2) by omega, hUn] at h1
  have h2 : U i.val = 0 := by linarith
  have h3 : D i.val ≠ 0 := by
    have : D i.val ^ 2 = 1 := by
      simp only [D]; rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun s _ => ha1 _
    intro h0; rw [h0] at this; norm_num at this
  have h4 := (mul_eq_zero.1 h2).resolve_left h3
  rw [← fin_nsmul_one] at h4
  exact h4

lemma adj_up {m : ℕ} (i : Fin (m + 2)) : (cycleGraph (m + 2)).Adj i (i + 1) :=
  cycleGraph_adj.2 (Or.inr (by abel))

lemma B_unit {m : ℕ} (σ : Perm (Fin (m + 2))) : Unit' (B (cycleGraph (m + 2)) σ) where
  sk i j := congrFun (congrFun (B_skew _ σ) i) j
  supp i j h := by simp [B, h]
  one i := by simp only [B, if_pos (adj_up i)]; split <;> norm_num

/-- Rotation of the cycle. -/
def rotn (m : ℕ) : cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by intro a b; simp [cycleGraph_adj]

/-- For the identity labelling only the closing edge goes down. -/
lemma around_id {m : ℕ} : around (B (cycleGraph (m + 2)) 1) = -1 := by
  have h : ∀ i : Fin (m + 2), B (cycleGraph (m + 2)) 1 i (i + 1) = if i = Fin.last _ then -1 else 1 := by
    intro i
    simp only [B, if_pos (adj_up i), Perm.one_apply]
    by_cases hi : i = Fin.last _
    · subst hi; simp
    · have : i < i + 1 := Fin.lt_add_one_iff.2 (Fin.lt_last_iff_ne_last.2 hi)
      simp [hi, this]
  simp only [around, h]
  simp

/-- Exchanging the labels `0` and `1` turns the first edge as well. -/
lemma around_swap {m : ℕ} (hm : 1 ≤ m) :
    around (B (cycleGraph (m + 2)) (Equiv.swap 0 1)) = 1 := by
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by simp
  have h : ∀ i : Fin (m + 2), B (cycleGraph (m + 2)) (Equiv.swap 0 1) i (i + 1) =
      (if i = Fin.last _ then -1 else 1) * (if i = 0 then -1 else 1) := by
    intro i
    simp only [B, if_pos (adj_up i)]
    have hl0 : (Fin.last (m + 1)) ≠ 0 := by simp [Fin.ext_iff]
    have hl1 : (Fin.last (m + 1)) ≠ 1 := by simp [Fin.ext_iff]; omega
    by_cases hi : i = Fin.last _
    · subst hi
      rw [Fin.last_add_one, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hl0 hl1]
      have : ¬ Fin.last (m + 1) < 1 := by simp [Fin.lt_def]
      simp [this, hl0]
    by_cases h0 : i = 0
    · subst h0
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Ne.symm hl0]
    have hv : (i + 1).val = i.val + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hi)
    have hi0 : i.val ≠ 0 := fun e => h0 (Fin.ext e)
    have hj0 : i + 1 ≠ 0 := by intro e; rw [e] at hv; simp at hv
    have hj1 : i + 1 ≠ 1 := by intro e; rw [e] at hv; simp at hv; exact h0 hv
    rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
    have : Equiv.swap 0 1 i < i + 1 := by
      by_cases h1 : i = 1
      · subst h1; rw [Equiv.swap_apply_right, Fin.lt_def, hv]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.lt_def, hv]; omega
    simp [this, hi, h0]
  simp only [around, h, Finset.prod_mul_distrib]
  simp

/-- **Remark 6.7 for all even cycles.** For even `n ≥ 4`, no real skew-symmetric matrix that is
supported on the edges of the cycle on `n` vertices and is preserved by its automorphisms, up to the
signs of the entries, has the averaged polynomial as its determinant `det (x I + M)`. -/
theorem no_canonical_matrix_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    ¬ ∃ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M ∧
      (∀ i j, ¬ (cycleGraph n).Adj i j → M i j = 0) ∧
      (∀ φ : cycleGraph n ≃g cycleGraph n, ∀ i j, |M (φ i) (φ j)| = |M i j|) ∧
      (pencil M).det = avg (cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm : 1 ≤ m := by omega
  have hme : Even m := by rw [Nat.even_iff] at he ⊢; omega
  rintro ⟨M, hsk, hsupp, hsym, hdet⟩
  have sk : ∀ i j, M j i = - M i j := fun i j => congrFun (congrFun hsk i) j
  have hf : ((m + 2).factorial : ℝ) ≠ 0 := by positivity
  -- all entries on edges have the same square `α`
  have hrot : ∀ i, M (i + 1) (i + 1 + 1) ^ 2 = M i (i + 1) ^ 2 := by
    intro i
    have := hsym (rotn m) i (i + 1)
    rw [← sq_abs, ← sq_abs (M i (i + 1))]
    exact congrArg (· ^ 2) this
  set α := M 0 1 ^ 2 with hα
  have hall : ∀ i, M i (i + 1) ^ 2 = α := by
    have h1 : ∀ t : ℕ, M (t • 1) (t • 1 + 1) ^ 2 = α := by
      intro t
      induction t with
      | zero => simp [hα]
      | succ t ih => rw [succ_nsmul, hrot, ih]
    intro i; have := h1 i.val; rwa [← fin_nsmul_one] at this
  have hsq : ∀ i j, M i j ^ 2 = α * (if (cycleGraph (m + 2)).Adj i j then 1 else 0) := by
    intro i j
    split
    · next h =>
      rw [mul_one]
      rcases cycleGraph_adj.1 h with e | e
      · have : i = j + 1 := by rw [← e]; abel
        subst this; rw [sk j, neg_sq]; exact hall j
      · have : j = i + 1 := by rw [← e]; abel
        subst this; exact hall i
    · next h => rw [hsupp i j h]; simp
  -- comparing the second coefficients gives `α = 1`
  set E : ℝ := ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
    (if (cycleGraph (m + 2)).Adj i j then (1 : ℝ) else 0) with hE
  have hEpos : 0 < E := by
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => by split <;> norm_num)
      ⟨0, mem_univ _, Finset.sum_pos' (fun j _ => by split <;> norm_num)
        ⟨0 + 1, mem_univ _, by rw [if_pos (adj_up 0)]; norm_num⟩⟩
  have hc1 : 2 * (pencil M).det.coeff m = α * E := by
    rw [coeff_second m M sk, hE, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hsq i j
  have hc2 : 2 * (avg (cycleGraph (m + 2))).coeff m = E := by
    have h1 : ∀ σ : Perm (Fin (m + 2)), (pencil (B (cycleGraph (m + 2)) σ)).det.coeff m = E / 2 := by
      intro σ
      have h2 : 2 * (pencil (B (cycleGraph (m + 2)) σ)).det.coeff m = E := by
        rw [coeff_second m _ (B_unit σ).sk]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        unfold B; split
        · split <;> norm_num
        · norm_num
      linarith
    rw [avg, coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_congr rfl fun σ _ => h1 σ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hα1 : α = 1 := by
    rw [hdet, hc2] at hc1
    exact mul_right_cancel₀ hEpos.ne' (by rw [← hc1, one_mul])
  have hM : Unit' M := ⟨sk, hsupp, fun i => by rw [hall, hα1]⟩
  -- the constant coefficients
  set δ := (B (cycleGraph (m + 2)) 1).det with hδ
  have hδ0 : 0 < δ := lt_of_le_of_ne (skew_det_nonneg _ (B_skew _ _))
    ((B_unit 1).det_neg hm hme around_id).symm
  have two : ∀ N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, Unit' N → N.det = 0 ∨ N.det = δ := by
    intro N hN
    rcases hN.around_sq with e | e
    · exact Or.inl (hN.det_pos hm e)
    · exact Or.inr (hN.det_eq (B_unit 1) (by rw [e, around_id]))
  have hc0 : M.det * ((m + 2).factorial : ℝ) =
      ∑ σ : Perm (Fin (m + 2)), (B (cycleGraph (m + 2)) σ).det := by
    rw [← coeff_zero_det, hdet, avg_coeff_zero]; field_simp
  have hpos : 0 < ∑ σ : Perm (Fin (m + 2)), (B (cycleGraph (m + 2)) σ).det :=
    Finset.sum_pos' (fun σ _ => skew_det_nonneg _ (B_skew _ σ)) ⟨1, mem_univ _, hδ0⟩
  have hlt : ∑ σ : Perm (Fin (m + 2)), (B (cycleGraph (m + 2)) σ).det <
      δ * ((m + 2).factorial : ℝ) := by
    calc _ < ∑ σ : Perm (Fin (m + 2)), δ := by
          refine Finset.sum_lt_sum (fun σ _ => ?_) ⟨Equiv.swap 0 1, mem_univ _, ?_⟩
          · rcases two _ (B_unit σ) with e | e <;> rw [e]; exact hδ0.le
          · rw [(B_unit _).det_pos hm (around_swap hm)]; exact hδ0
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  rcases two M hM with e | e
  · rw [e, zero_mul] at hc0; linarith
  · rw [e] at hc0; linarith

end

end AvgMatching

#print axioms AvgMatching.deck_determines_avg
#print axioms AvgMatching.no_canonical_matrix
#print axioms AvgMatching.no_canonical_matrix_even
#print axioms AvgMatching.realRooted_iff
#print axioms AvgMatching.derivative_avg
