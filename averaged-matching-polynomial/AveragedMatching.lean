import Mathlib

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

end

end AvgMatching

#print axioms AvgMatching.deck_determines_avg
#print axioms AvgMatching.no_canonical_matrix
