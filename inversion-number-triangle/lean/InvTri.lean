import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Zorn

/-!
# Inversion number of the iterated digraphs `△^k(D)`

For every nonempty finite acyclic digraph `D` we show `inv (△^k D) = k`.
This is Conjecture 1.15 of Aubian, Havet, Hörsch, Klingelhoefer, Nisse, Rambaud, Vermande
(arXiv:2212.09188), stated there for `D = TT₁, TT₂`, with the off-by-one in the printed
version (`k + 1`) corrected.

COVERS: `inv (△^k D) = k` for all `k` and all nonempty finite acyclic `D` (`inv_triIter`); the two
families of the conjecture (`conjecture_1_15`); the printed value `k + 1` is wrong for every `k`
(`printed_false`).
DOES NOT COVER: base digraphs `D` with a directed cycle.
-/

namespace InvTri

open Module Submodule

/-- Inversion of a vertex set `X`: reverse all arcs inside `X`. -/
def invert {V : Type} (R : V → V → Prop) (X : Set V) : V → V → Prop :=
  fun u v => (u ∈ X ∧ v ∈ X ∧ R v u) ∨ (¬ (u ∈ X ∧ v ∈ X) ∧ R u v)

/-- No directed cycle (of any length `≥ 1`). -/
def Acyclic {V : Type} (R : V → V → Prop) : Prop := ∀ v, ¬ Relation.TransGen R v v

/-- The inversion number: least length of a sequence of inversions making `R` acyclic. -/
noncomputable def inv {V : Type} (R : V → V → Prop) : ℕ :=
  sInf {n | ∃ Xs : List (Set V), Xs.length = n ∧ Acyclic (Xs.foldl invert R)}

/-- `△(D)`: add `u = inr false` and `v = inr true`, all arcs `D → u`, the arc `u → v`,
and all arcs `v → D`. -/
def tri {V : Type} (R : V → V → Prop) : V ⊕ Bool → V ⊕ Bool → Prop
  | .inl x, .inl y => R x y
  | .inl _, .inr false => True
  | .inr false, .inr true => True
  | .inr true, .inl _ => True
  | _, _ => False

/-- Vertex type of `△^k(D)`. -/
def TV (V : Type) : ℕ → Type
  | 0 => V
  | k + 1 => TV V k ⊕ Bool

/-- Arc relation of `△^k(D)`. -/
def triIter {V : Type} (R : V → V → Prop) : (k : ℕ) → TV V k → TV V k → Prop
  | 0 => R
  | k + 1 => tri (triIter R k)

instance {V : Type} [Finite V] : (k : ℕ) → Finite (TV V k)
  | 0 => (inferInstance : Finite V)
  | k + 1 => by
      have := instFiniteTV (V := V) k
      exact (inferInstance : Finite (TV V k ⊕ Bool))

abbrev F := ZMod 2

/-- Row space of a matrix. -/
abbrev rs {V : Type} (M : V → V → F) : Submodule F (V → F) := span F (Set.range M)

/-- `M` records which arcs of `R` disagree with the order given by `p`. -/
def Spec {V : Type} (R : V → V → Prop) (p : V → ℤ) (M : V → V → F) : Prop :=
  (∀ u v, M u v = M v u) ∧ ∀ u v, R u v → u ≠ v → M u v = if p u < p v then 0 else 1

section linalg
variable {V U : Type} [Finite V]

lemma cut (W : Submodule F (V → F)) (c : V) (w : V → F) (hw : w ∈ W) (h : w c ≠ 0) :
    finrank F (W ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : V => F) c) :
      Submodule F (V → F)) + 1 ≤ finrank F W := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro e
  have : w ∈ W ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : V => F) c) :=
    (le_of_eq e.symm) hw
  exact h this.2

lemma sup1 {W W' : Submodule F (V → F)} (h : V → F) (hle : W ≤ W' ⊔ span F {h}) :
    finrank F W ≤ finrank F W' + 1 := by
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank W' (span F {h})
  have h3 : finrank F (span F {h}) ≤ 1 := by
    simpa using finrank_span_le_card (R := F) ({h} : Set (V → F))
  omega

/-- One pivot. -/
lemma pivot1 (M : V → V → F) (N : U → U → F) (i : U → V) (c : V) (hc : M c c = 1)
    (hN : ∀ z y, N z y = M (i z) (i y) + M (i z) c * M c (i y)) :
    finrank F (rs N) + 1 ≤ finrank F (rs M) := by
  have hm : ∀ v, M v ∈ rs M := fun v => subset_span ⟨v, rfl⟩
  refine le_trans ?_ (cut (rs M) c (M c) (hm c) (by rw [hc]; decide))
  refine Nat.succ_le_succ ?_
  refine le_trans (Submodule.finrank_mono (t := Submodule.map (LinearMap.funLeft F F i)
    (rs M ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : V => F) c))) ?_)
    (Submodule.finrank_map_le _ _)
  rw [rs, span_le]
  rintro _ ⟨z, rfl⟩
  refine ⟨M (i z) + M (i z) c • M c, ⟨add_mem (hm _) (smul_mem _ _ (hm _)), ?_⟩, ?_⟩
  · show (M (i z) + M (i z) c • M c) c = 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, mul_one]
    exact CharTwo.add_self_eq_zero _
  · funext y
    simp [LinearMap.funLeft, hN]

/-- Pivot on a `2 × 2` block `[[0,1],[1,d]]`; the reduced matrix may differ by a rank-`e` term. -/
lemma pivot2 (M : V → V → F) (hs : ∀ u v, M u v = M v u) (N : U → U → F) (i : U → V) (c w : V)
    (hc : M c c = 0) (hw : M c w = 1)
    (hN : ∀ z y, N z y = M (i z) (i y) + (M (i z) w + M (i z) c * M w w) * M c (i y)
      + M (i z) c * M w (i y)) :
    finrank F (rs N) + 2 ≤ finrank F (rs M) := by
  have hm : ∀ v, M v ∈ rs M := fun v => subset_span ⟨v, rfl⟩
  have hw' : M w c = 1 := by rw [hs, hw]
  have h1 := cut (rs M) c (M w) (hm w) (by rw [hw']; decide)
  have h2 := cut (V := V) (rs M ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : V => F) c)) w (M c)
    ⟨hm c, hc⟩ (by rw [hw]; decide)
  have h3 : finrank F (rs N) ≤ _ := le_trans (Submodule.finrank_mono
    (t := Submodule.map (LinearMap.funLeft F F i)
      (rs M ⊓ LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : V => F) c) ⊓
        LinearMap.ker (LinearMap.proj (R := F) (φ := fun _ : V => F) w))) (by
      rw [rs, span_le]
      rintro _ ⟨z, rfl⟩
      refine ⟨M (i z) + (M (i z) w + M (i z) c * M w w) • M c + M (i z) c • M w,
        ⟨⟨add_mem (add_mem (hm _) (smul_mem _ _ (hm _))) (smul_mem _ _ (hm _)), ?_⟩, ?_⟩, ?_⟩
      · show (M (i z) + (M (i z) w + M (i z) c * M w w) • M c + M (i z) c • M w) c = 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc, hw', mul_zero, mul_one, add_zero]
        exact CharTwo.add_self_eq_zero _
      · show (M (i z) + (M (i z) w + M (i z) c * M w w) • M c + M (i z) c • M w) w = 0
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, mul_one]
        generalize M (i z) w = a
        generalize M (i z) c = b
        generalize M w w = d
        revert a b d; decide
      · funext y
        simp [LinearMap.funLeft, hN])) (Submodule.finrank_map_le _ _)
  omega

end linalg

lemma bound {V : Type} [Finite V] (p : V → ℤ) : ∃ N : ℤ, ∀ v, -N < p v ∧ p v < N := by
  classical
  have := Fintype.ofFinite V
  refine ⟨∑ v, |p v| + 1, fun v => ?_⟩
  have := Finset.single_le_sum (f := fun v => |p v|) (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have h2 := abs_le.1 this
  constructor <;> linarith [h2.1, h2.2]

lemma inl_ne_inr' {V : Type} {k : ℕ} (z : TV V k) (b : Bool) :
    (Sum.inl z : TV V (k + 1)) ≠ Sum.inr b := fun h => Sum.inl_ne_inr h

lemma ff_ne_tt {V : Type} {k : ℕ} :
    (Sum.inr false : TV V (k + 1)) ≠ Sum.inr true :=
  fun h => Bool.false_ne_true (Sum.inr_injective h)

lemma two (a : F) : a = 0 ∨ a = 1 := by revert a; decide

set_option maxHeartbeats 2000000 in
/-- Main lemma: rank at least `k`. -/
theorem rank_lower {V : Type} [Finite V] [Nonempty V] (R : V → V → Prop) :
    ∀ (k : ℕ) (p : TV V k → ℤ), Function.Injective p → ∀ M : TV V k → TV V k → F,
      Spec (triIter R k) p M → k ≤ finrank F (rs M) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | k
  · intros; exact Nat.zero_le _
  intro p hp M ⟨hs, hM⟩
  obtain ⟨N, hN⟩ := bound p
  -- outer vertices
  let K : TV V (k+1) := Sum.inr false
  let L : TV V (k+1) := Sum.inr true
  let i : TV V k → TV V (k+1) := Sum.inl
  have iinj : ∀ {x y}, p (i x) = p (i y) → x = y := fun h => Sum.inl_injective (hp h)
  have hKL : p K ≠ p L := fun h => ff_ne_tt (hp h)
  have hiK : ∀ z, p (i z) ≠ p K := fun z h => inl_ne_inr' _ _ (hp h)
  have hiL : ∀ z, p (i z) ≠ p L := fun z h => inl_ne_inr' _ _ (hp h)
  have mzK : ∀ z, M (i z) K = if p (i z) < p K then 0 else 1 :=
    fun z => hM _ _ trivial (inl_ne_inr' _ _)
  have mKz : ∀ z, M K (i z) = if p (i z) < p K then 0 else 1 := fun z => by rw [hs, mzK]
  have mLz : ∀ z, M L (i z) = if p L < p (i z) then 0 else 1 :=
    fun z => hM _ _ trivial (inl_ne_inr' _ _).symm
  have mzL : ∀ z, M (i z) L = if p L < p (i z) then 0 else 1 := fun z => by rw [hs, mLz]
  have mKL : M K L = if p K < p L then 0 else 1 := hM _ _ trivial ff_ne_tt
  have mii : ∀ z y, triIter R k z y → z ≠ y → M (i z) (i y) = if p (i z) < p (i y) then 0 else 1 :=
    fun z y h hne => hM _ _ h (fun e => hne (Sum.inl_injective e))
  clear_value K L
  rcases two (M K K) with hKK | hKK
  swap
  · -- pivot on K
    let N' : TV V k → TV V k → F := fun z y => M (i z) (i y) + M (i z) K * M K (i y)
    have h1 := pivot1 M N' i K hKK (fun _ _ => rfl)
    have h2 := ih k (by omega) (fun z => if p (i z) < p K then p (i z) else 4 * N - p (i z))
      (by
        intro x y h
        apply iinj
        have := hN (i x); have := hN (i y); have := hN K
        dsimp only at h
        split_ifs at h <;> omega) N'
      ⟨fun u v => by simp only [N']; rw [hs (i u) (i v), hs (i u) K, hs K (i v)]; ring, by
        intro z y h hne
        have hne' : p (i z) ≠ p (i y) := fun e => hne (iinj e)
        have := hN (i z); have := hN (i y); have := hN K
        have := hiK z; have := hiK y
        simp only [N', mii z y h hne, mzK, mKz]
        split_ifs <;> first | omega | decide⟩
    omega
  rcases two (M L L) with hLL | hLL
  swap
  · let N' : TV V k → TV V k → F := fun z y => M (i z) (i y) + M (i z) L * M L (i y)
    have h1 := pivot1 M N' i L hLL (fun _ _ => rfl)
    have h2 := ih k (by omega) (fun z => if p L < p (i z) then 4 * N + p (i z) else - p (i z))
      (by
        intro x y h
        apply iinj
        have := hN (i x); have := hN (i y); have := hN L
        dsimp only at h
        split_ifs at h <;> omega) N'
      ⟨fun u v => by simp only [N']; rw [hs (i u) (i v), hs (i u) L, hs L (i v)]; ring, by
        intro z y h hne
        have hne' : p (i z) ≠ p (i y) := fun e => hne (iinj e)
        have := hN (i z); have := hN (i y); have := hN L
        have := hiL z; have := hiL y
        simp only [N', mii z y h hne, mzL, mLz]
        split_ifs <;> first | omega | decide⟩
    omega
  by_cases hlt : p K < p L
  swap
  · -- `L` before `K`: pivot on the pair, one rank-one correction
    let Q : TV V k → TV V k → F := fun z y => M (i z) (i y) +
      (M (i z) L + M (i z) K * M L L) * M K (i y) + M (i z) K * M L (i y)
    have h1 := pivot2 M hs Q i K L hKK (by rw [mKL, ite_eq_right hlt]) (fun _ _ => rfl)
    let N' : TV V k → TV V k → F := fun z y => M (i z) (i y) + M (i z) K * M K (i y)
      + M (i z) L * M L (i y)
    let g : TV V k → F := fun z => M K (i z) + M L (i z)
    have h3 : finrank F (rs N') ≤ finrank F (rs Q) + 1 := by
      apply sup1 g
      rw [rs, span_le]
      rintro _ ⟨z, rfl⟩
      have : N' z = Q z + g z • g := by
        funext y
        simp only [N', Q, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLL, hs (i z)]
        generalize M K (i z) = a
        generalize M K (i y) = b
        generalize M L (i z) = c
        generalize M L (i y) = d
        generalize M (i y) (i z) = e
        revert a b c d e; decide
      rw [this]
      exact add_mem (mem_sup_left (subset_span ⟨z, rfl⟩))
        (mem_sup_right (smul_mem _ _ (mem_span_singleton_self g)))
    have h2 := ih k (by omega) (fun z => if p (i z) < p L then - 8 * N - p (i z) else
        if p (i z) < p K then p (i z) else 8 * N - p (i z))
      (by
        intro x y h
        apply iinj
        have := hN (i x); have := hN (i y); have := hN K; have := hN L
        dsimp only at h
        split_ifs at h <;> omega) N'
      ⟨fun u v => by
        simp only [N']
        rw [hs (i u) (i v), hs (i u) L, hs L (i v), hs (i u) K, hs K (i v)]; ring, by
        intro z y h hne
        have hne' : p (i z) ≠ p (i y) := fun e => hne (iinj e)
        have := hN (i z); have := hN (i y); have := hN K; have := hN L
        have := hiK z; have := hiK y; have := hiL z; have := hiL y
        simp only [N', mii z y h hne, mzL, mLz, mzK, mKz]
        split_ifs <;> first | omega | decide⟩
    omega
  -- `K` before `L`
  rcases k with _ | k
  · -- k = 1
    obtain ⟨z⟩ : Nonempty (TV V 0) := (inferInstance : Nonempty V)
    have : ∃ u v, M u v ≠ 0 := by
      by_cases h : p (i z) < p K
      · refine ⟨L, i z, ?_⟩
        rw [mLz, ite_eq_right (by omega)]; decide
      · refine ⟨K, i z, ?_⟩
        rw [mKz, ite_eq_right h]; decide
    obtain ⟨u, v, h⟩ := this
    have := cut (rs M) v (M u) (subset_span ⟨u, rfl⟩) h
    omega
  -- second source `w`
  let w : TV V (k+1) := Sum.inr true
  let j : TV V k → TV V (k+1) := Sum.inl
  have jinj : ∀ {x y}, p (i (j x)) = p (i (j y)) → x = y :=
    fun h => Sum.inl_injective (iinj h)
  have hjw : ∀ z, p (i (j z)) ≠ p (i w) := fun z h => inl_ne_inr' _ _ (iinj h)
  have mwz : ∀ z, M (i w) (i (j z)) = if p (i w) < p (i (j z)) then 0 else 1 :=
    fun z => mii _ _ trivial (inl_ne_inr' _ _).symm
  have mzw : ∀ z, M (i (j z)) (i w) = if p (i w) < p (i (j z)) then 0 else 1 :=
    fun z => by rw [hs, mwz]
  have mjj : ∀ z y, triIter R k z y → z ≠ y →
      M (i (j z)) (i (j y)) = if p (i (j z)) < p (i (j y)) then 0 else 1 :=
    fun z y h hne => mii _ _ h (fun e => hne (Sum.inl_injective e))
  have hwK := hiK w
  have hwL := hiL w
  by_cases hw : p K < p (i w)
  · let Q : TV V k → TV V k → F := fun z y => M (i (j z)) (i (j y)) +
      (M (i (j z)) (i w) + M (i (j z)) K * M (i w) (i w)) * M K (i (j y))
        + M (i (j z)) K * M (i w) (i (j y))
    have h1 := pivot2 M hs Q (fun z => i (j z)) K (i w) hKK
      (by rw [mKz, ite_eq_right (by omega)]) (fun _ _ => rfl)
    have hsym : ∀ u v, Q u v = Q v u := fun u v => by
      simp only [Q]
      rw [hs (i (j u)) (i (j v)), hs (i (j u)) (i w), hs (i w) (i (j v)), hs (i (j u)) K,
        hs K (i (j v))]; ring
    have h2 : k ≤ finrank F (rs Q) := by
      rcases two (M (i w) (i w)) with hd | hd
      · refine ih k (by omega) (fun z => if p (i (j z)) < p K then 8 * N + p (i (j z)) else
          if p (i (j z)) < p (i w) then 4 * N + p (i (j z)) else p (i (j z))) ?_ Q ⟨hsym, ?_⟩
        · intro x y h
          apply jinj
          have := hN (i (j x)); have := hN (i (j y)); have := hN K; have := hN (i w)
          dsimp only at h
          split_ifs at h <;> omega
        · intro z y h hne
          have hne' : p (i (j z)) ≠ p (i (j y)) := fun e => hne (jinj e)
          have := hN (i (j z)); have := hN (i (j y)); have := hN K; have := hN (i w)
          have := hiK (j z); have := hiK (j y); have := hjw z; have := hjw y
          simp only [Q, mjj z y h hne, mzw, mwz, mzK, mKz, hd]
          split_ifs <;> first | omega | decide
      · refine ih k (by omega) (fun z => if p (i (j z)) < p K then 8 * N + p (i (j z)) else
          if p (i (j z)) < p (i w) then - p (i (j z)) else 4 * N - p (i (j z))) ?_ Q ⟨hsym, ?_⟩
        · intro x y h
          apply jinj
          have := hN (i (j x)); have := hN (i (j y)); have := hN K; have := hN (i w)
          dsimp only at h
          split_ifs at h <;> omega
        · intro z y h hne
          have hne' : p (i (j z)) ≠ p (i (j y)) := fun e => hne (jinj e)
          have := hN (i (j z)); have := hN (i (j y)); have := hN K; have := hN (i w)
          have := hiK (j z); have := hiK (j y); have := hjw z; have := hjw y
          simp only [Q, mjj z y h hne, mzw, mwz, mzK, mKz, hd]
          split_ifs <;> first | omega | decide
    omega
  · let Q : TV V k → TV V k → F := fun z y => M (i (j z)) (i (j y)) +
      (M (i (j z)) (i w) + M (i (j z)) L * M (i w) (i w)) * M L (i (j y))
        + M (i (j z)) L * M (i w) (i (j y))
    have h1 := pivot2 M hs Q (fun z => i (j z)) L (i w) hLL
      (by rw [mLz, ite_eq_right (by omega)]) (fun _ _ => rfl)
    have hsym : ∀ u v, Q u v = Q v u := fun u v => by
      simp only [Q]
      rw [hs (i (j u)) (i (j v)), hs (i (j u)) (i w), hs (i w) (i (j v)), hs (i (j u)) L,
        hs L (i (j v))]; ring
    have h2 : k ≤ finrank F (rs Q) := by
      rcases two (M (i w) (i w)) with hd | hd
      · refine ih k (by omega) (fun z => if p (i (j z)) < p (i w) then 4 * N + p (i (j z)) else
          if p (i (j z)) < p L then p (i (j z)) else 8 * N + p (i (j z))) ?_ Q ⟨hsym, ?_⟩
        · intro x y h
          apply jinj
          have := hN (i (j x)); have := hN (i (j y)); have := hN L; have := hN (i w)
          dsimp only at h
          split_ifs at h <;> omega
        · intro z y h hne
          have hne' : p (i (j z)) ≠ p (i (j y)) := fun e => hne (jinj e)
          have := hN (i (j z)); have := hN (i (j y)); have := hN L; have := hN (i w)
          have := hiL (j z); have := hiL (j y); have := hjw z; have := hjw y
          simp only [Q, mjj z y h hne, mzw, mwz, mzL, mLz, hd]
          split_ifs <;> first | omega | decide
      · refine ih k (by omega) (fun z => if p (i (j z)) < p (i w) then - p (i (j z)) else
          if p (i (j z)) < p L then 4 * N - p (i (j z)) else 8 * N + p (i (j z))) ?_ Q ⟨hsym, ?_⟩
        · intro x y h
          apply jinj
          have := hN (i (j x)); have := hN (i (j y)); have := hN L; have := hN (i w)
          dsimp only at h
          split_ifs at h <;> omega
        · intro z y h hne
          have hne' : p (i (j z)) ≠ p (i (j y)) := fun e => hne (jinj e)
          have := hN (i (j z)); have := hN (i (j y)); have := hN L; have := hN (i w)
          have := hiL (j z); have := hiL (j y); have := hjw z; have := hjw y
          simp only [Q, mjj z y h hne, mzw, mwz, mzL, mLz, hd]
          split_ifs <;> first | omega | decide
    omega

/-! ### From inversions to matrices -/

section inversions
variable {V : Type}

open Classical in
/-- Indicator vector. -/
noncomputable def ind (X : Set V) : V → F := fun v => if v ∈ X then 1 else 0

/-- Parity of the number of sets of the family containing both vertices. -/
noncomputable def par : List (Set V) → V → V → F
  | [] => fun _ _ => 0
  | X :: Xs => fun u v => ind X u * ind X v + par Xs u v

lemma par_symm (Xs : List (Set V)) (u v : V) : par Xs u v = par Xs v u := by
  induction Xs with
  | nil => rfl
  | cons X Xs h => simp only [par, h]; ring

lemma par_rank [Finite V] (Xs : List (Set V)) : finrank F (rs (par Xs)) ≤ Xs.length := by
  induction Xs with
  | nil =>
    have : rs (par ([] : List (Set V))) = ⊥ := by
      rw [rs, span_eq_bot]; rintro _ ⟨u, rfl⟩; rfl
    rw [this]; simp
  | cons X Xs h =>
    refine le_trans (sup1 (W' := rs (par Xs)) (ind X) ?_) (Nat.succ_le_succ h)
    rw [rs, span_le]
    rintro _ ⟨u, rfl⟩
    have : par (X :: Xs) u = par Xs u + ind X u • ind X := by
      funext v; simp only [par, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact add_mem (mem_sup_left (subset_span ⟨u, rfl⟩))
      (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _)))

lemma foldl_spec (Xs : List (Set V)) : ∀ (R : V → V → Prop) (u v : V), R u v →
    (par Xs u v = 0 → Xs.foldl invert R u v) ∧ (par Xs u v = 1 → Xs.foldl invert R v u) := by
  induction Xs with
  | nil => intro R u v h; exact ⟨fun _ => h, fun e => absurd e (by simp [par])⟩
  | cons X Xs ih =>
    intro R u v h
    by_cases hX : u ∈ X ∧ v ∈ X
    · have := ih (invert R X) v u (Or.inl ⟨hX.2, hX.1, h⟩)
      have e : par (X :: Xs) u v = 1 + par Xs v u := by
        simp [par, ind, hX.1, hX.2, par_symm Xs u v]
      rw [e]
      rcases two (par Xs v u) with h0 | h0 <;> rw [h0] at this ⊢
      · exact ⟨fun e => absurd e (by decide), fun _ => this.1 rfl⟩
      · exact ⟨fun _ => this.2 rfl, fun e => absurd e (by decide)⟩
    · have := ih (invert R X) u v (Or.inr ⟨hX, h⟩)
      have e : par (X :: Xs) u v = par Xs u v := by
        rcases not_and_or.1 hX with h' | h' <;> simp [par, ind, h']
      rw [e]; exact this

/-- Szpilrajn extension (copied from `Mathlib.Order.Extension.Linear`, by Bhavik Mehta), in the form of an integer labelling. -/
theorem extend_partialOrder' {α : Type} (r : α → α → Prop) [IsPartialOrder α r] :
    ∃ s : α → α → Prop, IsLinearOrder α s ∧ r ≤ s := by
  let S := { s | IsPartialOrder α s }
  have hS : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    rintro c hc₁ hc₂ s hs
    have := (hc₁ hs).toIsPreorder
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    refine
        { refl := ?_
          trans := ?_
          antisymm := ?_ } <;>
      simp_rw [binary_relation_sSup_iff]
    · intro x
      exact ⟨s, hs, refl x⟩
    · rintro x y z ⟨s₁, h₁s₁, h₂s₁⟩ ⟨s₂, h₁s₂, h₂s₂⟩
      have : IsPartialOrder _ _ := hc₁ h₁s₁
      have : IsPartialOrder _ _ := hc₁ h₁s₂
      rcases hc₂.total h₁s₁ h₁s₂ with h | h
      · exact ⟨s₂, h₁s₂, _root_.trans (h _ _ h₂s₁) h₂s₂⟩
      · exact ⟨s₁, h₁s₁, _root_.trans h₂s₁ (h _ _ h₂s₂)⟩
    · rintro x y ⟨s₁, h₁s₁, h₂s₁⟩ ⟨s₂, h₁s₂, h₂s₂⟩
      have : IsPartialOrder _ _ := hc₁ h₁s₁
      have : IsPartialOrder _ _ := hc₁ h₁s₂
      rcases hc₂.total h₁s₁ h₁s₂ with h | h
      · exact antisymm (h _ _ h₂s₁) h₂s₂
      · apply antisymm h₂s₁ (h _ _ h₂s₂)
  obtain ⟨s, hrs, hs⟩ := zorn_le_nonempty₀ S hS r ‹_›
  have : IsPartialOrder α s := hs.prop
  refine ⟨s,
    { total := ?_, refl := hs.1.refl, trans := hs.1.trans, antisymm := hs.1.antisymm }, hrs⟩
  intro x y
  by_contra! h
  let s' x' y' := s x' y' ∨ s x' x ∧ s y y'
  rw [hs.eq_of_le (y := s') ?_ fun _ _ ↦ Or.inl] at h
  · apply h.1 (Or.inr ⟨refl _, refl _⟩)
  · refine
    { refl := fun x ↦ Or.inl (refl _)
      trans := ?_
      antisymm := ?_ }
    · rintro a b c (ab | ⟨ax : s a x, yb : s y b⟩) (bc | ⟨bx : s b x, yc : s y c⟩)
      · exact Or.inl (_root_.trans ab bc)
      · exact Or.inr ⟨_root_.trans ab bx, yc⟩
      · exact Or.inr ⟨ax, _root_.trans yb bc⟩
      · exact Or.inr ⟨ax, yc⟩
    rintro a b (ab | ⟨ax : s a x, yb : s y b⟩) (ba | ⟨bx : s b x, ya : s y a⟩)
    · exact antisymm ab ba
    · exact (h.2 (_root_.trans ya (_root_.trans ab bx))).elim
    · exact (h.2 (_root_.trans yb (_root_.trans ba ax))).elim
    · exact (h.2 (_root_.trans yb bx)).elim

lemma topo [Finite V] (R : V → V → Prop) (h : Acyclic R) :
    ∃ p : V → ℤ, Function.Injective p ∧ ∀ u v, R u v → p u < p v := by
  have hp : IsPartialOrder V (Relation.ReflTransGen R) :=
    { refl := fun _ => Relation.ReflTransGen.refl
      trans := fun _ _ _ => Relation.ReflTransGen.trans
      antisymm := fun a b hab hba => by
        by_contra hne
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 hab with e | hab
        · exact hne e.symm
        · exact h a (Relation.TransGen.trans_left hab hba) }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder' (Relation.ReflTransGen R)
  have key : ∀ u v, s u v → u ≠ v → Set.ncard {w | s w u} < Set.ncard {w | s w v} := by
    intro u v huv hne
    apply Set.ncard_lt_ncard _ (Set.toFinite _)
    refine ⟨fun w hw => hs.trans _ _ _ hw huv, fun hc => hne ?_⟩
    exact hs.antisymm _ _ huv (hc (hs.refl v))
  refine ⟨fun v => (Set.ncard {w | s w v} : ℤ), fun u v e => ?_, fun u v huv => ?_⟩
  · by_contra hne
    have e' : Set.ncard {w | s w u} = Set.ncard {w | s w v} := Int.ofNat.inj e
    rcases hs.total u v with h1 | h1
    · have := key u v h1 hne; omega
    · have := key v u h1 (Ne.symm hne); omega
  · have := key u v (hle _ _ (Relation.ReflTransGen.single huv))
      (by rintro rfl; exact h u (Relation.TransGen.single huv))
    show (Set.ncard {w | s w u} : ℤ) < Set.ncard {w | s w v}
    exact_mod_cast this

/-- Lower bound: every decycling family of `△^k(D)` has at least `k` members. -/
theorem lower [Finite V] [Nonempty V] (R : V → V → Prop) (k : ℕ) (Xs : List (Set (TV V k)))
    (h : Acyclic (Xs.foldl invert (triIter R k))) : k ≤ Xs.length := by
  obtain ⟨p, hp, hlt⟩ := topo _ h
  refine le_trans (rank_lower R k p hp (par Xs) ⟨par_symm Xs, fun u v huv _ => ?_⟩) (par_rank Xs)
  have := foldl_spec Xs _ u v huv
  rcases two (par Xs u v) with h0 | h0
  · rw [h0, ite_eq_left (hlt _ _ (this.1 h0))]
  · rw [h0, ite_eq_right (not_lt.2 (hlt _ _ (this.2 h0)).le)]

lemma invert_tri (R : V → V → Prop) (X : Set V) :
    invert (tri R) (Sum.inl '' X) = tri (invert R X) := by
  funext a b
  rcases a with a | _ | _ <;> rcases b with b | _ | _ <;> simp [invert, tri]

lemma foldl_tri (Xs : List (Set V)) : ∀ R : V → V → Prop,
    (Xs.map (fun X => (Sum.inl '' X : Set (V ⊕ Bool)))).foldl invert (tri R)
      = tri (Xs.foldl invert R) := by
  induction Xs with
  | nil => intro R; rfl
  | cons X Xs h => intro R; simp only [List.map_cons, List.foldl_cons, invert_tri, h]

lemma acyclic_step (R : V → V → Prop) (h : Acyclic R) :
    Acyclic (invert (tri R) {Sum.inr false, Sum.inr true}) := by
  set S := invert (tri R) {Sum.inr false, Sum.inr true} with hS
  have out : ∀ b, ¬ S (.inr false) b := by
    rintro (b | _ | _) <;> simp [hS, invert, tri]
  have into : ∀ a, ¬ S a (.inr true) := by
    rintro (b | _ | _) <;> simp [hS, invert, tri]
  have base : ∀ x y, S (.inl x) (.inl y) → R x y := by
    intro x y; simp [hS, invert, tri]
  have walk : ∀ x b, Relation.TransGen S (.inl x) b →
      b = .inr false ∨ ∃ y, b = .inl y ∧ Relation.TransGen R x y := by
    intro x b hb
    induction hb with
    | @single b hb =>
      rcases b with b | _ | _
      · exact Or.inr ⟨b, rfl, .single (base _ _ hb)⟩
      · exact Or.inl rfl
      · exact absurd hb (into _)
    | @tail b c _ hbc ih =>
      rcases ih with rfl | ⟨y, rfl, hy⟩
      · exact absurd hbc (out _)
      · rcases c with c | _ | _
        · exact Or.inr ⟨c, rfl, hy.tail (base _ _ hbc)⟩
        · exact Or.inl rfl
        · exact absurd hbc (into _)
  rintro (x | _ | _) hv
  · rcases walk x _ hv with e | ⟨y, e, hy⟩
    · cases e
    · cases e; exact h x hy
  · obtain ⟨b, hb, _⟩ := Relation.TransGen.head'_iff.1 hv
    exact out _ hb
  · obtain ⟨b, _, hb⟩ := Relation.TransGen.tail'_iff.1 hv
    exact into _ hb

lemma upper_step (R : V → V → Prop) (Xs : List (Set V)) (h : Acyclic (Xs.foldl invert R)) :
    ∃ Ys : List (Set (V ⊕ Bool)), Ys.length = Xs.length + 1 ∧
      Acyclic (Ys.foldl invert (tri R)) := by
  refine ⟨Xs.map (fun X => (Sum.inl '' X : Set (V ⊕ Bool))) ++
    [{Sum.inr false, Sum.inr true}], by simp, ?_⟩
  rw [List.foldl_append, foldl_tri]
  exact acyclic_step _ h

/-- Upper bound: `△^k(D)` has a decycling family with `k` members if `D` is acyclic. -/
theorem upper (R : V → V → Prop) (h : Acyclic R) : ∀ k : ℕ,
    ∃ Xs : List (Set (TV V k)), Xs.length = k ∧ Acyclic (Xs.foldl invert (triIter R k))
  | 0 => ⟨[], rfl, h⟩
  | k + 1 => by
    obtain ⟨Xs, hl, ha⟩ := upper R h k
    obtain ⟨Ys, hl', ha'⟩ := upper_step (triIter R k) Xs ha
    exact ⟨Ys, hl'.trans (congrArg (· + 1) hl), ha'⟩

/-- **Main theorem.** For every nonempty finite acyclic digraph `D`, `inv (△^k D) = k`. -/
theorem inv_triIter [Finite V] [Nonempty V] (R : V → V → Prop) (h : Acyclic R) (k : ℕ) :
    inv (triIter R k) = k := by
  obtain ⟨Xs, hl, ha⟩ := upper R h k
  apply le_antisymm
  · exact Nat.sInf_le ⟨Xs, hl, ha⟩
  · refine le_csInf ⟨k, Xs, hl, ha⟩ ?_
    rintro n ⟨Ys, rfl, hY⟩
    exact lower R k Ys hY

end inversions

/-- The transitive tournament on `n` vertices. -/
def TT (n : ℕ) : Fin n → Fin n → Prop := fun a b => a < b

lemma acyclic_TT (n : ℕ) : Acyclic (TT n) := by
  have : ∀ a b, Relation.TransGen (TT n) a b → a < b := by
    intro a b h
    induction h with
    | single h => exact h
    | tail _ h ih => exact lt_trans ih h
  exact fun v h => lt_irrefl v (this v v h)

/-- Conjecture 1.15 of arXiv:2212.09188, with the right-hand side corrected to `k`. -/
theorem conjecture_1_15 (k : ℕ) : inv (triIter (TT 1) k) = k ∧ inv (triIter (TT 2) k) = k :=
  ⟨inv_triIter _ (acyclic_TT 1) k, inv_triIter _ (acyclic_TT 2) k⟩

/-- The printed right-hand side `k + 1` is wrong for every `k`. -/
theorem printed_false (k : ℕ) :
    inv (triIter (TT 1) k) ≠ k + 1 ∧ inv (triIter (TT 2) k) ≠ k + 1 := by
  have := conjecture_1_15 k
  omega

end InvTri

#print axioms InvTri.inv_triIter
#print axioms InvTri.conjecture_1_15
#print axioms InvTri.printed_false
