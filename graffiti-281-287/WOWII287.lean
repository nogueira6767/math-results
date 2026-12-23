import Mathlib

/-!
# A counterexample to Written on the Wall II, Conjecture 287

Conjecture of Graffiti.pc, list kept by E. DeLaViña:
https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html

**287**: for connected `G` on `n > 2` vertices, `γ_t(G) ≤ k + μ(Gᶜ)`, where `k` is the first
Havel-Hakimi step at which a zero appears.

This is false: take a centre with 14 legs of length 3 (43 vertices). Then `γ_t = 28`, `k = 6`, and
any graph on 43 vertices has matching number at most 21. Others disproved it earlier; see the README.

An earlier version of this file also claimed to refute Conjecture 281. That was a mistake: it used
the local independence of `G`, but the conjecture uses that of the complement.

The definitions in the first section are copied from google-deepmind/formal-conjectures
(Apache License 2.0).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace WOWII

open SimpleGraph Finset

section Definitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- The total domination number. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsTotalDominating G (D : Set α) ∧ D.card = n}

open scoped Classical in
/-- The size of a maximum matching. -/
noncomputable def matchingNumber (G : SimpleGraph α) : ℝ :=
  sSup (Set.image (fun M : Subgraph G => (M.edgeSet.toFinset.card : ℝ)) {M | M.IsMatching})

/-- One Havel-Hakimi step on a descending list. -/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    let (to_decrement, remaining) := rest.splitAt d
    let decremented := to_decrement.map (· - 1)
    (decremented ++ remaining).mergeSort (· ≥ ·)

/-- The descending degree sequence. -/
noncomputable def descDegreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (univ.val.map (fun v : α => G.degree v)).sort (· ≥ ·)

/-- The first Havel-Hakimi step at which a zero appears (or the list is empty). -/
noncomputable def havelHakimiZeroStep (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  sInf {i | 0 ∈ havelHakimiStep^[i] (descDegreeSequence G) ∨
    havelHakimiStep^[i] (descDegreeSequence G) = []}

end Definitions

section Tools

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma le_totalDominationNumber {G : SimpleGraph α} {m : ℕ} (hne : ∀ v, ∃ w, G.Adj v w)
    (h : ∀ D : Finset α, IsTotalDominating G (D : Set α) → m ≤ D.card) :
    m ≤ totalDominationNumber G := by
  apply le_csInf
  · exact ⟨_, univ, fun v => by obtain ⟨w, hw⟩ := hne v; exact ⟨w, by simp, hw⟩, rfl⟩
  · rintro n ⟨D, hD, rfl⟩; exact h D hD

/-- Two edges of a matching that share a vertex are equal. -/
lemma matching_edge_unique {G : SimpleGraph α} {M : Subgraph G} (hM : M.IsMatching)
    {e f : Sym2 α} (he : e ∈ M.edgeSet) (hf : f ∈ M.edgeSet) {v : α} (hve : v ∈ e)
    (hvf : v ∈ f) : e = f := by
  obtain ⟨a, rfl⟩ := hve
  obtain ⟨b, rfl⟩ := hvf
  rw [Subgraph.mem_edgeSet] at he hf
  rw [(hM (M.edge_vert he)).unique he hf]

/-- A matching has at most `n / 2` edges. -/
lemma matchingNumber_le_half {G : SimpleGraph α} {m : ℕ} (h : Fintype.card α ≤ 2 * m + 1) :
    matchingNumber G ≤ m := by
  classical
  apply csSup_le
  · exact ⟨_, ⊥, by intro v hv; simp at hv, rfl⟩
  · rintro x ⟨M, hM, rfl⟩
    have hd : (M.edgeSet.toFinset : Set (Sym2 α)).PairwiseDisjoint Sym2.toFinset := by
      intro e he f hf hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hve hvf
      rw [Sym2.mem_toFinset] at hve hvf
      simp only [Set.coe_toFinset] at he hf
      exact hne (matching_edge_unique hM he hf hve hvf)
    have h2 : ∀ e ∈ M.edgeSet.toFinset, e.toFinset.card = 2 := by
      intro e he
      exact Sym2.card_toFinset_of_not_isDiag e
        (G.not_isDiag_of_mem_edgeSet (M.edgeSet_subset (Set.mem_toFinset.1 he)))
    have hc := Finset.card_biUnion (s := M.edgeSet.toFinset) (t := Sym2.toFinset) hd
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hc
    have hle := Finset.card_le_univ (M.edgeSet.toFinset.biUnion Sym2.toFinset)
    have : M.edgeSet.toFinset.card ≤ m := by omega
    exact Nat.cast_le.2 this

/-- A graph on `Fin (n+1)` in which every nonzero vertex has a smaller neighbour is connected. -/
lemma connected_of_parent {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (h : ∀ v, v ≠ 0 → ∃ w, w < v ∧ G.Adj v w) : G.Connected := by
  have h0 : ∀ v, G.Reachable v 0 := by
    intro v
    induction v using WellFoundedLT.induction with
    | _ v ih =>
      by_cases hv : v = 0
      · rw [hv]
      · obtain ⟨w, hw, ha⟩ := h v hv
        exact ha.reachable.trans (ih w hw)
  exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩

lemma step_eq {s t : List ℕ} {d : ℕ} (hs : t.Pairwise (· ≥ ·))
    (hp : ((s.splitAt d).1.map (· - 1) ++ (s.splitAt d).2).Perm t) :
    havelHakimiStep (d :: s) = t := by
  unfold havelHakimiStep
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1) _ hs
    ((List.mergeSort_perm _ _).trans hp)
  simpa using List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
    (by intro a b c; simp; omega) (by intro a b; simp; omega) _

end Tools

/-! ### Conjecture 287 -/

/-- The neighbour of `v ≠ 0` on the way to the centre `0`. -/
def par (v : ℕ) : ℕ := if v % 3 = 1 then 0 else v - 1

/-- A centre `0` with 14 legs `3i+1, 3i+2, 3i+3`. -/
def T : SimpleGraph (Fin 43) where
  Adj x y := (y.val ≠ 0 ∧ x.val = par y.val) ∨ (x.val ≠ 0 ∧ y.val = par x.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel T.Adj := fun x y => inferInstanceAs (Decidable (_ ∨ _))

lemma T_connected : T.Connected :=
  connected_of_parent (n := 42) (by decide +kernel)

lemma T_gt : 28 ≤ totalDominationNumber T := by
  apply le_totalDominationNumber (by decide +kernel)
  intro D hD
  have hb : ∀ i : Fin 14, (⟨3 * i.val + 2, by omega⟩ : Fin 43) ∈ D := by
    intro i
    obtain ⟨w, hw, ha⟩ := hD ⟨3 * i.val + 3, by omega⟩
    have h : ∀ i : Fin 14, ∀ w, T.Adj ⟨3 * i.val + 3, by omega⟩ w →
      w = ⟨3 * i.val + 2, by omega⟩ := by decide +kernel
    rw [← h i w ha]; simpa using hw
  have hac : ∀ i : Fin 14, ∃ w ∈ D, w.val = 3 * i.val + 1 ∨ w.val = 3 * i.val + 3 := by
    intro i
    obtain ⟨w, hw, ha⟩ := hD ⟨3 * i.val + 2, by omega⟩
    have h : ∀ i : Fin 14, ∀ w, T.Adj ⟨3 * i.val + 2, by omega⟩ w →
      w.val = 3 * i.val + 1 ∨ w.val = 3 * i.val + 3 := by decide +kernel
    exact ⟨w, by simpa using hw, h i w ha⟩
  choose w hwD hw using hac
  let g : Fin 14 × Bool → Fin 43 := fun p => if p.2 then w p.1 else ⟨3 * p.1.val + 2, by omega⟩
  have hg : Function.Injective g := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hi := hw i; have hj := hw j
    have hv := congrArg Fin.val h
    cases b <;> cases c <;> simp only [g, ite_true, ite_false, Bool.false_eq_true] at hv <;>
      first
        | (exfalso; omega)
        | (have : i = j := Fin.ext (by omega)
           rw [this])
  have : (univ : Finset (Fin 14 × Bool)).card ≤ D.card :=
    Finset.card_le_card_of_injOn g (by
      rintro ⟨i, b⟩ _
      cases b
      · exact hb i
      · exact hwD i) hg.injOn
  simpa using this

lemma T_degrees : descDegreeSequence T = 14 :: (List.replicate 28 2 ++ List.replicate 14 1) := by
  unfold descDegreeSequence
  have h : (univ.val.map (fun v => T.degree v)) =
      ((14 :: (List.replicate 28 2 ++ List.replicate 14 1) : List ℕ) : Multiset ℕ) := by
    decide +kernel
  rw [h]
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) (by decide +kernel)
  exact Multiset.coe_eq_coe.1 (Multiset.sort_eq _ _)

lemma T_k : havelHakimiZeroStep T ≤ 6 := by
  apply Nat.sInf_le
  left
  rw [T_degrees]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [step_eq (t := List.replicate 14 2 ++ List.replicate 28 1) (by decide +kernel)
    (by decide +kernel)]
  rw [show List.replicate 14 2 ++ List.replicate 28 1 =
    2 :: (List.replicate 13 2 ++ List.replicate 28 1) from rfl,
    step_eq (t := List.replicate 11 2 ++ List.replicate 30 1) (by decide +kernel)
    (by decide +kernel)]
  rw [show List.replicate 11 2 ++ List.replicate 30 1 =
    2 :: (List.replicate 10 2 ++ List.replicate 30 1) from rfl,
    step_eq (t := List.replicate 8 2 ++ List.replicate 32 1) (by decide +kernel)
    (by decide +kernel)]
  rw [show List.replicate 8 2 ++ List.replicate 32 1 =
    2 :: (List.replicate 7 2 ++ List.replicate 32 1) from rfl,
    step_eq (t := List.replicate 5 2 ++ List.replicate 34 1) (by decide +kernel)
    (by decide +kernel)]
  rw [show List.replicate 5 2 ++ List.replicate 34 1 =
    2 :: (List.replicate 4 2 ++ List.replicate 34 1) from rfl,
    step_eq (t := List.replicate 2 2 ++ List.replicate 36 1) (by decide +kernel)
    (by decide +kernel)]
  rw [show List.replicate 2 2 ++ List.replicate 36 1 =
    2 :: (List.replicate 1 2 ++ List.replicate 36 1) from rfl,
    step_eq (t := List.replicate 36 1 ++ [0]) (by decide +kernel)
    (by decide +kernel)]
  simp

/-- **Conjecture 287 of Written on the Wall II is false.** -/
theorem conjecture287_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (totalDominationNumber G : ℝ) ≤ havelHakimiZeroStep G + matchingNumber Gᶜ := by
  intro h
  have h1 := h (Fin 43) T T_connected (by simp)
  have h2 : (28 : ℝ) ≤ totalDominationNumber T := by exact_mod_cast T_gt
  have h3 : (havelHakimiZeroStep T : ℝ) ≤ 6 := by exact_mod_cast T_k
  have h4 : matchingNumber Tᶜ ≤ (21 : ℕ) := matchingNumber_le_half (by simp)
  push_cast at h4
  linarith

/-- The same graph refutes 287 with `μ(G)` in place of `μ(Gᶜ)`. -/
theorem conjecture287_plain_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      (totalDominationNumber G : ℝ) ≤ havelHakimiZeroStep G + matchingNumber G := by
  intro h
  have h1 := h (Fin 43) T T_connected (by simp)
  have h2 : (28 : ℝ) ≤ totalDominationNumber T := by exact_mod_cast T_gt
  have h3 : (havelHakimiZeroStep T : ℝ) ≤ 6 := by exact_mod_cast T_k
  have h4 : matchingNumber T ≤ (21 : ℕ) := matchingNumber_le_half (by simp)
  push_cast at h4
  linarith

end WOWII

#print axioms WOWII.conjecture287_false
#print axioms WOWII.conjecture287_plain_false
