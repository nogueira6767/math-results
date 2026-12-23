import Mathlib

/-!
# Counterexamples to Written on the Wall II, Conjectures 281 and 287

Conjectures of Graffiti.pc, list kept by E. DeLaViña:
https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html

* **281**: for connected `G` on `n > 2` vertices,
  `γ_t(G) ≤ (number of vertices of minimum local independence) + μ(G)`.
* **287**: for connected `G` on `n > 2` vertices, `γ_t(G) ≤ k + μ(Gᶜ)`, where `k` is the first
  Havel-Hakimi step at which a zero appears.

Both are false.

* 281: subdivide every edge of `K₅` once and hang one leaf on one of the five original vertices
  (16 vertices). Then `γ_t = 7`, one vertex attains the minimum local independence, `μ = 5`.
* 287: a centre with 14 legs of length 3 (43 vertices). Then `γ_t = 28`, `k = 6`, and any graph on
  43 vertices has matching number at most 21. So `μ(G)` in place of `μ(Gᶜ)` fails too.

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

/-- Local independence `λ(v)`: the independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

open scoped Classical in
/-- The number of vertices at which `λ` attains its minimum. -/
noncomputable def freqMinLocalIndep (G : SimpleGraph α) : ℕ :=
  (univ.filter fun v => ∀ u, indepNeighborsCard G v ≤ indepNeighborsCard G u).card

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

/-- If every edge meets `C`, the matching number is at most `|C|`. -/
lemma matchingNumber_le_cover {G : SimpleGraph α} (C : Finset α)
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) : matchingNumber G ≤ C.card := by
  classical
  apply csSup_le
  · exact ⟨_, ⊥, by intro v hv; simp at hv, rfl⟩
  · rintro x ⟨M, hM, rfl⟩
    have key : ∀ e ∈ M.edgeSet.toFinset, ∃ v ∈ C, v ∈ e := by
      intro e he
      rw [Set.mem_toFinset] at he
      induction e with
      | _ a b =>
        rcases hC a b (M.adj_sub (Subgraph.mem_edgeSet.1 he)) with h | h
        · exact ⟨a, h, by simp⟩
        · exact ⟨b, h, by simp⟩
    have : M.edgeSet.toFinset.card ≤ C.card := by
      refine Finset.card_le_card_of_forall_subsingleton (fun e v => v ∈ e) key ?_
      rintro v _ e ⟨he, hve⟩ f ⟨hf, hvf⟩
      exact matching_edge_unique hM (Set.mem_toFinset.1 he) (Set.mem_toFinset.1 hf) hve hvf
    exact Nat.cast_le.2 this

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

lemma indepNeighborsCard_le_one {G : SimpleGraph α} {v c : α} (h : ∀ w, G.Adj v w → w = c) :
    indepNeighborsCard G v ≤ 1 := by
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  rw [indepNeighborsCard, ← hs.card_eq, Finset.card_le_one]
  rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _
  rw [Subtype.mk.injEq, h a ha, h b hb]

lemma two_le_indepNeighborsCard {G : SimpleGraph α} {v a b : α} (ha : G.Adj v a)
    (hb : G.Adj v b) (hab : a ≠ b) (hn : ¬ G.Adj a b) : 2 ≤ indepNeighborsCard G v := by
  classical
  have hs : (G.induce (G.neighborSet v)).IsIndepSet
      (({⟨a, ha⟩, ⟨b, hb⟩} : Finset (G.neighborSet v)) : Set (G.neighborSet v)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hn
    · exact fun h => hn h.symm
    · exact absurd rfl hxy
  have := hs.card_le_indepNum
  rwa [Finset.card_pair (fun h => hab (congrArg Subtype.val h))] at this

lemma freqMinLocalIndep_le_one {G : SimpleGraph α} (c : α) (hc : indepNeighborsCard G c ≤ 1)
    (h : ∀ v, v ≠ c → 2 ≤ indepNeighborsCard G v) : freqMinLocalIndep G ≤ 1 := by
  classical
  have hc' : ∀ v, (∀ u, indepNeighborsCard G v ≤ indepNeighborsCard G u) → v = c := by
    intro v hv
    by_contra hne
    have h1 := hv c
    have h2 := h v hne
    omega
  unfold freqMinLocalIndep
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [hc' a (Finset.mem_filter.1 ha).2, hc' b (Finset.mem_filter.1 hb).2]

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

/-! ### Conjecture 281 -/

/-- The ten pairs of `{0,…,4}`, joined to the subdivision vertices `5,…,14`; `15` is a leaf at `0`. -/
def ends : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(0,0)]

/-- `y` is one of the vertices `5,…,15` and `x` is one of its ends. -/
def isEnd (x y : Fin 16) : Bool :=
  decide (5 ≤ y.val) && (decide (x.val = (ends.getD (y.val - 5) (99, 99)).1) ||
    decide (x.val = (ends.getD (y.val - 5) (99, 99)).2))

/-- `K₅` with every edge subdivided once, plus one leaf. -/
def H : SimpleGraph (Fin 16) where
  Adj x y := isEnd x y = true ∨ isEnd y x = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (_ ∨ _))

lemma H_connected : H.Connected := by
  have h0 : ∀ v, H.Reachable v 0 := by
    have h1 : ∀ v : Fin 16, v ≠ 0 → v.val < 5 → ∃ w, H.Adj v w ∧ H.Adj w 0 := by decide +kernel
    have h2 : ∀ v : Fin 16, 5 ≤ v.val → ∃ w : Fin 16, w.val < 5 ∧ H.Adj v w := by decide +kernel
    have h3 : ∀ v : Fin 16, v.val < 5 → H.Reachable v 0 := by
      intro v hv
      by_cases h : v = 0
      · rw [h]
      · obtain ⟨w, a, b⟩ := h1 v h hv
        exact a.reachable.trans b.reachable
    intro v
    by_cases hv : v.val < 5
    · exact h3 v hv
    · obtain ⟨w, hw, a⟩ := h2 v (by omega)
      exact a.reachable.trans (h3 w hw)
  exact ⟨fun u v => (h0 u).trans (h0 v).symm⟩

lemma H_gt : 7 ≤ totalDominationNumber H := by
  apply le_totalDominationNumber (by decide +kernel)
  intro D hD
  let f : Fin 16 → ℕ := fun v => if v ∈ D then 1 else 0
  have hf1 : ∀ v, f v ≤ 1 := by intro v; simp only [f]; split <;> omega
  have hcard : D.card = ∑ v, f v := by simp [f]
  have hdom : ∀ v, 1 ≤ ∑ w, if H.Adj v w then f w else 0 := by
    intro v
    obtain ⟨w, hw, ha⟩ := hD v
    calc 1 = (if H.Adj v w then f w else 0) := by
            rw [ite_eq_left ha]; simp only [f]; rw [ite_eq_left (by simpa using hw)]
      _ ≤ _ := Finset.single_le_sum (f := fun w => if H.Adj v w then f w else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ w)
  have e : ∀ v, (∑ w, if H.Adj v w then f w else 0) = ∑ w ∈ univ.filter (H.Adj v), f w := by
    intro v; rw [Finset.sum_filter]
  have c0 := hdom 0; have c1 := hdom 1; have c2 := hdom 2; have c3 := hdom 3
  have c4 := hdom 4; have c5 := hdom 5; have c6 := hdom 6; have c7 := hdom 7
  have c8 := hdom 8; have c9 := hdom 9; have c10 := hdom 10; have c11 := hdom 11
  have c12 := hdom 12; have c13 := hdom 13; have c14 := hdom 14; have c15 := hdom 15
  rw [e, show univ.filter (H.Adj 0) = {5,6,7,8,15} by decide +kernel] at c0
  rw [e, show univ.filter (H.Adj 1) = {5,9,10,11} by decide +kernel] at c1
  rw [e, show univ.filter (H.Adj 2) = {6,9,12,13} by decide +kernel] at c2
  rw [e, show univ.filter (H.Adj 3) = {7,10,12,14} by decide +kernel] at c3
  rw [e, show univ.filter (H.Adj 4) = {8,11,13,14} by decide +kernel] at c4
  rw [e, show univ.filter (H.Adj 9) = {1,2} by decide +kernel] at c9
  rw [e, show univ.filter (H.Adj 10) = {1,3} by decide +kernel] at c10
  rw [e, show univ.filter (H.Adj 11) = {1,4} by decide +kernel] at c11
  rw [e, show univ.filter (H.Adj 12) = {2,3} by decide +kernel] at c12
  rw [e, show univ.filter (H.Adj 13) = {2,4} by decide +kernel] at c13
  rw [e, show univ.filter (H.Adj 14) = {3,4} by decide +kernel] at c14
  rw [e, show univ.filter (H.Adj 15) = {0} by decide +kernel] at c15
  have hX : 4 ≤ f 0 + f 1 + f 2 + f 3 + f 4 := by
    have := hf1 1; have := hf1 2; have := hf1 3; have := hf1 4
    simp at c9 c10 c11 c12 c13 c14 c15
    omega
  have hY : 3 ≤ f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
    simp at c0 c1 c2 c3 c4
    omega
  rw [hcard]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change 7 ≤ f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 +
    (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + 0)))))))))))))))
  omega

lemma H_mu : matchingNumber H ≤ 5 := by
  have := matchingNumber_le_cover (G := H) {0, 1, 2, 3, 4} (by decide +kernel)
  simpa using this

lemma H_other : ∀ v : Fin 16, v ≠ 15 → ∃ a b, H.Adj v a ∧ H.Adj v b ∧ a ≠ b ∧ ¬ H.Adj a b := by
  decide +kernel

lemma H_leaf : ∀ w, H.Adj 15 w → w = 0 := by decide +kernel

lemma H_freq : freqMinLocalIndep H ≤ 1 :=
  freqMinLocalIndep_le_one 15 (indepNeighborsCard_le_one H_leaf) fun v hv => by
    obtain ⟨a, b, ha, hb, hab, hn⟩ := H_other v hv
    exact two_le_indepNeighborsCard ha hb hab hn

/-- **Conjecture 281 of Written on the Wall II is false.** -/
theorem conjecture281_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α),
      G.Connected → 2 < Fintype.card α →
      (totalDominationNumber G : ℝ) ≤ freqMinLocalIndep G + matchingNumber G := by
  intro h
  have h1 := h (Fin 16) H H_connected (by simp)
  have h2 : (7 : ℝ) ≤ totalDominationNumber H := by exact_mod_cast H_gt
  have h3 : (freqMinLocalIndep H : ℝ) ≤ 1 := by exact_mod_cast H_freq
  have h4 := H_mu
  linarith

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

#print axioms WOWII.conjecture281_false
#print axioms WOWII.conjecture287_false
#print axioms WOWII.conjecture287_plain_false
