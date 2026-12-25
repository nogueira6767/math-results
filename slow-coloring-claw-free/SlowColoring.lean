import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slow coloring equals the chromatic sum on claw-free graphs

A Lean proof of a theorem of Dylan Ireland, "Slow coloring of k-trees and of claw-free graphs",
Hexagon 2612.07336. Ireland describes the argument as a variant of one by J. Graves (2022).

It gives Conjectures 3.10, 3.11 and 3.12 of Mahoney and Rose, "Slow Coloring of Ferrers Rook
Graphs", arXiv:2612.32287, as Ireland also shows.
-/

open Finset

namespace SlowColoring

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `I` is an independent set of `G`. -/
def Indep (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- No vertex has three pairwise nonadjacent neighbours. -/
def ClawFree (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b ≠ c → b ≠ d → c ≠ d →
    G.Adj b c ∨ G.Adj b d ∨ G.Adj c d

/-- The value of the slow-coloring game when the set of uncolored vertices is `U`.
Lister marks `M ⊆ U` and scores `|M|`; Painter colors a nonempty independent `I ⊆ M`.
(`M = ∅` contributes `0`, because the infimum of the empty set of naturals is `0`.) -/
noncomputable def slow (G : SimpleGraph V) (U : Finset V) : ℕ :=
  U.powerset.sup fun M => M.card +
    sInf {n | ∃ I : Finset V, ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧ Indep G I,
      n = slow G (U \ I)}
termination_by U.card
decreasing_by
  obtain ⟨h1, h2, h3, -⟩ := _h
  exact Finset.card_lt_card (Finset.sdiff_ssubset (h1.trans h2) h3)

/-- `φ` is a proper coloring of `G[U]` with positive integers. -/
def Proper (G : SimpleGraph V) (U : Finset V) (φ : V → ℕ) : Prop :=
  (∀ v ∈ U, 1 ≤ φ v) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → φ u ≠ φ v

/-- The chromatic sum of `G[U]`. -/
noncomputable def chromSum (G : SimpleGraph V) (U : Finset V) : ℕ :=
  sInf {n | ∃ φ : V → ℕ, Proper G U φ ∧ n = ∑ v ∈ U, φ v}

lemma chromSum_le {G : SimpleGraph V} {U : Finset V} {φ : V → ℕ} (h : Proper G U φ) :
    chromSum G U ≤ ∑ v ∈ U, φ v := Nat.sInf_le ⟨φ, h, rfl⟩

lemma exists_chromSum (G : SimpleGraph V) (U : Finset V) :
    ∃ φ : V → ℕ, Proper G U φ ∧ chromSum G U = ∑ v ∈ U, φ v := by
  have hne : {n | ∃ φ : V → ℕ, Proper G U φ ∧ n = ∑ v ∈ U, φ v}.Nonempty := by
    refine ⟨_, fun v => (Fintype.equivFin V v : ℕ) + 1, ⟨fun v _ => by simp, ?_⟩, rfl⟩
    intro u _ v _ huv he
    apply G.ne_of_adj huv
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    simpa using he
  exact Nat.sInf_mem hne

/-! ### The exchange step -/

/-- The graph on `V` whose edges are the edges of `G` inside `X ∪ C`. -/
def inside (G : SimpleGraph V) (X C : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ X ∪ C ∧ v ∈ X ∪ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

lemma three_nbrs {G : SimpleGraph V} (hG : ClawFree G) {D : Finset V} (hD : Indep G D)
    (a : V) {N : Finset V} (hN : ∀ v ∈ N, v ∈ D ∧ G.Adj a v) : N.card ≤ 2 := by
  by_contra hlt
  obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.1 (not_le.1 hlt)
  rcases hG a b c d (hN b hb).2 (hN c hc).2 (hN d hd).2 hbc hbd hcd with h | h | h
  · exact hD _ (hN b hb).1 _ (hN c hc).1 h
  · exact hD _ (hN b hb).1 _ (hN d hd).1 h
  · exact hD _ (hN c hc).1 _ (hN d hd).1 h

open Classical in
/-- In each component, the `C`-side has at most one vertex more than the `X`-side. -/
lemma component_card {G : SimpleGraph V} (hG : ClawFree G) {X C : Finset V}
    (hX : Indep G X) (hC : Indep G C) (hXC : Disjoint X C)
    (H : SimpleGraph V) (hH : H = inside G X C) (K : H.ConnectedComponent) :
    (C.filter fun v => H.connectedComponentMk v = K).card ≤
      (X.filter fun v => H.connectedComponentMk v = K).card + 1 := by
  have hadj : ∀ u v, H.Adj u v → G.Adj u v ∧ u ∈ X ∪ C ∧ v ∈ X ∪ C := by
    subst hH; exact fun _ _ h => h
  by_cases hsmall : (C.filter fun v => H.connectedComponentMk v = K).card = 0
  · omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hsmall)
  rw [Finset.mem_filter] at hc0
  -- every vertex of `K` lies in `X ∪ C`
  have hmem : ∀ v, H.connectedComponentMk v = K → v ∈ X ∪ C := by
    intro v hv
    by_cases hvc : v = c0
    · subst hvc; exact Finset.mem_union_right _ hc0.1
    · have hr : H.Reachable v c0 := SimpleGraph.ConnectedComponent.exact (hv.trans hc0.2.symm)
      obtain ⟨w⟩ := hr
      cases w with
      | nil => exact absurd rfl hvc
      | cons h _ => exact (hadj _ _ h).2.1
  let T := K.toSimpleGraph
  have hconn : T.Connected := K.connected_toSimpleGraph
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  let s : Finset K := Finset.univ.filter fun v => (v : V) ∈ X
  let t : Finset K := Finset.univ.filter fun v => (v : V) ∈ C
  have hbip : T.IsBipartiteWith (s : Set K) (t : Set K) := by
    constructor
    · rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro v h1 h2
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Finset.disjoint_left.1 hXC h1 h2
    · intro v w hvw
      have hvw' : H.Adj v w := hvw
      obtain ⟨hg, hv, hw⟩ := hadj _ _ hvw'
      simp only [s, t, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rcases Finset.mem_union.1 hv with hv | hv <;> rcases Finset.mem_union.1 hw with hw | hw
      · exact absurd hg (hX _ hv _ hw)
      · exact Or.inl ⟨hv, hw⟩
      · exact Or.inr ⟨hv, hw⟩
      · exact absurd hg (hC _ hv _ hw)
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
  have hdeg : ∀ v ∈ s, T.degree v ≤ 2 := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : ((T.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩).card ≤ 2 := by
      apply three_nbrs hG hC (v : V)
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_map.1 hw
      rw [SimpleGraph.mem_neighborFinset] at hw'
      have h' := hadj v w' hw'
      have hvX : (v : V) ∈ X := (Finset.mem_filter.1 hv).2
      refine ⟨?_, h'.1⟩
      rcases Finset.mem_union.1 h'.2.2 with h | h
      · exact absurd h'.1 (hX _ hvX _ h)
      · exact h
    simpa using this
  have hedges : T.edgeFinset.card ≤ 2 * s.card := by
    rw [← hsum]
    calc ∑ v ∈ s, T.degree v ≤ ∑ _v ∈ s, 2 := Finset.sum_le_sum hdeg
      _ = 2 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hs : s.card = (X.filter fun v => H.connectedComponentMk v = K).card := by
    apply Finset.card_bij (fun (v : K) _ => (v : V))
    · intro v hv
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, v.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.1 hb).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).1⟩, rfl⟩
  have ht : t.card = (C.filter fun v => H.connectedComponentMk v = K).card := by
    apply Finset.card_bij (fun (v : K) _ => (v : V))
    · intro v hv
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).2, v.2⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.1 hb).2⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hb).1⟩, rfl⟩
  have hst : Disjoint s t := Finset.disjoint_coe.1 hbip.disjoint
  have hall : Nat.card K = s.card + t.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_union_of_disjoint hst]
    congr 1
    ext v
    simp only [s, t, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact Finset.mem_union.1 (hmem v v.2)
  have he : Nat.card T.edgeSet = T.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  rw [hall, he] at hcard
  omega

open Classical in
/-- The exchange step, for any labelling `κ` of the vertices that is constant along the
edges inside `X ∪ C` and whose classes satisfy the bound of `component_card`. -/
lemma exchange_aux {ι : Type*} [Fintype ι] {G : SimpleGraph V} {X C M : Finset V}
    (hX : Indep G X) (hC : Indep G C) (hXM : X ⊆ M) (κ : V → ι)
    (hκ : ∀ u v, u ∈ X ∪ C → v ∈ X ∪ C → G.Adj u v → κ u = κ v)
    (hcomp : ∀ K, (C.filter fun v => κ v = K).card ≤ (X.filter fun v => κ v = K).card + 1) :
    ∃ X' C' : Finset V, Disjoint X' C' ∧ X' ∪ C' = X ∪ C ∧ Indep G X' ∧ Indep G C' ∧
      X' ⊆ M ∧ (C ∩ M).card ≤ X'.card := by
  obtain ⟨sw, hsw⟩ : ∃ sw : ι → Prop, ∀ K, sw K ↔ ((∀ v ∈ C, κ v = K → v ∈ M) ∧
      (X.filter fun v => κ v = K).card < (C.filter fun v => κ v = K).card) := ⟨_, fun _ => Iff.rfl⟩
  refine ⟨(X ∪ C).filter fun v => (sw (κ v) ∧ v ∈ C) ∨ (¬ sw (κ v) ∧ v ∈ X),
    (X ∪ C).filter fun v => ¬ ((sw (κ v) ∧ v ∈ C) ∨ (¬ sw (κ v) ∧ v ∈ X)),
    Finset.disjoint_filter_filter_not _ _ _, Finset.filter_union_filter_not_eq _ _,
    ?_, ?_, ?_, ?_⟩
  · intro u hu v hv h
    rw [Finset.mem_filter] at hu hv
    have hk := hκ u v hu.1 hv.1 h
    rcases hu.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hv.2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact hC _ b _ d h
    · exact c (hk ▸ a)
    · exact a (hk ▸ c)
    · exact hX _ b _ d h
  · intro u hu v hv h
    rw [Finset.mem_filter, Finset.mem_union] at hu hv
    have hk := hκ u v (Finset.mem_union.2 hu.1) (Finset.mem_union.2 hv.1) h
    have key : ∀ w, (w ∈ X ∨ w ∈ C) → ¬ ((sw (κ w) ∧ w ∈ C) ∨ (¬ sw (κ w) ∧ w ∈ X)) →
        (sw (κ w) ∧ w ∈ X) ∨ (¬ sw (κ w) ∧ w ∈ C) := by
      intro w; tauto
    rcases key u hu.1 hu.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases key v hv.1 hv.2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact hX _ b _ d h
    · exact c (hk ▸ a)
    · exact a (hk ▸ c)
    · exact hC _ b _ d h
  · intro v hv
    rcases (Finset.mem_filter.1 hv).2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact ((hsw _).1 a).1 v b rfl
    · exact hXM b
  · rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ) (fun _ _ => by simp),
      Finset.card_eq_sum_card_fiberwise (s := Finset.filter _ _) (f := κ) (t := Finset.univ)
        (fun _ _ => by simp)]
    apply Finset.sum_le_sum
    intro K _
    by_cases hK : sw K
    · apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union] at hv ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hv
      exact ⟨⟨Or.inr h1, Or.inl ⟨h3 ▸ hK, h1⟩⟩, h3⟩
    · have h1 : (X.filter fun v => κ v = K).card ≤
          (((X ∪ C).filter fun v => (sw (κ v) ∧ v ∈ C) ∨ (¬ sw (κ v) ∧ v ∈ X)).filter
            fun v => κ v = K).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
        exact ⟨⟨Or.inl hv.1, Or.inr ⟨hv.2 ▸ hK, hv.1⟩⟩, hv.2⟩
      refine le_trans ?_ h1
      by_cases hall : ∀ v ∈ C, κ v = K → v ∈ M
      · have : ¬ (X.filter fun v => κ v = K).card < (C.filter fun v => κ v = K).card :=
          fun h => hK ((hsw K).2 ⟨hall, h⟩)
        refine le_trans (Finset.card_le_card ?_) (not_lt.1 this)
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_inter] at hv ⊢
        exact ⟨hv.1.1, hv.2⟩
      · push Not at hall
        obtain ⟨w, hwC, hwK, hwM⟩ := hall
        have hlt : ((C ∩ M).filter fun v => κ v = K).card < (C.filter fun v => κ v = K).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨w, Finset.mem_filter.2 ⟨hwC, hwK⟩, ?_⟩
            simp [hwM]
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_inter] at hv ⊢
            exact ⟨hv.1.1, hv.2⟩
        have := hcomp K
        omega

open Classical in
/-- The exchange step of the proof. -/
lemma exchange {G : SimpleGraph V} (hG : ClawFree G) {X C M : Finset V}
    (hX : Indep G X) (hC : Indep G C) (hXC : Disjoint X C) (hXM : X ⊆ M) :
    ∃ X' C' : Finset V, Disjoint X' C' ∧ X' ∪ C' = X ∪ C ∧ Indep G X' ∧ Indep G C' ∧
      X' ⊆ M ∧ (C ∩ M).card ≤ X'.card := by
  have : Fintype (inside G X C).ConnectedComponent := Fintype.ofFinite _
  exact exchange_aux hX hC hXM (inside G X C).connectedComponentMk
    (fun _ _ hu hv h => SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (G := inside G X C) ⟨h, hu, hv⟩))
    (fun K => component_card hG hX hC hXC _ rfl K)

/-- Painter's move: given a proper coloring of `U` and a marked set `M ⊆ U`, there is an
independent `I ⊆ M` and a proper coloring of `U \ I` whose sum is smaller by at least `|M|`. -/
lemma painter {G : SimpleGraph V} (hG : ClawFree G) (t : ℕ) :
    ∀ (U M : Finset V) (φ : V → ℕ), Proper G U φ → (∀ v ∈ U, φ v ≤ t) → M ⊆ U →
    ∃ (I : Finset V) (ψ : V → ℕ), I ⊆ M ∧ Indep G I ∧ Proper G (U \ I) ψ ∧
      ∑ v ∈ U \ I, ψ v + M.card ≤ ∑ v ∈ U, φ v := by
  induction t with
  | zero =>
    intro U M φ hφ hb hM
    have hU : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have := hφ.1 v hv; have := hb v hv; omega
    subst hU
    have hM' : M = ∅ := Finset.subset_empty.1 hM
    subst hM'
    exact ⟨∅, φ, by simp, by intro u hu; simp at hu, by simpa using hφ, by simp⟩
  | succ t ih =>
    intro U M φ hφ hb hM
    let C := U.filter fun v => φ v = 1
    let U' := U.filter fun v => ¬ φ v = 1
    have hU : C ∪ U' = U := Finset.filter_union_filter_not_eq _ _
    have hCU : Disjoint C U' := Finset.disjoint_filter_filter_not _ _ _
    have h2 : ∀ v ∈ U', 2 ≤ φ v := by
      intro v hv
      have h := Finset.mem_filter.1 hv
      have := hφ.1 v h.1
      have := h.2
      omega
    have hφ' : Proper G U' (fun v => φ v - 1) := by
      refine ⟨fun v hv => by have := h2 v hv; change 1 ≤ φ v - 1; omega, ?_⟩
      intro u hu v hv huv he
      have h1 := h2 u hu
      have h3 := h2 v hv
      simp only at he
      exact hφ.2 u (Finset.mem_filter.1 hu).1 v (Finset.mem_filter.1 hv).1 huv (by omega)
    obtain ⟨J, ψ, hJM, hJ, hψ, hsum⟩ := ih U' (M ∩ U') (fun v => φ v - 1) hφ'
      (fun v hv => by have := hb v (Finset.mem_filter.1 hv).1; omega)
      Finset.inter_subset_right
    have hC : Indep G C := by
      intro u hu v hv huv
      have h1 := Finset.mem_filter.1 hu
      have h3 := Finset.mem_filter.1 hv
      exact hφ.2 u h1.1 v h3.1 huv (h1.2.trans h3.2.symm)
    have hJU' : J ⊆ U' := hJM.trans Finset.inter_subset_right
    have hJC : Disjoint J C := (Finset.disjoint_of_subset_right hJU' hCU).symm
    obtain ⟨X', C', hd, hun, hiX, hiC, hXM, hcard⟩ :=
      exchange hG hJ hC hJC (hJM.trans Finset.inter_subset_left)
    let W := U' \ J
    have hXC' : ∀ v, v ∈ X' ∪ C' ↔ v ∈ J ∨ v ∈ C := by intro v; rw [hun, Finset.mem_union]
    have hWd : Disjoint (X' ∪ C') W := by
      rw [hun, Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_sdiff, Finset.disjoint_of_subset_right Finset.sdiff_subset hCU⟩
    have hrest : U \ X' = C' ∪ W := by
      have hUU : U = (X' ∪ C') ∪ W := by
        rw [hun, ← hU]
        ext v
        simp only [W, Finset.mem_union, Finset.mem_sdiff]
        have := @hJU' v
        tauto
      rw [hUU]
      ext v
      have h1 : v ∈ X' → v ∉ C' := fun h => Finset.disjoint_left.1 hd h
      have h3 : v ∈ X' ∪ C' → v ∉ W := fun h => Finset.disjoint_left.1 hWd h
      simp only [Finset.mem_union, Finset.mem_sdiff] at h3 ⊢
      tauto
    have hCW : Disjoint C' W := Finset.disjoint_of_subset_left Finset.subset_union_right hWd
    let χ : V → ℕ := fun v => if v ∈ C' then 1 else ψ v + 1
    have hχW : ∀ v ∈ W, χ v = ψ v + 1 := by
      intro v hv
      simp only [χ]
      rw [ite_eq_right (fun h => Finset.disjoint_left.1 hCW h hv)]
    have hχC : ∀ v ∈ C', χ v = 1 := fun v hv => by simp only [χ]; rw [ite_eq_left hv]
    refine ⟨X', χ, hXM, hiX, ?_, ?_⟩
    · rw [hrest]
      refine ⟨fun v _ => by simp only [χ]; split_ifs <;> omega, ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
      · exact absurd huv (hiC u hu v hv)
      · rw [hχC u hu, hχW v hv]; have := hψ.1 v hv; omega
      · rw [hχC v hv, hχW u hu]; have := hψ.1 u hu; omega
      · rw [hχW u hu, hχW v hv]
        have := hψ.2 u hu v hv huv
        omega
    · rw [hrest, Finset.sum_union hCW, Finset.sum_congr rfl hχC, Finset.sum_congr rfl hχW,
        Finset.sum_add_distrib]
      have e1 : ∑ v ∈ U, φ v = C.card + (∑ v ∈ U', (φ v - 1) + U'.card) := by
        rw [← hU, Finset.sum_union hCU]
        congr 1
        · rw [Finset.card_eq_sum_ones]
          exact Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2
        · rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v hv => by have := h2 v hv; omega
      have e2 : X'.card + C'.card = J.card + C.card := by
        rw [← Finset.card_union_of_disjoint hd, hun, Finset.card_union_of_disjoint hJC]
      have e3 : W.card + J.card = U'.card := Finset.card_sdiff_add_card_eq_card hJU'
      have e4 : M.card = (C ∩ M).card + (M ∩ U').card := by
        rw [Finset.inter_comm C M, ← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
          hU, Finset.inter_eq_left.2 hM]
        exact Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hCU)
      rw [e1, e4]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      change ∑ v ∈ W, ψ v + _ ≤ _ at hsum
      omega

/-- Upper bound: on claw-free graphs Painter can hold the score to the chromatic sum. -/
theorem slow_le_chromSum {G : SimpleGraph V} (hG : ClawFree G) (U : Finset V) :
    slow G U ≤ chromSum G U := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rw [slow]
    apply Finset.sup_le
    intro M hM
    rw [Finset.mem_powerset] at hM
    obtain ⟨φ, hφ, hsum⟩ := exists_chromSum G U
    obtain ⟨I, ψ, hIM, hI, hψ, hle⟩ := painter hG (U.sup φ) U M φ hφ
      (fun v hv => Finset.le_sup hv) hM
    have hc := chromSum_le hψ
    rcases M.eq_empty_or_nonempty with rfl | hMne
    · have : {n | ∃ I : Finset V, ∃ _h : I ⊆ (∅ : Finset V) ∧ (∅ : Finset V) ⊆ U ∧
          I.Nonempty ∧ Indep G I, n = slow G (U \ I)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro n ⟨I, ⟨h1, -, h3, -⟩, -⟩
        rw [Finset.subset_empty.1 h1] at h3
        exact Finset.not_nonempty_empty h3
      rw [this]; simp
    · have hIne : I.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        rintro rfl
        rw [Finset.sdiff_empty] at hle hc
        have := Finset.card_pos.2 hMne
        omega
      have hlt : (U \ I).card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset (hIM.trans hM) hIne)
      have h1 := ih _ hlt (U \ I) rfl
      have h2 : sInf {n | ∃ I : Finset V, ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧ Indep G I,
          n = slow G (U \ I)} ≤ slow G (U \ I) := Nat.sInf_le ⟨I, ⟨hIM, hM, hIne, hI⟩, rfl⟩
      omega

/-- Lower bound, for every graph: Lister marks all uncolored vertices each round. -/
theorem chromSum_le_slow (G : SimpleGraph V) (U : Finset V) : chromSum G U ≤ slow G U := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · have : Proper G ∅ (fun _ => 1) := ⟨by simp, by simp⟩
      have := chromSum_le this
      simp at this
      omega
    · rw [slow]
      refine le_trans ?_ (Finset.le_sup (f := fun M => M.card + sInf {n | ∃ I : Finset V,
        ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧ Indep G I, n = slow G (U \ I)})
        (Finset.mem_powerset_self U))
      have hne : {n | ∃ I : Finset V, ∃ _h : I ⊆ U ∧ U ⊆ U ∧ I.Nonempty ∧ Indep G I,
          n = slow G (U \ I)}.Nonempty := by
        obtain ⟨u, hu⟩ := hUne
        refine ⟨_, {u}, ⟨by simpa using hu, Finset.Subset.refl _, by simp, ?_⟩, rfl⟩
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact G.ne_of_adj hab rfl
      obtain ⟨I, ⟨hIU, -, hIne, hI⟩, hval⟩ := Nat.sInf_mem hne
      rw [hval]
      have hlt : (U \ I).card < n := by
        rw [← hn]; exact Finset.card_lt_card (Finset.sdiff_ssubset hIU hIne)
      have h1 := ih _ hlt (U \ I) rfl
      obtain ⟨φ, hφ, hsum⟩ := exists_chromSum G (U \ I)
      have hp : Proper G U (fun v => if v ∈ I then 1 else φ v + 1) := by
        refine ⟨fun v _ => by simp only; split_ifs <;> omega, ?_⟩
        intro u hu v hv huv
        simp only
        by_cases h3 : u ∈ I <;> by_cases h4 : v ∈ I
        · exact absurd huv (hI u h3 v h4)
        · have := hφ.1 v (Finset.mem_sdiff.2 ⟨hv, h4⟩)
          rw [ite_eq_left h3, ite_eq_right h4]; omega
        · have := hφ.1 u (Finset.mem_sdiff.2 ⟨hu, h3⟩)
          rw [ite_eq_right h3, ite_eq_left h4]; omega
        · have := hφ.2 u (Finset.mem_sdiff.2 ⟨hu, h3⟩) v (Finset.mem_sdiff.2 ⟨hv, h4⟩) huv
          rw [ite_eq_right h3, ite_eq_right h4]; omega
      have h5 := chromSum_le hp
      have h6 : ∑ v ∈ U, (if v ∈ I then 1 else φ v + 1) = U.card + ∑ v ∈ U \ I, φ v := by
        rw [← Finset.sum_sdiff hIU]
        have a1 : ∑ v ∈ U \ I, (if v ∈ I then 1 else φ v + 1) = ∑ v ∈ U \ I, (φ v + 1) :=
          Finset.sum_congr rfl fun v hv => by rw [ite_eq_right (Finset.mem_sdiff.1 hv).2]
        have a2 : ∑ v ∈ I, (if v ∈ I then 1 else φ v + 1) = ∑ _v ∈ I, 1 :=
          Finset.sum_congr rfl fun v hv => by rw [ite_eq_left hv]
        rw [a1, a2, Finset.sum_add_distrib, ← Finset.card_sdiff_add_card_eq_card hIU]
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        omega
      omega

/-- **Main theorem.** The slow-coloring value of a claw-free graph is its chromatic sum. -/
theorem slow_eq_chromSum {G : SimpleGraph V} (hG : ClawFree G) :
    slow G Finset.univ = chromSum G Finset.univ :=
  le_antisymm (slow_le_chromSum hG _) (chromSum_le_slow G _)

/-! ### Rook graphs -/

/-- The rook graph on a set `B` of cells of an `m × n` board: two cells are adjacent
when they are different and share a row or a column. -/
def rook {m n : ℕ} (B : Finset (Fin m × Fin n)) : SimpleGraph B where
  Adj p q := p ≠ q ∧ (p.1.1 = q.1.1 ∨ p.1.2 = q.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma rook_clawFree {m n : ℕ} (B : Finset (Fin m × Fin n)) : ClawFree (rook B) := by
  rintro a b c d ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ hbc hbd hcd
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact Or.inl ⟨hbc, Or.inl (h1.symm.trans h2)⟩
  · exact Or.inl ⟨hbc, Or.inl (h1.symm.trans h2)⟩
  · exact Or.inr (Or.inl ⟨hbd, Or.inl (h1.symm.trans h3)⟩)
  · exact Or.inr (Or.inr ⟨hcd, Or.inr (h2.symm.trans h3)⟩)
  · exact Or.inr (Or.inr ⟨hcd, Or.inl (h2.symm.trans h3)⟩)
  · exact Or.inr (Or.inl ⟨hbd, Or.inr (h1.symm.trans h3)⟩)
  · exact Or.inl ⟨hbc, Or.inr (h1.symm.trans h2)⟩
  · exact Or.inl ⟨hbc, Or.inr (h1.symm.trans h2)⟩

/-- Rook graphs on any set of cells. Ferrers boards give Conjecture 3.12, and the full
board gives the first equality of Conjecture 3.10. -/
theorem slow_rook {m n : ℕ} (B : Finset (Fin m × Fin n)) :
    slow (rook B) Finset.univ = chromSum (rook B) Finset.univ :=
  slow_eq_chromSum (rook_clawFree B)

/-! ### The values in Conjectures 3.10 and 3.11 -/

/-- Adding edges can only help Lister. -/
theorem slow_mono {G G' : SimpleGraph V} (h : ∀ u v, G.Adj u v → G'.Adj u v) (U : Finset V) :
    slow G U ≤ slow G' U := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rw [slow]
    apply Finset.sup_le
    intro M hM
    rcases M.eq_empty_or_nonempty with rfl | hMne
    · have : {n | ∃ I : Finset V, ∃ _h : I ⊆ (∅ : Finset V) ∧ (∅ : Finset V) ⊆ U ∧
          I.Nonempty ∧ Indep G I, n = slow G (U \ I)} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro n ⟨I, ⟨h1, -, h3, -⟩, -⟩
        rw [Finset.subset_empty.1 h1] at h3
        exact Finset.not_nonempty_empty h3
      rw [this]; simp
    · have hMU := Finset.mem_powerset.1 hM
      have hne : {n | ∃ I : Finset V, ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧ Indep G' I,
          n = slow G' (U \ I)}.Nonempty := by
        obtain ⟨u, hu⟩ := hMne
        refine ⟨_, {u}, ⟨by simpa using hu, hMU, by simp, ?_⟩, rfl⟩
        intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact G'.ne_of_adj hab rfl
      obtain ⟨I, ⟨hIM, -, hIne, hI⟩, hval⟩ := Nat.sInf_mem hne
      have hlt : (U \ I).card < n := by
        rw [← hn]; exact Finset.card_lt_card (Finset.sdiff_ssubset (hIM.trans hMU) hIne)
      have h1 := ih _ hlt (U \ I) rfl
      have h2 : sInf {n | ∃ I : Finset V, ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧ Indep G I,
          n = slow G (U \ I)} ≤ slow G (U \ I) :=
        Nat.sInf_le ⟨I, ⟨hIM, hMU, hIne, fun u hu v hv huv => hI u hu v hv (h u v huv)⟩, rfl⟩
      have h3 : M.card + sInf {n | ∃ I : Finset V, ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧
          Indep G' I, n = slow G' (U \ I)} ≤ slow G' U := by
        rw [slow]
        exact Finset.le_sup (f := fun M => M.card + sInf {n | ∃ I : Finset V,
          ∃ _h : I ⊆ M ∧ M ⊆ U ∧ I.Nonempty ∧ Indep G' I, n = slow G' (U \ I)}) hM
      omega

/-- The product `H □ K_n` for a graph `H` on `m` vertices. -/
def prodK {m : ℕ} (H : SimpleGraph (Fin m)) (n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (H.Adj p.1 q.1 ∧ p.2 = q.2)
  symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 rfl) (fun h => H.ne_of_adj h.1 rfl)⟩

lemma prodK_top_clawFree (m n : ℕ) : ClawFree (prodK (⊤ : SimpleGraph (Fin m)) n) := by
  have key : ∀ p q : Fin m × Fin n, p ≠ q → (p.1 = q.1 ∨ p.2 = q.2) →
      (prodK (⊤ : SimpleGraph (Fin m)) n).Adj p q := by
    intro p q hne h
    by_cases h1 : p.1 = q.1
    · exact Or.inl ⟨h1, fun h2 => hne (Prod.ext h1 h2)⟩
    · exact Or.inr ⟨(SimpleGraph.top_adj _ _).2 h1, h.resolve_left h1⟩
  have hs : ∀ p q : Fin m × Fin n, (prodK (⊤ : SimpleGraph (Fin m)) n).Adj p q →
      p.1 = q.1 ∨ p.2 = q.2 := fun p q h => h.imp (fun h => h.1) (fun h => h.2)
  intro a b c d h1 h2 h3 hbc hbd hcd
  rcases hs _ _ h1 with h1 | h1 <;> rcases hs _ _ h2 with h2 | h2 <;>
    rcases hs _ _ h3 with h3 | h3
  · exact Or.inl (key _ _ hbc (Or.inl (h1.symm.trans h2)))
  · exact Or.inl (key _ _ hbc (Or.inl (h1.symm.trans h2)))
  · exact Or.inr (Or.inl (key _ _ hbd (Or.inl (h1.symm.trans h3))))
  · exact Or.inr (Or.inr (key _ _ hcd (Or.inr (h2.symm.trans h3))))
  · exact Or.inr (Or.inr (key _ _ hcd (Or.inl (h2.symm.trans h3))))
  · exact Or.inr (Or.inl (key _ _ hbd (Or.inr (h1.symm.trans h3))))
  · exact Or.inl (key _ _ hbc (Or.inr (h1.symm.trans h2)))
  · exact Or.inl (key _ _ hbc (Or.inr (h1.symm.trans h2)))

/-- Distinct positive integers have sum at least `1 + 2 + ⋯ + k`. -/
lemma sum_distinct (s : Finset ℕ) : (∀ x ∈ s, 1 ≤ x) → s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    intro hpos
    have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have h1 := ih fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have h2 : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Ico 1 a := fun x hx =>
        Finset.mem_Ico.2 ⟨hpos x (Finset.mem_insert_of_mem hx), hlt x hx⟩
      have h3 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h3
      have := hpos a (Finset.mem_insert_self _ _)
      omega
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    nlinarith

/-- `2 Σ(H □ K_n) ≥ m n (n+1)`: each copy of `K_n` needs distinct colors. -/
lemma le_chromSum_prodK {m : ℕ} (H : SimpleGraph (Fin m)) (n : ℕ) :
    m * (n * (n + 1)) ≤ 2 * chromSum (prodK H n) Finset.univ := by
  obtain ⟨φ, hφ, hsum⟩ := exists_chromSum (prodK H n) Finset.univ
  rw [hsum, Fintype.sum_prod_type, Finset.mul_sum]
  have hrow : ∀ i : Fin m, n * (n + 1) ≤ 2 * ∑ j : Fin n, φ (i, j) := by
    intro i
    have hinj : Function.Injective fun j : Fin n => φ (i, j) := by
      intro j k h
      by_contra hne
      exact hφ.2 (i, j) (Finset.mem_univ _) (i, k) (Finset.mem_univ _) (Or.inl ⟨rfl, hne⟩) h
    have h := sum_distinct (Finset.univ.image fun j : Fin n => φ (i, j)) (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact hφ.1 _ (Finset.mem_univ _))
    rw [Finset.card_image_of_injective _ hinj, Finset.sum_image (fun _ _ _ _ h => hinj h)] at h
    simpa using h
  calc m * (n * (n + 1)) = ∑ _i : Fin m, n * (n + 1) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

lemma sum_range_two (k : ℕ) : (∑ x ∈ Finset.range k, x) * 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; ring

/-- `2 Σ(K_m □ K_n) ≤ m n (n+1)` for `m ≤ n`, from a Latin rectangle. -/
lemma chromSum_top_le {m n : ℕ} (hmn : m ≤ n) :
    2 * chromSum (prodK (⊤ : SimpleGraph (Fin m)) n) Finset.univ ≤ m * (n * (n + 1)) := by
  let φ : Fin m × Fin n → ℕ := fun p => (p.1.1 + p.2.1) % n + 1
  have hrowinj : ∀ i : ℕ, ∀ j k : Fin n, (i + j.1) % n = (i + k.1) % n → j = k := by
    intro i j k h
    have h1 : j.1 % n = k.1 % n := Nat.ModEq.add_left_cancel' i h
    rw [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt k.2] at h1
    exact Fin.ext h1
  have hφ : Proper (prodK (⊤ : SimpleGraph (Fin m)) n) Finset.univ φ := by
    refine ⟨fun v _ => Nat.succ_le_succ (Nat.zero_le _), ?_⟩
    rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h he
    have he' : (i.1 + j.1) % n = (i'.1 + j'.1) % n := Nat.succ_injective he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      subst h1
      exact h2 (hrowinj _ _ _ he')
    · simp only at h1 h2
      subst h2
      have h3 : i.1 % n = i'.1 % n := Nat.ModEq.add_right_cancel' j.1 he'
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le i.2 hmn), Nat.mod_eq_of_lt (lt_of_lt_of_le i'.2 hmn)]
        at h3
      exact SimpleGraph.ne_of_adj _ h1 (Fin.ext h3)
  have h := chromSum_le hφ
  rw [Fintype.sum_prod_type] at h
  have hrow : ∀ i : Fin m, 2 * ∑ j : Fin n, φ (i, j) ≤ n * (n + 1) := by
    intro i
    have hinj : Function.Injective fun j : Fin n => φ (i, j) :=
      fun j k h => hrowinj i.1 j k (Nat.succ_injective h)
    have h1 : ∑ x ∈ Finset.univ.image (fun j : Fin n => φ (i, j)), x = ∑ j : Fin n, φ (i, j) :=
      Finset.sum_image (fun _ _ _ _ h => hinj h)
    have h2 : (Finset.univ.image fun j : Fin n => φ (i, j)) ⊆ Finset.range (n + 1) := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      have : (i.1 + j.1) % n < n := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) j.2)
      exact Finset.mem_range.2 (Nat.succ_lt_succ this)
    have h3 := Finset.sum_le_sum_of_subset (f := fun x => x) h2
    have h4 := sum_range_two (n + 1)
    rw [h1] at h3
    rw [Nat.add_sub_cancel] at h4
    have h5 : (n + 1) * n = n * (n + 1) := Nat.mul_comm _ _
    omega
  calc 2 * chromSum _ _ ≤ 2 * ∑ i : Fin m, ∑ j : Fin n, φ (i, j) := Nat.mul_le_mul_left 2 h
    _ = ∑ i : Fin m, 2 * ∑ j : Fin n, φ (i, j) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i : Fin m, n * (n + 1) := Finset.sum_le_sum fun i _ => hrow i
    _ = m * (n * (n + 1)) := by simp

/-- **Conjecture 3.11.** For every graph `H` on `m ≤ n` vertices, both numbers equal
`m · n(n+1)/2` on `H □ K_n`. -/
theorem conjecture_3_11 {m n : ℕ} (hmn : m ≤ n) (H : SimpleGraph (Fin m)) :
    slow (prodK H n) Finset.univ = chromSum (prodK H n) Finset.univ ∧
      2 * chromSum (prodK H n) Finset.univ = m * (n * (n + 1)) := by
  have h1 := le_chromSum_prodK H n
  have h2 := chromSum_le_slow (prodK H n) Finset.univ
  have h3 : slow (prodK H n) Finset.univ ≤ slow (prodK (⊤ : SimpleGraph (Fin m)) n) Finset.univ :=
    by
    refine slow_mono (fun u v h => ?_) _
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(SimpleGraph.top_adj _ _).2 (H.ne_of_adj h.1), h.2⟩
  have h4 := slow_le_chromSum (prodK_top_clawFree m n) Finset.univ
  have h5 := chromSum_top_le hmn
  constructor <;> omega

/-- **Conjecture 3.10**, the case where `H` is complete. -/
theorem conjecture_3_10 {m n : ℕ} (hmn : m ≤ n) :
    slow (prodK (⊤ : SimpleGraph (Fin m)) n) Finset.univ =
        chromSum (prodK (⊤ : SimpleGraph (Fin m)) n) Finset.univ ∧
      2 * chromSum (prodK (⊤ : SimpleGraph (Fin m)) n) Finset.univ = m * (n * (n + 1)) :=
  conjecture_3_11 hmn ⊤

end SlowColoring

#print axioms SlowColoring.slow_eq_chromSum
#print axioms SlowColoring.slow_rook
#print axioms SlowColoring.conjecture_3_10
#print axioms SlowColoring.conjecture_3_11
