import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases


/-!
# Subcubic spanning trees with a prescribed odd-degree set: the Ore-type condition suffices

Answer (yes) to Question 4.2 of T. Wang and B. Wu, "Subcubic spanning trees with a prescribed set
of odd-degree vertices", arXiv:2612.41223.

* `OddTree.main`: the full theorem, with no hypothesis beyond the degree condition and
  `S` nonempty of even size.
* `OddTree.exists_spanning_admissible`: a nonspanning admissible tree yields a spanning one.
* `OddTree.exists_admissible`: an admissible tree exists (Proposition 2.4 of the paper).
* `OddTree.leaf_facts`: the consequence of Lemma 3.1 of the paper that our written proof uses.

Trees are handled as vertex set plus degree function (`TreeDeg`), and rooted at any chosen vertex by
parent pointers with a height function (`Rooted`), which makes edge exchanges and counting short.
-/

open Finset

namespace OddTree
section PartA
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `G` has a subtree with vertex set `P` in which each `x ∈ P` has degree `d x`. -/
def TreeDeg (G : SimpleGraph V) (P : Finset V) (d : V → ℕ) : Prop :=
  ∃ T : G.Subgraph, T.verts = ↑P ∧ T.coe.IsTree ∧ ∀ x ∈ P, (T.neighborSet x).ncard = d x

/-- A tree on `P` rooted at `a`, given by parent pointers `f` and a height function `h`. -/
structure Rooted (G : SimpleGraph V) (P : Finset V) (a : V) (f : V → V) (h : V → ℕ) : Prop where
  ha : a ∈ P
  mem : ∀ x ∈ P, x ≠ a → f x ∈ P
  adj : ∀ x ∈ P, x ≠ a → G.Adj x (f x)
  lt : ∀ x ∈ P, x ≠ a → h (f x) < h x
  root : ∀ x ∈ P, x ≠ a → h a < h x

/-- children of `p` -/
def ch (P : Finset V) (a : V) (f : V → V) (p : V) : Finset V := (P.erase a).filter (f · = p)

/-- degree of `p` in the tree given by parent pointers -/
def rd (P : Finset V) (a : V) (f : V → V) (p : V) : ℕ := (ch P a f p).card + if p = a then 0 else 1

lemma mem_ch {P : Finset V} {a : V} {f : V → V} {p x : V} :
    x ∈ ch P a f p ↔ (x ≠ a ∧ x ∈ P) ∧ f x = p := by simp [ch]

lemma ncard_nbr {P : Finset V} {a : V} {f : V → V} {h : V → ℕ} (hr : Rooted G P a f h)
    (T : G.Subgraph)
    (hT : ∀ u v, T.Adj u v ↔ (u ∈ P ∧ u ≠ a ∧ f u = v) ∨ (v ∈ P ∧ v ≠ a ∧ f v = u))
    {x : V} (hx : x ∈ P) : (T.neighborSet x).ncard = rd P a f x := by
  unfold rd
  by_cases hxa : x = a
  · have : T.neighborSet x = ↑(ch P a f x) := by
      ext v; simp only [SimpleGraph.Subgraph.mem_neighborSet, hT, mem_coe, mem_ch]; tauto
    rw [this, Set.ncard_coe_finset]; simp [hxa]
  · have : T.neighborSet x = ↑(insert (f x) (ch P a f x)) := by
      ext v; simp only [SimpleGraph.Subgraph.mem_neighborSet, hT, mem_coe, mem_ch, mem_insert]
      constructor
      · rintro (⟨_, _, h⟩ | h)
        · exact Or.inl h.symm
        · tauto
      · rintro (h | h)
        · exact Or.inl ⟨hx, hxa, h.symm⟩
        · tauto
    rw [this, Set.ncard_coe_finset, card_insert_of_notMem, ite_eq_right hxa]
    rw [mem_ch]; rintro ⟨⟨h1, h2⟩, h3⟩
    have := hr.lt _ h2 h1
    have := hr.lt _ hx hxa
    rw [h3] at *; omega

lemma ncard_edge (T : G.Subgraph) : T.edgeSet.ncard = Nat.card T.coe.edgeSet := by
  rw [← SimpleGraph.Subgraph.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]; rfl

lemma Rooted.inj {P : Finset V} {a : V} {f : V → V} {h : V → ℕ} (hr : Rooted G P a f h) :
    Set.InjOn (fun x => s(x, f x)) ↑(P.erase a) := by
  intro x hx y hy hxy
  simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hx hy
  simp only [Sym2.eq_iff] at hxy
  rcases hxy with h | ⟨h1, h2⟩
  · exact h.1
  · have := hr.lt _ hx.1 hx.2
    have := hr.lt _ hy.1 hy.2
    rw [h2] at *; rw [← h1] at *; omega

lemma TreeDeg.rooted {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) {a : V} (ha : a ∈ P) :
    ∃ f h, Rooted G P a f h ∧ ∀ x ∈ P, rd P a f x = d x := by
  classical
  obtain ⟨T, hP, ht, hd⟩ := hT
  have hmem : ∀ x, x ∈ T.verts ↔ x ∈ P := by intro x; rw [hP]; simp
  let h : V → ℕ := fun x => if hx : x ∈ T.verts then T.coe.dist ⟨a, (hmem a).2 ha⟩ ⟨x, hx⟩ else 0
  have hex : ∀ x, ∃ w, x ∈ P → x ≠ a → T.Adj x w ∧ h w < h x := by
    intro x
    by_cases hx : x ∈ P ∧ x ≠ a
    · have hx' := (hmem x).2 hx.1
      obtain ⟨p, hp⟩ := (ht.1.preconnected ⟨x, hx'⟩ ⟨a, (hmem a).2 ha⟩).exists_walk_length_eq_dist
      cases p with
      | nil => exact absurd rfl hx.2
      | @cons _ w _ e q =>
        refine ⟨w, fun _ _ => ⟨e, ?_⟩⟩
        have h1 := SimpleGraph.dist_le q
        have hw : (w : V) ∈ T.verts := w.2
        simp only [h, hx', hw, dite_eq_left]
        have h2 := SimpleGraph.dist_comm (G := T.coe) (u := ⟨a, (hmem a).2 ha⟩) (v := w)
        have h3 := SimpleGraph.dist_comm (G := T.coe) (u := ⟨a, (hmem a).2 ha⟩) (v := ⟨x, hx'⟩)
        rw [SimpleGraph.Walk.length_cons] at hp
        change T.coe.dist _ w < _
        omega
    · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose f hf using hex
  have hr : Rooted G P a f h := by
    refine ⟨ha, fun x hx hxa => ?_, fun x hx hxa => (hf x hx hxa).1.adj_sub,
      fun x hx hxa => (hf x hx hxa).2, fun x hx hxa => ?_⟩
    · exact (hmem _).1 (T.edge_vert (hf x hx hxa).1.symm)
    · have h0 : h a = 0 := by simp [h]
      have := (hf x hx hxa).2
      omega
  refine ⟨f, h, hr, fun x hx => ?_⟩
  rw [← hd x hx, ncard_nbr hr T _ hx]
  have himg : (((P.erase a).image fun x => s(x, f x) : Finset (Sym2 V)) : Set (Sym2 V))
      = T.edgeSet := by
    apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
    · intro e he
      simp only [coe_image, Set.mem_image, mem_coe, mem_erase] at he
      obtain ⟨x, hx, rfl⟩ := he
      exact (hf x hx.2 hx.1).1
    · rw [Set.ncard_coe_finset, card_image_of_injOn hr.inj, ncard_edge]
      have h1 := (SimpleGraph.isTree_iff_connected_and_card.1 ht).2
      have h2 : Nat.card T.verts = P.card := by
        rw [hP]; simp
      rw [card_erase_of_mem ha]
      omega
  intro u v
  rw [← SimpleGraph.Subgraph.mem_edgeSet, ← himg]
  simp only [coe_image, Set.mem_image, mem_coe, mem_erase, Sym2.eq_iff]
  constructor
  · rintro ⟨x, hx, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact Or.inl ⟨hx.2, hx.1, h⟩
    · exact Or.inr ⟨hx.2, hx.1, h⟩
  · rintro (h | h)
    · exact ⟨u, ⟨h.2.1, h.1⟩, Or.inl ⟨rfl, h.2.2⟩⟩
    · exact ⟨v, ⟨h.2.1, h.1⟩, Or.inr ⟨rfl, h.2.2⟩⟩

lemma Rooted.treeDeg {P : Finset V} {a : V} {f : V → V} {h : V → ℕ} (hr : Rooted G P a f h)
    {d : V → ℕ} (hd : ∀ x ∈ P, rd P a f x = d x) : TreeDeg G P d := by
  classical
  let T : G.Subgraph :=
    { verts := ↑P
      Adj := fun u v => (u ∈ P ∧ u ≠ a ∧ f u = v) ∨ (v ∈ P ∧ v ≠ a ∧ f v = u)
      adj_sub := by
        rintro u v (⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
        · exact hr.adj _ h1 h2
        · exact (hr.adj _ h1 h2).symm
      edge_vert := by
        rintro u v (⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
        · exact h1
        · exact hr.mem _ h1 h2
      symm := ⟨fun u v h => h.symm⟩ }
  have hTa : ∀ u v, T.Adj u v ↔ (u ∈ P ∧ u ≠ a ∧ f u = v) ∨ (v ∈ P ∧ v ≠ a ∧ f v = u) :=
    fun _ _ => Iff.rfl
  refine ⟨T, rfl, ?_, fun x hx => (ncard_nbr hr T hTa hx).trans (hd x hx)⟩
  have hreach : ∀ n x (hx : x ∈ P), h x = n → T.coe.Reachable ⟨x, hx⟩ ⟨a, hr.ha⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn
      by_cases hxa : x = a
      · subst hxa; exact SimpleGraph.Reachable.refl _
      · have e : T.coe.Adj ⟨x, hx⟩ ⟨f x, hr.mem x hx hxa⟩ := Or.inl ⟨hx, hxa, rfl⟩
        exact e.reachable.trans (ih _ (hn ▸ hr.lt x hx hxa) _ (hr.mem x hx hxa) rfl)
  have hc : T.coe.Connected := by
    have : Nonempty T.verts := ⟨⟨a, hr.ha⟩⟩
    exact ⟨fun u v => (hreach _ u.1 u.2 rfl).trans (hreach _ v.1 v.2 rfl).symm⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [← ncard_edge]
  have h2 : Nat.card T.verts = P.card := by
    show Nat.card (↑P : Set V) = _
    simp
  have h3 : T.edgeSet ⊆ ↑((P.erase a).image fun x => s(x, f x)) := by
    intro e
    induction e with
    | _ u v =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, hTa]
      simp only [coe_image, Set.mem_image, mem_coe, mem_erase, Sym2.eq_iff]
      rintro (h | h)
      · exact ⟨u, ⟨h.2.1, h.1⟩, Or.inl ⟨rfl, h.2.2⟩⟩
      · exact ⟨v, ⟨h.2.1, h.1⟩, Or.inr ⟨rfl, h.2.2⟩⟩
  have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h4
  have h5 := card_image_le (s := P.erase a) (f := fun x => s(x, f x))
  have h6 := card_erase_add_one hr.ha
  omega

/-- Move the vertex `x` (with its subtree) from its parent to the root. -/
lemma Rooted.reattach {P : Finset V} {a : V} {f : V → V} {h : V → ℕ} (hr : Rooted G P a f h)
    {x : V} (hx : x ∈ P) (hxa : x ≠ a) (hfx : f x ≠ a) (hax : G.Adj a x) :
    Rooted G P a (Function.update f x a) h ∧
    rd P a (Function.update f x a) a = rd P a f a + 1 ∧
    rd P a (Function.update f x a) (f x) + 1 = rd P a f (f x) ∧
    ∀ q, q ≠ a → q ≠ f x → rd P a (Function.update f x a) q = rd P a f q := by
  refine ⟨⟨hr.ha, ?_, ?_, ?_, hr.root⟩, ?_, ?_, ?_⟩
  · intro u hu hua
    by_cases hux : u = x
    · subst hux; simpa using hr.ha
    · simpa [hux] using hr.mem u hu hua
  · intro u hu hua
    by_cases hux : u = x
    · subst hux; simpa using hax.symm
    · simpa [hux] using hr.adj u hu hua
  · intro u hu hua
    by_cases hux : u = x
    · subst hux; simpa using hr.root u hu hua
    · simpa [hux] using hr.lt u hu hua
  · have : ch P a (Function.update f x a) a = insert x (ch P a f a) := by
      ext u; simp only [mem_ch, mem_insert]
      by_cases hux : u = x
      · subst hux; simp [hxa, hx]
      · simp [hux]
    unfold rd
    rw [this, card_insert_of_notMem]
    · simp
    · simp [mem_ch, hfx]
  · have : ch P a f (f x) = insert x (ch P a (Function.update f x a) (f x)) := by
      ext u; simp only [mem_ch, mem_insert]
      by_cases hux : u = x
      · subst hux; simp [hxa, hx]
      · simp [hux]
    unfold rd
    rw [this, card_insert_of_notMem]
    · omega
    · simp [mem_ch, Ne.symm hfx]
  · intro q hqa hqf
    have : ch P a (Function.update f x a) q = ch P a f q := by
      ext u; simp only [mem_ch]
      by_cases hux : u = x
      · subst hux; simp [Ne.symm hqa, Ne.symm hqf]
      · simp [hux]
    unfold rd
    rw [this]

/-- Attach a new leaf `y` at `p`. -/
lemma TreeDeg.addLeaf {P : Finset V} {d d' : V → ℕ} (hT : TreeDeg G P d) {p y : V} (hp : p ∈ P)
    (hy : y ∉ P) (hpy : G.Adj p y) (h1 : d' p = d p + 1) (h2 : d' y = 1)
    (h3 : ∀ x ∈ P, x ≠ p → d' x = d x) : TreeDeg G (insert y P) d' := by
  obtain ⟨f, h, hr, hd⟩ := hT.rooted hp
  have hyp : y ≠ p := fun e => hy (e ▸ hp)
  have hne : ∀ u ∈ P, u ≠ y := fun u hu e => hy (e ▸ hu)
  have hr' : Rooted G (insert y P) p (Function.update f y p) (Function.update h y (h p + 1)) := by
    refine ⟨mem_insert_of_mem hp, ?_, ?_, ?_, ?_⟩ <;> intro u hu hup <;>
      rcases mem_insert.1 hu with rfl | hu
    · simp [hp]
    · simp [hne u hu, hr.mem u hu hup]
    · simpa using hpy.symm
    · simpa [hne u hu] using hr.adj u hu hup
    · simp [hyp.symm]
    · simpa [hne u hu, hne _ (hr.mem u hu hup)] using hr.lt u hu hup
    · simp [hyp.symm]
    · simpa [hne u hu, hyp.symm] using hr.root u hu hup
  refine hr'.treeDeg ?_
  have hch : ∀ q, q ≠ p → q ≠ y →
      ch (insert y P) p (Function.update f y p) q = ch P p f q := by
    intro q hq hqy
    ext u; simp only [mem_ch, mem_insert]
    by_cases huy : u = y
    · subst huy; simp [hy, hq.symm]
    · simp [huy]
  intro x hx
  rcases mem_insert.1 hx with rfl | hx
  · rw [h2]; unfold rd
    have : ch (insert x P) p (Function.update f x p) x = ∅ := by
      ext u; simp only [mem_ch, mem_insert]
      by_cases huy : u = x
      · subst huy; simp [hyp.symm]
      · simp only [huy, false_or, ne_eq, not_false_eq_true, Function.update_of_ne, notMem_empty,
          iff_false]
        rintro ⟨⟨h4, h5⟩, h6⟩
        exact hy (h6 ▸ hr.mem u h5 h4)
    simp [this, hyp]
  · by_cases hxp : x = p
    · subst hxp
      rw [h1, ← hd x hx]; unfold rd
      have : ch (insert y P) x (Function.update f y x) x = insert y (ch P x f x) := by
        ext u; simp only [mem_ch, mem_insert]
        by_cases huy : u = y
        · subst huy; simp [hyp]
        · simp [huy]
      rw [this, card_insert_of_notMem]
      · simp
      · simp [mem_ch, hy]
    · rw [h3 x hx hxp, ← hd x hx]; unfold rd
      rw [hch x hxp (hne x hx)]

lemma TreeDeg.nonempty {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) : P.Nonempty := by
  obtain ⟨T, hP, ht, -⟩ := hT
  obtain ⟨⟨v, hv⟩⟩ := ht.1.nonempty
  rw [hP] at hv
  exact ⟨v, by simpa using hv⟩

/-- Handshake: the degrees of a tree on `P` add up to `2|P| - 2`. -/
lemma TreeDeg.sum {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) :
    ∑ x ∈ P, d x + 2 = 2 * P.card := by
  obtain ⟨a, ha⟩ := hT.nonempty
  obtain ⟨f, h, hr, hd⟩ := hT.rooted ha
  rw [← sum_congr rfl hd]
  unfold rd ch
  rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (s := P.erase a) (t := P) (f := f)]
  · have h1 : ∑ x ∈ P, (if x = a then 0 else 1) = (P.erase a).card := by
      rw [card_eq_sum_ones, ← filter_ne' P a, sum_filter]
      apply sum_congr rfl; intro x _; by_cases hx : x = a <;> simp [hx]
    rw [h1]
    have := card_erase_add_one ha
    omega
  · intro x hx
    have := mem_erase.1 (mem_coe.1 hx)
    exact mem_coe.2 (hr.mem x this.2 this.1)

variable [DecidableRel G.Adj]

/-- The main exchange lemma. Either a new vertex `y` can be inserted while raising the degree of
`a` by one, or some cubic `c ∈ C₀` can hand its two children over to `a`, or a counting
inequality holds. -/
lemma TreeDeg.exchange {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) {a y : V} (ha : a ∈ P)
    (hy : y ∉ P) (hay : ¬ G.Adj a y) (C₀ : Finset V)
    (hC : ∀ c ∈ C₀, c ∈ P ∧ c ≠ a ∧ d c = 3 ∧ ¬ G.Adj c y) :
    (∀ d' : V → ℕ, d' a = d a + 1 → d' y = 1 → (∀ x ∈ P, x ≠ a → d' x = d x) →
      TreeDeg G (insert y P) d') ∨
    (∃ c ∈ C₀, ∀ d' : V → ℕ, d' a = d a + 2 → d' c = 1 →
      (∀ x ∈ P, x ≠ a → x ≠ c → d' x = d x) → TreeDeg G P d') ∨
    ∑ p ∈ P.filter (G.Adj y), ((d p : ℤ) - 1) + C₀.card + (P.filter (G.Adj a)).card
      + 1 ≤ P.card := by
  obtain ⟨f, h, hr, hd⟩ := hT.rooted ha
  by_cases h1 : ∃ x ∈ P, x ≠ a ∧ G.Adj a x ∧ G.Adj y (f x)
  · left
    obtain ⟨x, hx, hxa, hax, hyf⟩ := h1
    intro d' e1 e2 e3
    have hfa : f x ≠ a := fun e => hay (e ▸ hyf).symm
    obtain ⟨hr', r1, r2, r3⟩ := hr.reattach hx hxa hfa hax
    have hfP := hr.mem x hx hxa
    refine (hr'.treeDeg (fun _ _ => rfl)).addLeaf hfP hy hyf.symm ?_ e2 ?_
    · rw [r2, hd _ hfP, e3 _ hfP hfa]
    · intro u hu huf
      by_cases hua : u = a
      · subst hua; rw [r1, hd _ hu, e1]
      · rw [r3 u hua huf, hd _ hu, e3 u hu hua]
  right
  by_cases h2 : ∃ c ∈ C₀, ∀ x ∈ ch P a f c, G.Adj a x
  · left
    obtain ⟨c, hc, hall⟩ := h2
    obtain ⟨hcP, hca, hc3, -⟩ := hC c hc
    refine ⟨c, hc, fun d' e1 e2 e3 => ?_⟩
    have hcard : (ch P a f c).card = 2 := by
      have := hd c hcP
      unfold rd at this
      rw [ite_eq_right hca, hc3] at this
      omega
    obtain ⟨u, v, huv, hch⟩ := card_eq_two.1 hcard
    have hu : u ∈ ch P a f c := by simp [hch]
    have hv : v ∈ ch P a f c := by simp [hch]
    have hau := hall u hu
    have hav := hall v hv
    rw [mem_ch] at hu hv
    obtain ⟨hr', r1, r2, r3⟩ := hr.reattach hu.1.2 hu.1.1 (hu.2 ▸ hca) hau
    have hfv : Function.update f u a v = c := by simp [huv.symm, hv.2]
    obtain ⟨hr'', s1, s2, s3⟩ := hr'.reattach hv.1.2 hv.1.1 (hfv ▸ hca) hav
    rw [hu.2] at r2 r3
    rw [hfv] at s2 s3
    refine hr''.treeDeg fun x hx => ?_
    by_cases hxa : x = a
    · subst hxa; rw [s1, r1, hd _ hx, e1]
    · by_cases hxc : x = c
      · subst hxc; rw [hd _ hx] at r2; omega
      · rw [s3 x hxa hxc, r3 x hxa hxc, hd _ hx, e3 x hx hxa hxc]
  right
  push Not at h1 h2
  have hq : ∀ c, ∃ q, c ∈ C₀ → q ∈ ch P a f c ∧ ¬ G.Adj a q := by
    intro c
    by_cases hc : c ∈ C₀
    · obtain ⟨q, hq⟩ := h2 c hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨c, fun h => absurd h hc⟩
  choose q hq using hq
  set B := P.filter (G.Adj y) with hB
  have haB : a ∉ B := by simp only [hB, mem_filter, not_and]; exact fun _ e => hay e.symm
  let X := (P.erase a).filter (f · ∈ B)
  have hX : (X.card : ℤ) = ∑ p ∈ B, ((d p : ℤ) - 1) := by
    rw [card_eq_sum_card_fiberwise (s := X) (t := B) (f := f)]
    · push_cast
      apply sum_congr rfl
      intro p hp
      have hpP : p ∈ P := (mem_filter.1 hp).1
      have hpa : p ≠ a := fun e => haB (e ▸ hp)
      have e1 : X.filter (f · = p) = ch P a f p := by
        ext u; simp only [X, mem_filter, mem_ch, mem_erase]
        constructor
        · tauto
        · rintro ⟨h3, rfl⟩; exact ⟨⟨h3, hp⟩, rfl⟩
      have := hd p hpP
      unfold rd at this
      rw [ite_eq_right hpa] at this
      rw [e1]; omega
    · intro u hu
      exact mem_coe.2 (mem_filter.1 (mem_coe.1 hu)).2
  have hQ : (C₀.image q).card = C₀.card := by
    apply card_image_of_injOn
    intro c hc c' hc' e
    have h3 := (mem_ch.1 (hq c hc).1).2
    have h4 := (mem_ch.1 (hq c' hc').1).2
    rw [← h3, ← h4]; exact congrArg f e
  have d1 : Disjoint X (C₀.image q) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hu'
    have h3 := (mem_filter.1 hu).2
    rw [(mem_ch.1 (hq c hc).1).2] at h3
    exact (hC c hc).2.2.2 (mem_filter.1 h3).2.symm
  have d2 : Disjoint (X ∪ C₀.image q) (P.filter (G.Adj a)) := by
    rw [disjoint_left]
    intro u hu hu'
    have h5 := (mem_filter.1 hu').2
    rcases mem_union.1 hu with hu | hu
    · have h3 := mem_filter.1 hu
      have h4 := mem_erase.1 h3.1
      exact h1 u h4.2 h4.1 h5 (mem_filter.1 h3.2).2
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
      exact (hq c hc).2 h5
  have hsub : (X ∪ C₀.image q) ∪ P.filter (G.Adj a) ⊆ P.erase a := by
    intro u hu
    rcases mem_union.1 hu with hu | hu
    · rcases mem_union.1 hu with hu | hu
      · exact (mem_filter.1 hu).1
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hu
        exact mem_erase.2 (mem_ch.1 (hq c hc).1).1
    · have := mem_filter.1 hu
      exact mem_erase.2 ⟨fun e => G.loopless.irrefl a (e ▸ this.2), this.1⟩
  have h7 := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hQ] at h7
  have h8 := card_erase_add_one ha
  rw [← hX]
  omega

/-- number of neighbours of `x` outside `P` -/
def dR (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (x : V) : ℕ :=
  (Pᶜ.filter (G.Adj x)).card

lemma degree_split (P : Finset V) (x : V) :
    G.degree x = (P.filter (G.Adj x)).card + dR G P x := by
  have h : G.neighborFinset x = P.filter (G.Adj x) ∪ Pᶜ.filter (G.Adj x) := by
    ext v; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_compl]; tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_union_of_disjoint]
  · rfl
  · rw [disjoint_left]; intro u h1 h2
    exact (mem_compl.1 (mem_filter.1 h2).1) (mem_filter.1 h1).1

lemma dR_lt {P : Finset V} {y : V} (hy : y ∉ P) : dR G P y + 1 ≤ Pᶜ.card := by
  apply Nat.succ_le_of_lt (card_lt_card _)
  refine (ssubset_iff_of_subset (filter_subset _ _)).2 ⟨y, mem_compl.2 hy, ?_⟩
  simp

/-- The Ore-type condition: `d(x) + d(y) ≥ n + 1` for distinct nonadjacent `x, y`. -/
def Ore (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y

lemma TreeDeg.exchange' (hO : Ore G) {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) {a y : V}
    (ha : a ∈ P) (hy : y ∉ P) (hay : ¬ G.Adj a y) (C₀ : Finset V)
    (hC : ∀ c ∈ C₀, c ∈ P ∧ c ≠ a ∧ d c = 3 ∧ ¬ G.Adj c y) :
    (∀ d' : V → ℕ, d' a = d a + 1 → d' y = 1 → (∀ x ∈ P, x ≠ a → d' x = d x) →
      TreeDeg G (insert y P) d') ∨
    (∃ c ∈ C₀, ∀ d' : V → ℕ, d' a = d a + 2 → d' c = 1 →
      (∀ x ∈ P, x ≠ a → x ≠ c → d' x = d x) → TreeDeg G P d') ∨
    (C₀.card : ℤ) + Pᶜ.card + 2 ≤
      dR G P a + dR G P y + ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) := by
  rcases hT.exchange ha hy hay C₀ hC with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ?_)
    have h1 := hO a y (fun e => hy (e ▸ ha)) hay
    rw [degree_split P a, degree_split P y] at h1
    have h2 := card_add_card_compl P
    have h3 : ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) + ∑ p ∈ P.filter (G.Adj y), ((d p : ℤ) - 1)
        = (P.filter (G.Adj y)).card := by
      rw [← sum_add_distrib, card_eq_sum_ones]; push_cast
      exact sum_congr rfl fun _ _ => by ring
    omega

/-- Admissibility in terms of vertex set and degree function. -/
def Adm (G : SimpleGraph V) (S P : Finset V) (d : V → ℕ) : Prop :=
  TreeDeg G P d ∧ (∀ x, x ∉ S → x ∈ P) ∧
    ∀ x ∈ P, (x ∈ S → d x = 1 ∨ d x = 3) ∧ (x ∉ S → d x = 2)

lemma Adm.val {S P : Finset V} {d : V → ℕ} (h : Adm G S P d) {x : V} (hx : x ∈ P) :
    d x = 1 ∨ d x = 2 ∨ d x = 3 := by
  have := h.2.2 x hx
  by_cases hs : x ∈ S <;> tauto

lemma Adm.memS {S P : Finset V} {d : V → ℕ} (h : Adm G S P d) {x : V} (hx : x ∈ P)
    (hd : d x ≠ 2) : x ∈ S := by
  by_contra hs; exact hd ((h.2.2 x hx).2 hs)

/-- the degree function after adding `y` as a leaf and raising `a` to `k` -/
def d1 (d : V → ℕ) (a y : V) (k : ℕ) : V → ℕ := Function.update (Function.update d a k) y 1

lemma Adm.bigger {S P : Finset V} {d : V → ℕ} (h : Adm G S P d) {a y z : V} (ha : a ∈ P)
    (hda : d a = 1) (hy : y ∉ P) (hz : z ∉ P) (hyz : y ≠ z)
    (hT : TreeDeg G (insert z (insert y P)) (d1 (d1 d a y 3) y z 1)) :
    ∃ P' d', Adm G S P' d' ∧ P.card < P'.card := by
  have hzy : z ∉ insert y P := by simp [hz, hyz.symm]
  refine ⟨_, _, ⟨hT, fun x hx => mem_insert_of_mem (mem_insert_of_mem (h.2.1 x hx)), ?_⟩, ?_⟩
  · have hyS : y ∈ S := by by_contra hs; exact hy (h.2.1 y hs)
    have hzS : z ∈ S := by by_contra hs; exact hz (h.2.1 z hs)
    have haS := h.memS ha (by omega)
    intro x hx
    unfold d1
    by_cases h1 : x = z
    · subst h1; simp [hzS]
    by_cases h2 : x = y
    · subst h2; simp [hyS, h1]
    by_cases h3 : x = a
    · subst h3; simp [haS, h1, h2]
    · simp only [mem_insert, h1, h2, false_or] at hx
      simpa [h1, h2, h3] using h.2.2 x hx
  · rw [card_insert_of_notMem hzy, card_insert_of_notMem hy]; omega

lemma parity {S P : Finset V} {d : V → ℕ} (hS : Even S.card) (h : Adm G S P d) :
    Even Pᶜ.card := by
  have h1 := h.1.sum
  have h2 : Even (∑ x ∈ P, (d x + if x ∈ S then 1 else 0)) := by
    rw [even_iff_two_dvd]
    apply Finset.dvd_sum
    intro x hx
    by_cases hs : x ∈ S
    · rcases (h.2.2 x hx).1 hs with e | e <;> simp [e, hs]
    · simp [(h.2.2 x hx).2 hs, hs]
  rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones] at h2
  have h3 : S = P.filter (· ∈ S) ∪ Pᶜ := by
    ext x; simp only [mem_union, mem_filter, mem_compl]
    have := h.2.1 x
    tauto
  have h4 : S.card = (P.filter (· ∈ S)).card + Pᶜ.card := by
    conv_lhs => rw [h3]
    apply card_union_of_disjoint
    rw [disjoint_left]; intro u h5 h6
    exact mem_compl.1 h6 (mem_filter.1 h5).1
  rw [Nat.even_iff] at *
  omega

/-- A nonspanning admissible tree can be replaced by a larger one. -/
lemma extend (hO : Ore G) {S : Finset V} (hS : Even S.card) {P : Finset V} (hPu : P ≠ univ) :
    ∀ n, ∀ d : V → ℕ, Adm G S P d → ∑ p ∈ P, (3 - d p) * dR G P p = n →
      ∃ P' d', Adm G S P' d' ∧ P.card < P'.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hA hn
  by_contra hno
  have hsum : ∑ p ∈ P, (2 - (d p : ℤ)) = 2 := by
    have := hA.1.sum
    rw [sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul]
    have h2 : ((∑ p ∈ P, d p : ℕ) : ℤ) = ∑ p ∈ P, (d p : ℤ) := by push_cast; rfl
    rw [← h2]; omega
  have hr : 2 ≤ Pᶜ.card := by
    have h1 := parity hS hA
    have h2 : Pᶜ.card ≠ 0 := by simpa [compl_eq_empty_iff] using hPu
    rw [Nat.even_iff] at h1; omega
  have hins : ∀ y z a, y ∉ P → z ∉ P → y ≠ z → a ∈ P → d a = 1 →
      TreeDeg G (insert y P) (d1 d a y 2) → G.Adj a z → False := by
    intro y z a hy hz hyz ha hda hT haz
    have hya : y ≠ a := fun e => hy (e ▸ ha)
    have hza : z ≠ a := fun e => hz (e ▸ ha)
    apply hno
    refine hA.bigger ha hda hy hz hyz (hT.addLeaf (mem_insert_of_mem ha) (by simp [hz, hyz.symm])
      haz ?_ ?_ ?_)
    · simp [d1, hya.symm, hza.symm]
    · simp [d1]
    · intro x hx hxa
      have hxz : x ≠ z := by rintro rfl; simp [hz, hyz.symm] at hx
      by_cases hxy : x = y
      · subst hxy; simp [d1, hxz]
      · simp [d1, hxz, hxy, hxa]
  -- a leaf has at most one outside neighbour
  have hL : ∀ a ∈ P, d a = 1 → dR G P a ≤ 1 := by
    intro a ha hda
    by_contra hlt
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.1 (not_le.1 hlt)
    rw [mem_filter, mem_compl] at hy hz
    refine hins y z a hy.1 hz.1 hyz ha hda (hA.1.addLeaf ha hy.1 hy.2 ?_ ?_ ?_) hz.2
    · have : a ≠ y := fun e => hy.1 (e ▸ ha)
      simp [d1, this, hda]
    · simp [d1]
    · intro x hx hxa
      have : x ≠ y := fun e => hy.1 (e ▸ hx)
      simp [d1, this, hxa]
  have hd1 : ∀ a ∈ P, d a = 1 → ∀ y ∉ P, d1 d a y 2 a = d a + 1 ∧ d1 d a y 2 y = 1 ∧
      ∀ x ∈ P, x ≠ a → d1 d a y 2 x = d x := by
    intro a ha hda y hy
    have : a ≠ y := fun e => hy (e ▸ ha)
    refine ⟨by simp [d1, this, hda], by simp [d1], fun x hx hxa => ?_⟩
    have : x ≠ y := fun e => hy (e ▸ hx)
    simp [d1, this, hxa]
  -- some leaf has an outside neighbour
  have hstep1 : ∃ a ∈ P, d a = 1 ∧ 0 < dR G P a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, hda⟩ : ∃ a ∈ P, d a = 1 := by
      by_contra hc
      push Not at hc
      have : ∑ p ∈ P, (2 - (d p : ℤ)) ≤ 0 := sum_nonpos fun p hp => by
        have := hA.val hp; have := hc p hp; omega
      omega
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.1 (lt_of_lt_of_le one_lt_two hr)
    rw [mem_compl] at hy hz
    have hout : ∀ p ∈ P, d p = 1 → ∀ v ∉ P, ¬ G.Adj p v := by
      intro p hp hdp v hv e
      have h1 : 0 < dR G P p := card_pos.2 ⟨v, mem_filter.2 ⟨mem_compl.2 hv, e⟩⟩
      have := hcon p hp hdp; omega
    have hb : ∀ v ∉ P, ∀ p ∈ P, G.Adj v p → 2 - (d p : ℤ) ≤ 0 := by
      intro v hv p hp e
      have h1 : d p ≠ 1 := fun h => hout p hp h v hv e.symm
      have := hA.val hp; omega
    obtain ⟨e1, e2, e3⟩ := hd1 a ha hda y hy
    have h0 := hcon a ha hda
    rcases hA.1.exchange' hO ha hy (hout a ha hda y hy) ∅ (by simp) with h | h | h
    · have hT := h _ e1 e2 e3
      have hzP : z ∉ insert y P := by simp [hz, hyz.symm]
      have hya : y ≠ a := fun e => hy (e ▸ ha)
      have hza : z ≠ a := fun e => hz (e ▸ ha)
      rcases hT.exchange' hO (mem_insert_of_mem ha) hzP (hout a ha hda z hz) ∅ (by simp)
        with h | h | h
      · apply hno
        refine hA.bigger ha hda hy hz hyz (h _ ?_ ?_ ?_)
        · simp [d1, hya.symm, hza.symm]
        · simp [d1]
        · intro x hx hxa
          have hxz : x ≠ z := by rintro rfl; exact hzP hx
          by_cases hxy : x = y
          · subst hxy; simp [d1, hxz]
          · simp [d1, hxz, hxy, hxa]
      · simp at h
      · have h1 := dR_lt (G := G) hzP
        have h2 : dR G (insert y P) a ≤ dR G P a := by
          apply card_le_card
          apply filter_subset_filter
          exact compl_subset_compl.2 (subset_insert _ _)
        have h3 : ∑ p ∈ (insert y P).filter (G.Adj z), (2 - (d1 d a y 2 p : ℤ)) ≤ 1 := by
          calc _ ≤ ∑ p ∈ (insert y P).filter (G.Adj z), (if p = y then (1 : ℤ) else 0) := by
                apply sum_le_sum
                intro p hp
                obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
                by_cases hpy : p = y
                · subst hpy; simp [d1]
                · have hpP : p ∈ P := by simpa [hpy] using hp1
                  have hpa : p ≠ a := by
                    rintro rfl; exact hout p ha hda z hz hp2.symm
                  rw [e3 p hpP hpa, ite_eq_right hpy]
                  exact hb z hz p hpP hp2
            _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> simp
        simp only [card_empty] at h
        omega
    · simp at h
    · have h1 := dR_lt (G := G) hy
      have h3 : ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) ≤ 0 := sum_nonpos fun p hp =>
        hb y hy p (mem_filter.1 hp).1 (mem_filter.1 hp).2
      simp only [card_empty] at h
      omega
  -- the key inequality
  let C₀ := P.filter fun c => d c = 3 ∧ dR G P c = 0
  have hkey : ∀ a ∈ P, d a = 1 → ∀ z ∉ P, G.Adj a z → ∀ y ∉ P, y ≠ z →
      (C₀.card : ℤ) + 2 ≤ ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) := by
    intro a ha hda z hz haz y hy hyz
    have hda1 := hL a ha hda
    have hda0 : 0 < dR G P a := card_pos.2 ⟨z, mem_filter.2 ⟨mem_compl.2 hz, haz⟩⟩
    have hay : ¬ G.Adj a y := by
      intro e
      have : 1 < dR G P a := one_lt_card.2 ⟨y, mem_filter.2 ⟨mem_compl.2 hy, e⟩, z,
        mem_filter.2 ⟨mem_compl.2 hz, haz⟩, hyz⟩
      omega
    have hC : ∀ c ∈ C₀, c ∈ P ∧ c ≠ a ∧ d c = 3 ∧ ¬ G.Adj c y := by
      intro c hc
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
      refine ⟨h1, ?_, h2, fun e => ?_⟩
      · rintro rfl; omega
      · have : 0 < dR G P c := card_pos.2 ⟨y, mem_filter.2 ⟨mem_compl.2 hy, e⟩⟩
        omega
    rcases hA.1.exchange' hO ha hy hay C₀ hC with h | ⟨c, hc, h⟩ | h
    · obtain ⟨e1, e2, e3⟩ := hd1 a ha hda y hy
      exact (hins y z a hy hz hyz ha hda (h _ e1 e2 e3) haz).elim
    · exfalso
      obtain ⟨hcP, hc3, hcR⟩ := mem_filter.1 hc
      have hca := (hC c hc).2.1
      have hT := h (d1 d a c 3) (by simp [d1, hca.symm, hda]) (by simp [d1])
        (fun x _ h1 h2 => by simp [d1, h1, h2])
      have hA' : Adm G S P (d1 d a c 3) := by
        refine ⟨hT, hA.2.1, fun x hx => ?_⟩
        by_cases h1 : x = c
        · subst h1; simp [d1, hA.memS hx (by omega)]
        by_cases h2 : x = a
        · subst h2; simp [d1, h1, hA.memS hx (by omega)]
        · simpa [d1, h1, h2] using hA.2.2 x hx
      refine hno (ih _ ?_ _ hA' rfl)
      rw [← hn]
      apply sum_lt_sum
      · intro p hp
        by_cases h1 : p = c
        · subst h1; simp [hcR]
        by_cases h2 : p = a
        · subst h2; simp [d1, h1]
        · simp [d1, h1, h2]
      · refine ⟨a, ha, ?_⟩
        simp [d1, hca.symm, hda, hda0]
    · have := dR_lt (G := G) hy
      omega
  -- conclusion
  obtain ⟨a, ha, hda, haR⟩ := hstep1
  obtain ⟨z, hz⟩ := card_pos.1 haR
  rw [mem_filter, mem_compl] at hz
  obtain ⟨y, hy, hyz⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two hr) z
  have hy' := mem_compl.1 hy
  let b : V → ℤ := fun v => ∑ p ∈ P.filter (G.Adj v), (2 - (d p : ℤ))
  have hby : (C₀.card : ℤ) + 2 ≤ b y := hkey a ha hda z hz.1 hz.2 y hy' hyz
  obtain ⟨p, hp, hdp, hpy⟩ : ∃ p ∈ P, d p = 1 ∧ G.Adj p y := by
    by_contra hc
    push Not at hc
    have : b y ≤ 0 := sum_nonpos fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h3 : d p ≠ 1 := fun e => hc p h1 e h2.symm
      have := hA.val h1; omega
    omega
  have hbz : (C₀.card : ℤ) + 2 ≤ b z := hkey p hp hdp y hy' hpy z hz.1 hyz.symm
  have hlow : b y + b z ≤ ∑ v ∈ Pᶜ, b v := by
    rw [← sum_pair hyz]
    apply sum_le_sum_of_subset_of_nonneg
    · intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact hy
      · rw [mem_singleton.1 hv]; exact mem_compl.2 hz.1
    · intro v hv hv'
      have hvz : v ≠ z := by rintro rfl; simp at hv'
      have : (C₀.card : ℤ) + 2 ≤ b v := hkey a ha hda z hz.1 hz.2 v (mem_compl.1 hv) hvz
      omega
  have hdc : ∑ v ∈ Pᶜ, b v = ∑ p ∈ P, (2 - (d p : ℤ)) * dR G P p := by
    simp only [b, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    simp only [dR, G.adj_comm]
  have hup : ∑ p ∈ P, (2 - (d p : ℤ)) * dR G P p ≤ 2 + C₀.card := by
    have : (C₀.card : ℤ) = ∑ p ∈ P, if d p = 3 ∧ dR G P p = 0 then (1 : ℤ) else 0 := by
      simp [C₀]
    have h' : 2 + (C₀.card : ℤ) = ∑ p ∈ P, ((2 - (d p : ℤ)) +
        if d p = 3 ∧ dR G P p = 0 then (1 : ℤ) else 0) := by
      rw [sum_add_distrib, hsum, this]
    rw [h']
    apply sum_le_sum
    intro p hp
    rcases hA.val hp with e | e | e
    · have := hL p hp e
      simp [e]; omega
    · simp [e]
    · by_cases h0 : dR G P p = 0
      · simp [e, h0]
      · simp [e, h0]; omega
  omega

/-- The two facts used in the written proof of the key lemma (part of Lemma 3.1 of Wang and Wu, here
under the condition on nonadjacent pairs only). Let `T` be an admissible tree on `P` that misses at
least two vertices, and suppose that no admissible tree has vertex set `P` plus two missed vertices.
Then every leaf of `T` has at most one neighbour outside `P`, and every vertex outside `P` is
adjacent to a leaf of `T`. -/
theorem leaf_facts (hO : Ore G) {S P : Finset V} {d : V → ℕ} (hA : Adm G S P d)
    (hr : 2 ≤ Pᶜ.card)
    (hno : ¬ ∃ y z d', y ∉ P ∧ z ∉ P ∧ y ≠ z ∧ Adm G S (insert z (insert y P)) d') :
    (∀ a ∈ P, d a = 1 → dR G P a ≤ 1) ∧ ∀ z ∉ P, ∃ a ∈ P, d a = 1 ∧ G.Adj a z := by
  -- two missed vertices cannot both be hung on a leaf `a`
  have hins : ∀ y z a, y ∉ P → z ∉ P → y ≠ z → a ∈ P → d a = 1 →
      TreeDeg G (insert z (insert y P)) (d1 (d1 d a y 3) y z 1) → False := by
    intro y z a hy hz hyz ha hda hT
    refine hno ⟨y, z, _, hy, hz, hyz, hT,
      fun x hx => mem_insert_of_mem (mem_insert_of_mem (hA.2.1 x hx)), ?_⟩
    have hyS : y ∈ S := by by_contra hs; exact hy (hA.2.1 y hs)
    have hzS : z ∈ S := by by_contra hs; exact hz (hA.2.1 z hs)
    have haS := hA.memS ha (by omega)
    intro x hx
    unfold d1
    by_cases h1 : x = z
    · subst h1; simp [hzS]
    by_cases h2 : x = y
    · subst h2; simp [hyS, h1]
    by_cases h3 : x = a
    · subst h3; simp [haS, h1, h2]
    · simp only [mem_insert, h1, h2, false_or] at hx
      simpa [h1, h2, h3] using hA.2.2 x hx
  have hins' : ∀ y z a, y ∉ P → z ∉ P → y ≠ z → a ∈ P → d a = 1 →
      TreeDeg G (insert y P) (d1 d a y 2) → G.Adj a z → False := by
    intro y z a hy hz hyz ha hda hT haz
    have hya : y ≠ a := fun e => hy (e ▸ ha)
    have hza : z ≠ a := fun e => hz (e ▸ ha)
    refine hins y z a hy hz hyz ha hda (hT.addLeaf (mem_insert_of_mem ha) (by simp [hz, hyz.symm])
      haz ?_ ?_ ?_)
    · simp [d1, hya.symm, hza.symm]
    · simp [d1]
    · intro x hx hxa
      have hxz : x ≠ z := by rintro rfl; simp [hz, hyz.symm] at hx
      by_cases hxy : x = y
      · subst hxy; simp [d1, hxz]
      · simp [d1, hxz, hxy, hxa]
  have hd1 : ∀ a ∈ P, d a = 1 → ∀ y ∉ P, d1 d a y 2 a = d a + 1 ∧ d1 d a y 2 y = 1 ∧
      ∀ x ∈ P, x ≠ a → d1 d a y 2 x = d x := by
    intro a ha hda y hy
    have : a ≠ y := fun e => hy (e ▸ ha)
    refine ⟨by simp [d1, this, hda], by simp [d1], fun x hx hxa => ?_⟩
    have : x ≠ y := fun e => hy (e ▸ hx)
    simp [d1, this, hxa]
  have hL : ∀ a ∈ P, d a = 1 → dR G P a ≤ 1 := by
    intro a ha hda
    by_contra hlt
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.1 (not_le.1 hlt)
    rw [mem_filter, mem_compl] at hy hz
    obtain ⟨e1, e2, e3⟩ := hd1 a ha hda y hy.1
    exact hins' y z a hy.1 hz.1 hyz ha hda (hA.1.addLeaf ha hy.1 hy.2 e1 e2 e3) hz.2
  refine ⟨hL, fun z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  -- `z` has no leaf among its neighbours, so its neighbours contribute nothing positive
  have hbz : ∀ p ∈ P, G.Adj z p → 2 - (d p : ℤ) ≤ 0 := by
    intro p hp e
    have h1 : d p ≠ 1 := fun h => hcon p hp h e.symm
    have := hA.val hp; omega
  -- `z` can be hung on any leaf
  have hput : ∀ a ∈ P, d a = 1 → TreeDeg G (insert z P) (d1 d a z 2) := by
    intro a ha hda
    obtain ⟨e1, e2, e3⟩ := hd1 a ha hda z hz
    rcases hA.1.exchange' hO ha hz (hcon a ha hda) ∅ (by simp) with h | h | h
    · exact h _ e1 e2 e3
    · simp at h
    · exfalso
      have h1 := dR_lt (G := G) hz
      have h2 := hL a ha hda
      have h3 : ∑ p ∈ P.filter (G.Adj z), (2 - (d p : ℤ)) ≤ 0 := sum_nonpos fun p hp =>
        hbz p (mem_filter.1 hp).1 (mem_filter.1 hp).2
      simp only [card_empty] at h
      omega
  by_cases hex : ∃ a ∈ P, d a = 1 ∧ 0 < dR G P a
  · obtain ⟨a, ha, hda, hpos⟩ := hex
    obtain ⟨y, hy⟩ := card_pos.1 hpos
    rw [mem_filter, mem_compl] at hy
    have hzy : z ≠ y := by rintro rfl; exact hcon a ha hda hy.2
    exact hins' z y a hz hy.1 hzy ha hda (hput a ha hda) hy.2
  · push Not at hex
    obtain ⟨a, ha, hda⟩ : ∃ a ∈ P, d a = 1 := by
      by_contra hc
      push Not at hc
      have h1 : ∑ p ∈ P, d p ≥ ∑ p ∈ P, 2 := sum_le_sum fun p hp => by
        have := hA.val hp; have := hc p hp; omega
      have h2 := hA.1.sum
      simp at h1; omega
    obtain ⟨y, hy, hyz⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two hr) z
    have hy := mem_compl.1 hy
    have hout : ∀ p ∈ P, d p = 1 → ∀ v ∉ P, ¬ G.Adj p v := by
      intro p hp hdp v hv e
      have h1 : 0 < dR G P p := card_pos.2 ⟨v, mem_filter.2 ⟨mem_compl.2 hv, e⟩⟩
      have := hex p hp hdp; omega
    obtain ⟨e1, e2, e3⟩ := hd1 a ha hda z hz
    have hyP : y ∉ insert z P := by simp [hy, hyz]
    have hza : z ≠ a := fun e => hz (e ▸ ha)
    have hya : y ≠ a := fun e => hy (e ▸ ha)
    rcases (hput a ha hda).exchange' hO (mem_insert_of_mem ha) hyP (hout a ha hda y hy) ∅ (by simp)
      with h | h | h
    · refine hins z y a hz hy hyz.symm ha hda (h _ ?_ ?_ ?_)
      · simp [d1, hya.symm, hza.symm]
      · simp [d1]
      · intro x hx hxa
        have hxy : x ≠ y := by rintro rfl; exact hyP hx
        by_cases hxz : x = z
        · subst hxz; simp [d1, hxy]
        · simp [d1, hxz, hxy, hxa]
    · simp at h
    · have h1 := dR_lt (G := G) hyP
      have h0 := hex a ha hda
      have h2 : dR G (insert z P) a ≤ dR G P a := by
        apply card_le_card
        apply filter_subset_filter
        exact compl_subset_compl.2 (subset_insert _ _)
      have h3 : ∑ p ∈ (insert z P).filter (G.Adj y), (2 - (d1 d a z 2 p : ℤ)) ≤ 1 := by
        calc _ ≤ ∑ p ∈ (insert z P).filter (G.Adj y), (if p = z then (1 : ℤ) else 0) := by
              apply sum_le_sum
              intro p hp
              obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
              by_cases hpz : p = z
              · subst hpz; simp [d1]
              · have hpP : p ∈ P := by simpa [hpz] using hp1
                have hpa : p ≠ a := by
                  rintro rfl; exact hout p ha hda y hy hp2.symm
                rw [e3 p hpP hpa, ite_eq_right hpz]
                have h4 : d p ≠ 1 := fun e => hout p hpP e y hy hp2.symm
                have := hA.val hpP; omega
          _ ≤ 1 := by rw [sum_ite_eq']; split_ifs <;> simp
      simp only [card_empty] at h
      omega

/-- `T` is an admissible tree for `S`: a subtree of `G` with at least two vertices that contains
every vertex outside `S`, with degree `1` or `3` at its vertices in `S` and `2` at the others. -/
structure Admissible (G : SimpleGraph V) (S : Finset V) (T : G.Subgraph) : Prop where
  isTree : T.coe.IsTree
  two_le : 2 ≤ T.verts.ncard
  cover : ∀ v, v ∉ S → v ∈ T.verts
  deg_mem : ∀ v ∈ T.verts, v ∈ S → (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3
  deg_notMem : ∀ v ∈ T.verts, v ∉ S → (T.neighborSet v).ncard = 2

/-- If the Ore-type condition holds, `|S|` is even and an admissible tree exists, then a
spanning admissible tree exists. -/
theorem exists_spanning_admissible (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hS : Even S.card) (h : ∃ T : G.Subgraph, Admissible G S T) :
    ∃ T : G.Subgraph, Admissible G S T ∧ T.IsSpanning := by
  classical
  obtain ⟨T, hT⟩ := h
  have hP : T.verts = ↑T.verts.toFinset := by simp
  have key : ∀ k, ∀ P d, Adm G S P d → 2 ≤ P.card → Pᶜ.card = k → ∃ d', Adm G S univ d' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro P d hA h2 hk
      by_cases hu : P = univ
      · exact ⟨d, hu ▸ hA⟩
      · obtain ⟨P', d', hA', hlt⟩ := extend hO hS hu _ d hA rfl
        have h3 := card_add_card_compl P
        have h4 := card_add_card_compl P'
        exact ih _ (by omega) P' d' hA' (by omega) rfl
  have hc : T.verts.toFinset.card = T.verts.ncard := (Set.ncard_eq_toFinset_card' _).symm
  obtain ⟨d', ⟨T', h1, h2, h3⟩, -, h5⟩ := key _ T.verts.toFinset (fun x => (T.neighborSet x).ncard)
    ⟨⟨T, hP, hT.isTree, fun _ _ => rfl⟩, fun x hx => by simpa using hT.cover x hx,
      fun x hx => ⟨hT.deg_mem x (by simpa using hx), hT.deg_notMem x (by simpa using hx)⟩⟩
    (hc ▸ hT.two_le) rfl
  have hsp : ∀ v, v ∈ T'.verts := by intro v; rw [h1]; simp
  refine ⟨T', ⟨h2, ?_, fun v _ => hsp v, fun v _ hv => ?_, fun v _ hv => ?_⟩, hsp⟩
  · rw [h1, Set.ncard_coe_finset]
    exact hT.two_le.trans (hc ▸ card_le_card (subset_univ _))
  · rw [h3 v (mem_univ v)]; exact (h5 v (mem_univ v)).1 hv
  · rw [h3 v (mem_univ v)]; exact (h5 v (mem_univ v)).2 hv

/-- The same conclusion with the spanning tree as a graph `H ≤ G` on all of `V`. -/
theorem exists_spanning_tree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hS : Even S.card) (h : ∃ T : G.Subgraph, Admissible G S T) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTree ∧
      (∀ v ∈ S, (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 3) ∧
      ∀ v, v ∉ S → (H.neighborSet v).ncard = 2 := by
  obtain ⟨T, hT, hs⟩ := exists_spanning_admissible G hO S hS h
  refine ⟨T.spanningCoe, T.spanningCoe_le, ?_, fun v hv => hT.deg_mem v (hs v) hv,
    fun v hv => hT.deg_notMem v (hs v) hv⟩
  exact (T.spanningCoeEquivCoeOfSpanning hs).isTree_iff.2 hT.isTree

end PartA

end OddTree

namespace OddTree
section PartB
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma TreeDeg.congr {P : Finset V} {d d' : V → ℕ} (h : TreeDeg G P d)
    (hd : ∀ x ∈ P, d' x = d x) : TreeDeg G P d' := by
  obtain ⟨T, h1, h2, h3⟩ := h
  exact ⟨T, h1, h2, fun x hx => (h3 x hx).trans (hd x hx).symm⟩

lemma TreeDeg.single (v : V) {d : V → ℕ} (hd : d v = 0) : TreeDeg G {v} d := by
  refine Rooted.treeDeg (a := v) (f := id) (h := fun _ => 0) ⟨by simp, ?_, ?_, ?_, ?_⟩ ?_ <;>
    simp [rd, ch, hd]

/-- Join two disjoint trees by an edge. -/
lemma TreeDeg.join {P₁ P₂ : Finset V} {d d' : V → ℕ} (h1 : TreeDeg G P₁ d) (h2 : TreeDeg G P₂ d)
    (hdis : Disjoint P₁ P₂) {u v : V} (hu : u ∈ P₁) (hv : v ∈ P₂) (huv : G.Adj u v)
    (e1 : d' u = d u + 1) (e2 : d' v = d v + 1)
    (e3 : ∀ x ∈ P₁ ∪ P₂, x ≠ u → x ≠ v → d' x = d x) : TreeDeg G (P₁ ∪ P₂) d' := by
  obtain ⟨f₁, h₁, r1, D1⟩ := h1.rooted hu
  obtain ⟨f₂, h₂, r2, D2⟩ := h2.rooted hv
  have n12 : ∀ x ∈ P₁, x ∉ P₂ := fun x hx hx' => (disjoint_left.1 hdis) hx hx'
  have huv' : u ≠ v := huv.ne
  let f : V → V := fun x => if x ∈ P₂ then (if x = v then u else f₂ x) else f₁ x
  let h : V → ℕ := fun x => if x ∈ P₂ then h₂ x + h₁ u + 1 else h₁ x
  have fv : f v = u := by simp [f, hv]
  have f1 : ∀ x ∈ P₁, f x = f₁ x := fun x hx => by simp [f, n12 x hx]
  have f2 : ∀ x ∈ P₂, x ≠ v → f x = f₂ x := fun x hx hxv => by simp [f, hx, hxv]
  have g1 : ∀ x ∈ P₁, h x = h₁ x := fun x hx => by simp [h, n12 x hx]
  have g2 : ∀ x ∈ P₂, h x = h₂ x + h₁ u + 1 := fun x hx => by simp [h, hx]
  have hr : Rooted G (P₁ ∪ P₂) u f h := by
    refine ⟨mem_union_left _ hu, ?_, ?_, ?_, ?_⟩ <;> intro x hx hxu <;>
      rcases mem_union.1 hx with hx | hx
    · rw [f1 x hx]; exact mem_union_left _ (r1.mem x hx hxu)
    · by_cases hxv : x = v
      · subst hxv; rw [fv]; exact mem_union_left _ hu
      · rw [f2 x hx hxv]; exact mem_union_right _ (r2.mem x hx hxv)
    · rw [f1 x hx]; exact r1.adj x hx hxu
    · by_cases hxv : x = v
      · subst hxv; rw [fv]; exact huv.symm
      · rw [f2 x hx hxv]; exact r2.adj x hx hxv
    · rw [f1 x hx, g1 x hx, g1 _ (r1.mem x hx hxu)]; exact r1.lt x hx hxu
    · by_cases hxv : x = v
      · subst hxv; rw [fv, g1 u hu, g2 x hx]; omega
      · rw [f2 x hx hxv, g2 x hx, g2 _ (r2.mem x hx hxv)]
        have := r2.lt x hx hxv; omega
    · rw [g1 u hu, g1 x hx]; exact r1.root x hx hxu
    · rw [g1 u hu, g2 x hx]; omega
  refine hr.treeDeg fun q hq => ?_
  have hq' := hq
  rcases mem_union.1 hq with hq | hq
  · have hqv : q ≠ v := fun e => n12 q hq (e ▸ hv)
    by_cases hqu : q = u
    · subst hqu
      have : ch (P₁ ∪ P₂) q f q = insert v (ch P₁ q f₁ q) := by
        ext x; simp only [mem_ch, mem_union, mem_insert]
        constructor
        · rintro ⟨⟨h3, h4 | h4⟩, h5⟩
          · right; rw [f1 x h4] at h5; exact ⟨⟨h3, h4⟩, h5⟩
          · by_cases hxv : x = v
            · exact Or.inl hxv
            · rw [f2 x h4 hxv] at h5
              exact absurd (h5 ▸ r2.mem x h4 hxv) (n12 q hq)
        · rintro (rfl | ⟨⟨h3, h4⟩, h5⟩)
          · exact ⟨⟨huv'.symm, Or.inr hv⟩, fv⟩
          · exact ⟨⟨h3, Or.inl h4⟩, (f1 x h4).trans h5⟩
      rw [e1, ← D1 q hq]; unfold rd
      rw [this, card_insert_of_notMem]
      · simp
      · rw [mem_ch]; exact fun h => n12 v h.1.2 hv
    · have : ch (P₁ ∪ P₂) u f q = ch P₁ u f₁ q := by
        ext x; simp only [mem_ch, mem_union]
        constructor
        · rintro ⟨⟨h3, h4 | h4⟩, h5⟩
          · rw [f1 x h4] at h5; exact ⟨⟨h3, h4⟩, h5⟩
          · by_cases hxv : x = v
            · subst hxv; rw [fv] at h5; exact absurd h5.symm hqu
            · rw [f2 x h4 hxv] at h5
              exact absurd (h5 ▸ r2.mem x h4 hxv) (n12 q hq)
        · rintro ⟨⟨h3, h4⟩, h5⟩
          exact ⟨⟨h3, Or.inl h4⟩, (f1 x h4).trans h5⟩
      rw [e3 q (mem_union_left _ hq) hqu hqv, ← D1 q hq]; unfold rd
      rw [this]
  · have hqu : q ≠ u := fun e => n12 u hu (e ▸ hq)
    have : ch (P₁ ∪ P₂) u f q = ch P₂ v f₂ q := by
      ext x; simp only [mem_ch, mem_union]
      constructor
      · rintro ⟨⟨h3, h4 | h4⟩, h5⟩
        · rw [f1 x h4] at h5
          exact absurd hq (n12 q (h5 ▸ r1.mem x h4 h3))
        · by_cases hxv : x = v
          · subst hxv; rw [fv] at h5; exact absurd h5.symm hqu
          · rw [f2 x h4 hxv] at h5; exact ⟨⟨hxv, h4⟩, h5⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨⟨fun e => n12 u hu (e ▸ h4), Or.inr h4⟩, (f2 x h4 h3).trans h5⟩
    by_cases hqv : q = v
    · subst hqv
      rw [e2, ← D2 q hq]; unfold rd
      rw [this]; simp [hqu]
    · rw [e3 q hq' hqu hqv, ← D2 q hq]; unfold rd
      rw [this]; simp [hqu, hqv]

/-- Delete the edge from `x` to its parent. -/
lemma Rooted.split {P : Finset V} {a : V} {f : V → V} {h : V → ℕ} (hr : Rooted G P a f h)
    {x : V} (hx : x ∈ P) (hxa : x ≠ a) {d : V → ℕ} (hd : ∀ q ∈ P, rd P a f q = d q) :
    ∃ P₁ P₂, Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = P ∧ f x ∈ P₁ ∧ x ∈ P₂ ∧
      ∀ d' : V → ℕ, d' (f x) + 1 = d (f x) → d' x + 1 = d x →
        (∀ q ∈ P, q ≠ x → q ≠ f x → d' q = d q) → TreeDeg G P₁ d' ∧ TreeDeg G P₂ d' := by
  classical
  -- descendants of `x`
  have hD : ∃ D : V → Prop, D x ∧ (∀ u ∈ P, u ≠ a → u ≠ x → (D u ↔ D (f u))) ∧
      ∀ u ∈ P, D u → u = x ∨ h x < h u := by
    refine ⟨fun u => ∃ k, f^[k] u = x ∧ ∀ i < k, f^[i] u ∈ P ∧ f^[i] u ≠ a, ⟨0, rfl, by simp⟩, ?_, ?_⟩
    · intro u hu hua hux
      constructor
      · rintro ⟨k, h1, h2⟩
        cases k with
        | zero => exact absurd h1 hux
        | succ k =>
          refine ⟨k, by simpa using h1, fun i hi => ?_⟩
          simpa using h2 (i + 1) (by omega)
      · rintro ⟨k, h1, h2⟩
        refine ⟨k + 1, by simpa using h1, fun i hi => ?_⟩
        cases i with
        | zero => exact ⟨hu, hua⟩
        | succ i => simpa using h2 i (by omega)
    · rintro u hu ⟨k, h1, h2⟩
      induction k generalizing u with
      | zero => exact Or.inl h1
      | succ k ih =>
        right
        have h0 := h2 0 (by omega)
        have h3 := hr.lt u h0.1 h0.2
        rcases ih (f u) (hr.mem u h0.1 h0.2) (by simpa using h1)
          (fun i hi => by simpa using h2 (i + 1) (by omega)) with e | e
        · rw [e] at h3; exact h3
        · omega
  obtain ⟨D, Dx, Df, Dh⟩ := hD
  have hfx := hr.mem x hx hxa
  have hDfx : ¬ D (f x) := by
    intro e
    have := hr.lt x hx hxa
    rcases Dh _ hfx e with e | e
    · rw [e] at this; omega
    · omega
  have hDa : ¬ D a := by
    intro e
    have := hr.root x hx hxa
    rcases Dh _ hr.ha e with e | e
    · exact hxa e.symm
    · omega
  refine ⟨P.filter (¬ D ·), P.filter D, ?_, ?_, mem_filter.2 ⟨hfx, hDfx⟩, mem_filter.2 ⟨hx, Dx⟩, ?_⟩
  · rw [disjoint_left]; intro u h1 h2
    exact (mem_filter.1 h1).2 (mem_filter.1 h2).2
  · ext u; simp only [mem_union, mem_filter]; tauto
  intro d' e1 e2 e3
  constructor
  · refine Rooted.treeDeg (a := a) (f := f) (h := h) ⟨mem_filter.2 ⟨hr.ha, hDa⟩, ?_, ?_, ?_, ?_⟩ ?_
    · intro u hu hua
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      have hux : u ≠ x := fun e => h2 (e ▸ Dx)
      exact mem_filter.2 ⟨hr.mem u h1 hua, fun e => h2 ((Df u h1 hua hux).2 e)⟩
    · exact fun u hu hua => hr.adj u (mem_filter.1 hu).1 hua
    · exact fun u hu hua => hr.lt u (mem_filter.1 hu).1 hua
    · exact fun u hu hua => hr.root u (mem_filter.1 hu).1 hua
    · intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      have hqx : q ≠ x := fun e => h2 (e ▸ Dx)
      have key : ∀ u, u ∈ ch P a f q → u ≠ x → u ∈ ch (P.filter (¬ D ·)) a f q := by
        intro u hu hux
        rw [mem_ch] at hu ⊢
        refine ⟨⟨hu.1.1, mem_filter.2 ⟨hu.1.2, fun e => h2 ?_⟩⟩, hu.2⟩
        rw [← hu.2]; exact (Df u hu.1.2 hu.1.1 hux).1 e
      have key' : ∀ u, u ∈ ch (P.filter (¬ D ·)) a f q → u ∈ ch P a f q ∧ u ≠ x := by
        intro u hu
        rw [mem_ch] at hu ⊢
        have := mem_filter.1 hu.1.2
        exact ⟨⟨⟨hu.1.1, this.1⟩, hu.2⟩, fun e => this.2 (e ▸ Dx)⟩
      by_cases hqf : q = f x
      · subst hqf
        have : ch P a f (f x) = insert x (ch (P.filter (¬ D ·)) a f (f x)) := by
          ext u; rw [mem_insert]
          constructor
          · intro hu; by_cases hux : u = x
            · exact Or.inl hux
            · exact Or.inr (key u hu hux)
          · rintro (rfl | hu)
            · exact mem_ch.2 ⟨⟨hxa, hx⟩, rfl⟩
            · exact (key' u hu).1
        have h3 := hd _ h1
        unfold rd at h3 ⊢
        rw [this, card_insert_of_notMem (fun hu => (key' x hu).2 rfl)] at h3
        omega
      · have : ch P a f q = ch (P.filter (¬ D ·)) a f q := by
          ext u
          constructor
          · intro hu
            refine key u hu ?_
            rintro rfl; exact hqf (mem_ch.1 hu).2.symm
          · exact fun hu => (key' u hu).1
        rw [e3 q h1 hqx hqf, ← hd q h1]; unfold rd; rw [this]
  · refine Rooted.treeDeg (a := x) (f := f) (h := h) ⟨mem_filter.2 ⟨hx, Dx⟩, ?_, ?_, ?_, ?_⟩ ?_
    · intro u hu hux
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      have hua : u ≠ a := fun e => hDa (e ▸ h2)
      exact mem_filter.2 ⟨hr.mem u h1 hua, (Df u h1 hua hux).1 h2⟩
    · intro u hu _
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      exact hr.adj u h1 fun e => hDa (e ▸ h2)
    · intro u hu _
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      exact hr.lt u h1 fun e => hDa (e ▸ h2)
    · intro u hu hux
      obtain ⟨h1, h2⟩ := mem_filter.1 hu
      exact (Dh u h1 h2).resolve_left hux
    · intro q hq
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      have hqa : q ≠ a := fun e => hDa (e ▸ h2)
      have hqf : q ≠ f x := fun e => hDfx (e ▸ h2)
      have : ch P a f q = ch (P.filter D) x f q := by
        ext u; rw [mem_ch, mem_ch]
        constructor
        · rintro ⟨⟨h3, h4⟩, h5⟩
          have hux : u ≠ x := by rintro rfl; exact hqf h5.symm
          exact ⟨⟨hux, mem_filter.2 ⟨h4, (Df u h4 h3 hux).2 (h5 ▸ h2)⟩⟩, h5⟩
        · rintro ⟨⟨h3, h4⟩, h5⟩
          obtain ⟨h6, h7⟩ := mem_filter.1 h4
          exact ⟨⟨fun e => hDa (e ▸ h7), h6⟩, h5⟩
      have h3 := hd q h1
      unfold rd at h3 ⊢
      rw [this, ite_eq_right hqa] at h3
      by_cases hqx : q = x
      · subst hqx; simp; omega
      · rw [ite_eq_right hqx, e3 q h1 hqx hqf]; exact h3

variable [DecidableRel G.Adj]

/-- count of the vertices whose parent lies in `B` -/
lemma card_children {P : Finset V} {a : V} {f : V → V} {d : V → ℕ}
    (hd : ∀ x ∈ P, rd P a f x = d x) (B : Finset V) (hB : B ⊆ P) (haB : a ∉ B) :
    (((P.erase a).filter (f · ∈ B)).card : ℤ) = ∑ p ∈ B, ((d p : ℤ) - 1) := by
  rw [card_eq_sum_card_fiberwise (s := (P.erase a).filter (f · ∈ B)) (t := B) (f := f)]
  · push_cast
    apply sum_congr rfl
    intro p hp
    have hpP : p ∈ P := hB hp
    have hpa : p ≠ a := fun e => haB (e ▸ hp)
    have e1 : ((P.erase a).filter (f · ∈ B)).filter (f · = p) = ch P a f p := by
      ext u; simp only [mem_filter, mem_ch, mem_erase]
      constructor
      · tauto
      · rintro ⟨h3, rfl⟩; exact ⟨⟨h3, hp⟩, rfl⟩
    have := hd p hpP
    unfold rd at this
    rw [ite_eq_right hpa] at this
    rw [e1]; omega
  · intro u hu
    exact mem_coe.2 (mem_filter.1 (mem_coe.1 hu)).2

/-- Rotation at an end `u`, freeing a neighbour of `v`; or a count. -/
lemma TreeDeg.rotate {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) {u v : V} (hu : u ∈ P)
    (huv : ¬ G.Adj v u) (h2 : ∀ p ∈ P, G.Adj v p → 2 ≤ d p) :
    (∃ p ∈ P, p ≠ u ∧ G.Adj v p ∧ ∀ d' : V → ℕ, d' u = d u + 1 → d' p + 1 = d p →
      (∀ x ∈ P, x ≠ u → x ≠ p → d' x = d x) → TreeDeg G P d') ∨
    (P.filter (G.Adj u)).card + (P.filter (G.Adj v)).card + 1 ≤ P.card := by
  obtain ⟨f, h, hr, hd⟩ := hT.rooted hu
  by_cases h1 : ∃ x ∈ P, x ≠ u ∧ G.Adj u x ∧ G.Adj v (f x)
  · left
    obtain ⟨x, hx, hxu, hux, hvf⟩ := h1
    have hfu : f x ≠ u := fun e => huv (e ▸ hvf)
    obtain ⟨hr', r1, r2, r3⟩ := hr.reattach hx hxu hfu hux
    have hfP := hr.mem x hx hxu
    refine ⟨f x, hfP, hfu, hvf, fun d' e1 e2 e3 => hr'.treeDeg fun q hq => ?_⟩
    by_cases hqu : q = u
    · subst hqu; rw [r1, hd _ hq, e1]
    by_cases hqf : q = f x
    · subst hqf; rw [hd _ hq] at r2; omega
    · rw [r3 q hqu hqf, hd q hq, e3 q hq hqu hqf]
  · right
    push Not at h1
    have hB := card_children hd (P.filter (G.Adj v)) (filter_subset _ _)
      (fun e => huv (mem_filter.1 e).2)
    have h3 : ((P.filter (G.Adj v)).card : ℤ) ≤ ∑ p ∈ P.filter (G.Adj v), ((d p : ℤ) - 1) := by
      rw [card_eq_sum_ones]; push_cast
      apply sum_le_sum; intro p hp
      have := h2 p (mem_filter.1 hp).1 (mem_filter.1 hp).2; omega
    have h4 : Disjoint ((P.erase u).filter (f · ∈ P.filter (G.Adj v))) (P.filter (G.Adj u)) := by
      rw [disjoint_left]; intro x hx hx'
      obtain ⟨h5, h6⟩ := mem_filter.1 hx
      exact h1 x (mem_erase.1 h5).2 (mem_erase.1 h5).1 (mem_filter.1 hx').2 (mem_filter.1 h6).2
    have h5 : ((P.erase u).filter (f · ∈ P.filter (G.Adj v))) ∪ (P.filter (G.Adj u)) ⊆
        P.erase u := by
      apply union_subset (filter_subset _ _)
      intro x hx
      have := mem_filter.1 hx
      exact mem_erase.2 ⟨this.2.ne.symm, this.1⟩
    have h6 := card_le_card h5
    rw [card_union_of_disjoint h4] at h6
    have := card_erase_add_one hu
    omega

/-- Cutting a tree between consecutive neighbours of `u` and `v`; or a count. -/
lemma TreeDeg.cut {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) {u v a : V} (ha : a ∈ P)
    (hda : d a ≤ 1) (h2 : ∀ p ∈ P, G.Adj u p → 2 ≤ d p) (h2' : ∀ p ∈ P, G.Adj v p → 2 ≤ d p) :
    (∃ P₁ P₂ p x, Disjoint P₁ P₂ ∧ P₁ ∪ P₂ = P ∧ p ∈ P₁ ∧ x ∈ P₂ ∧ G.Adj u p ∧ G.Adj v x ∧
      ∀ d' : V → ℕ, d' p + 1 = d p → d' x + 1 = d x →
        (∀ q ∈ P, q ≠ x → q ≠ p → d' q = d q) → TreeDeg G P₁ d' ∧ TreeDeg G P₂ d') ∨
    (P.filter (G.Adj u)).card + (P.filter (G.Adj v)).card + 1 ≤ P.card := by
  obtain ⟨f, h, hr, hd⟩ := hT.rooted ha
  have hua : ¬ G.Adj u a := fun e => by have := h2 a ha e; omega
  have hva : ¬ G.Adj v a := fun e => by have := h2' a ha e; omega
  by_cases h1 : ∃ x ∈ P, x ≠ a ∧ G.Adj v x ∧ G.Adj u (f x)
  · left
    obtain ⟨x, hx, hxa, hvx, huf⟩ := h1
    obtain ⟨P₁, P₂, i1, i2, i3, i4, i5⟩ := hr.split hx hxa hd
    exact ⟨P₁, P₂, f x, x, i1, i2, i3, i4, huf, hvx, i5⟩
  · right
    push Not at h1
    have hB := card_children hd (P.filter (G.Adj u)) (filter_subset _ _)
      (fun e => hua (mem_filter.1 e).2)
    have h3 : ((P.filter (G.Adj u)).card : ℤ) ≤ ∑ p ∈ P.filter (G.Adj u), ((d p : ℤ) - 1) := by
      rw [card_eq_sum_ones]; push_cast
      apply sum_le_sum; intro p hp
      have := h2 p (mem_filter.1 hp).1 (mem_filter.1 hp).2; omega
    have h4 : Disjoint ((P.erase a).filter (f · ∈ P.filter (G.Adj u))) (P.filter (G.Adj v)) := by
      rw [disjoint_left]; intro x hx hx'
      obtain ⟨h5, h6⟩ := mem_filter.1 hx
      exact h1 x (mem_erase.1 h5).2 (mem_erase.1 h5).1 (mem_filter.1 hx').2 (mem_filter.1 h6).2
    have h5 : ((P.erase a).filter (f · ∈ P.filter (G.Adj u))) ∪ (P.filter (G.Adj v)) ⊆
        P.erase a := by
      apply union_subset (filter_subset _ _)
      intro x hx
      have := mem_filter.1 hx
      exact mem_erase.2 ⟨fun e => hva (e ▸ this.2), this.1⟩
    have h6 := card_le_card h5
    rw [card_union_of_disjoint h4] at h6
    have := card_erase_add_one ha
    omega

end PartB

end OddTree

namespace OddTree
section PartC
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `𝒬` is a family of disjoint trees of `G` with degrees `d` and union `U`. -/
structure Fam (G : SimpleGraph V) (U : Finset V) (𝒬 : Finset (Finset V)) (d : V → ℕ) : Prop where
  tree : ∀ Q ∈ 𝒬, TreeDeg G Q d
  uniq : ∀ Q ∈ 𝒬, ∀ Q' ∈ 𝒬, ∀ x ∈ Q, x ∈ Q' → Q = Q'
  mem : ∀ x, x ∈ U ↔ ∃ Q ∈ 𝒬, x ∈ Q

lemma Fam.replace {U E : Finset V} {𝒬 𝒜 ℬ : Finset (Finset V)} {d d' : V → ℕ} (h : Fam G U 𝒬 d)
    (hA : 𝒜 ⊆ 𝒬) (hE : ∀ x ∈ E, x ∉ U) (hB : ∀ B ∈ ℬ, TreeDeg G B d')
    (hu : ∀ B ∈ ℬ, ∀ B' ∈ ℬ, ∀ x ∈ B, x ∈ B' → B = B')
    (hm : ∀ x, (∃ B ∈ ℬ, x ∈ B) ↔ (∃ A ∈ 𝒜, x ∈ A) ∨ x ∈ E)
    (hd : ∀ Q ∈ 𝒬, Q ∉ 𝒜 → ∀ x ∈ Q, d' x = d x) :
    Fam G (U ∪ E) ((𝒬 \ 𝒜) ∪ ℬ) d' := by
  have key : ∀ Q ∈ 𝒬 \ 𝒜, ∀ B ∈ ℬ, ∀ x ∈ Q, x ∉ B := by
    intro Q hQ B hB x hx hx'
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hQ
    rcases (hm x).1 ⟨B, hB, hx'⟩ with ⟨A, h3, h4⟩ | h3
    · exact h2 (h.uniq Q h1 A (hA h3) x hx h4 ▸ h3)
    · exact hE x h3 ((h.mem x).2 ⟨Q, h1, hx⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rcases mem_union.1 hQ with hQ | hQ
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hQ
      exact (h.tree Q h1).congr (hd Q h1 h2)
    · exact hB Q hQ
  · intro Q hQ Q' hQ' x hx hx'
    rcases mem_union.1 hQ with hQ | hQ <;> rcases mem_union.1 hQ' with hQ' | hQ'
    · exact h.uniq Q (mem_sdiff.1 hQ).1 Q' (mem_sdiff.1 hQ').1 x hx hx'
    · exact (key Q hQ Q' hQ' x hx hx').elim
    · exact (key Q' hQ' Q hQ x hx' hx).elim
    · exact hu Q hQ Q' hQ' x hx hx'
  · intro x
    rw [mem_union, h.mem]
    constructor
    · rintro (⟨Q, hQ, hx⟩ | hx)
      · by_cases hQA : Q ∈ 𝒜
        · obtain ⟨B, hB, hx'⟩ := (hm x).2 (Or.inl ⟨Q, hQA, hx⟩)
          exact ⟨B, mem_union_right _ hB, hx'⟩
        · exact ⟨Q, mem_union_left _ (mem_sdiff.2 ⟨hQ, hQA⟩), hx⟩
      · obtain ⟨B, hB, hx'⟩ := (hm x).2 (Or.inr hx)
        exact ⟨B, mem_union_right _ hB, hx'⟩
    · rintro ⟨Q, hQ, hx⟩
      rcases mem_union.1 hQ with hQ | hQ
      · exact Or.inl ⟨Q, (mem_sdiff.1 hQ).1, hx⟩
      · rcases (hm x).1 ⟨Q, hQ, hx⟩ with ⟨A, h1, h2⟩ | h1
        · exact Or.inl ⟨A, hA h1, h2⟩
        · exact Or.inr h1

lemma Fam.disj {U : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ} (h : Fam G U 𝒬 d)
    {Q Q' : Finset V} (hQ : Q ∈ 𝒬) (hQ' : Q' ∈ 𝒬) (hne : Q ≠ Q') : Disjoint Q Q' := by
  rw [disjoint_left]; intro x h1 h2; exact hne (h.uniq Q hQ Q' hQ' x h1 h2)

lemma Fam.sum {U : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ} (h : Fam G U 𝒬 d)
    (g : V → ℕ) : ∑ x ∈ U, g x = ∑ Q ∈ 𝒬, ∑ x ∈ Q, g x := by
  have : U = 𝒬.biUnion id := by ext x; rw [h.mem]; simp
  rw [this, sum_biUnion]
  · rfl
  · intro Q hQ Q' hQ' hne; exact h.disj hQ hQ' hne

/-- A tree has a vertex of degree at most one. -/
lemma TreeDeg.end' {P : Finset V} {d : V → ℕ} (h : TreeDeg G P d) : ∃ a ∈ P, d a ≤ 1 := by
  by_contra hc
  push Not at hc
  have h1 := h.sum
  have h2 : ∑ x ∈ P, 2 ≤ ∑ x ∈ P, d x := sum_le_sum fun x hx => hc x hx
  simp at h2; omega

/-- Cover by disjoint paths (trees with all degrees at most two). -/
def Cover (G : SimpleGraph V) (W : Finset V) (𝒬 : Finset (Finset V)) (d : V → ℕ) : Prop :=
  Fam G W 𝒬 d ∧ ∀ x ∈ W, d x ≤ 2

lemma cover_exists (W : Finset V) : ∃ 𝒬 d, Cover G W 𝒬 d := by
  refine ⟨W.image fun x => {x}, fun _ => 0, ⟨?_, ?_, ?_⟩, by simp⟩
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := mem_image.1 hQ
    exact TreeDeg.single x rfl
  · intro Q hQ Q' hQ' x hx hx'
    obtain ⟨y, -, rfl⟩ := mem_image.1 hQ
    obtain ⟨z, -, rfl⟩ := mem_image.1 hQ'
    rw [mem_singleton] at hx hx'; rw [← hx, ← hx']
  · intro x; simp

lemma cover_min (W : Finset V) : ∃ 𝒬 d, Cover G W 𝒬 d ∧
    ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card := by
  classical
  have h : ∃ n, ∃ 𝒬 d, Cover G W 𝒬 d ∧ 𝒬.card = n := by
    obtain ⟨𝒬, d, h⟩ := cover_exists (G := G) W
    exact ⟨_, 𝒬, d, h, rfl⟩
  obtain ⟨𝒬, d, h1, h2⟩ := Nat.find_spec h
  exact ⟨𝒬, d, h1, fun 𝒬' d' h' => h2 ▸ Nat.find_min' h ⟨𝒬', d', h', rfl⟩⟩

/-- No replacement of members of a minimum cover by fewer trees. -/
lemma Cover.no_replace {W : Finset V} {𝒬 𝒜 ℬ : Finset (Finset V)} {d d' : V → ℕ}
    (h : Cover G W 𝒬 d) (hmin : ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card)
    (hA : 𝒜 ⊆ 𝒬) (hB : ∀ B ∈ ℬ, TreeDeg G B d')
    (hu : ∀ B ∈ ℬ, ∀ B' ∈ ℬ, ∀ x ∈ B, x ∈ B' → B = B')
    (hm : ∀ x, (∃ B ∈ ℬ, x ∈ B) ↔ (∃ A ∈ 𝒜, x ∈ A))
    (hd : ∀ Q ∈ 𝒬, Q ∉ 𝒜 → ∀ x ∈ Q, d' x = d x)
    (h2 : ∀ x ∈ W, d' x ≤ 2) : 𝒜.card ≤ ℬ.card := by
  have := h.1.replace (E := ∅) hA (by simp) hB hu (by simpa using hm) hd
  rw [union_empty] at this
  have h3 := hmin _ _ ⟨this, h2⟩
  have h4 := card_union_le (𝒬 \ 𝒜) ℬ
  have h5 := card_sdiff_add_card_eq_card hA
  omega

variable [DecidableRel G.Adj]

lemma Cover.ends_not_adj {W : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ}
    (h : Cover G W 𝒬 d) (hmin : ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card)
    {Q₁ Q₂ : Finset V} (h1 : Q₁ ∈ 𝒬) (h2 : Q₂ ∈ 𝒬) (hne : Q₁ ≠ Q₂) {u v : V} (hu : u ∈ Q₁)
    (hv : v ∈ Q₂) (du : d u ≤ 1) (dv : d v ≤ 1) : ¬ G.Adj u v := by
  intro huv
  have huv' := huv.ne
  let d' : V → ℕ := fun x => if x = u then d u + 1 else if x = v then d v + 1 else d x
  have hT : TreeDeg G (Q₁ ∪ Q₂) d' := (h.1.tree _ h1).join (h.1.tree _ h2) (h.1.disj h1 h2 hne)
    hu hv huv (by simp [d']) (by simp [d', huv'.symm]) (fun x _ hx hx' => by simp [d', hx, hx'])
  have := h.no_replace hmin (𝒜 := {Q₁, Q₂}) (ℬ := {Q₁ ∪ Q₂}) (d' := d')
    (by intro Q hQ; simp at hQ; rcases hQ with rfl | rfl <;> assumption)
    (by simpa using hT) (by simp) (by intro x; simp) ?_ ?_
  · rw [card_pair hne] at this; simp at this
  · intro Q hQ hQA x hx
    simp only [mem_insert, mem_singleton, not_or] at hQA
    have hxu : x ≠ u := by rintro rfl; exact hQA.1 (h.1.uniq _ hQ _ h1 x hx hu)
    have hxv : x ≠ v := by rintro rfl; exact hQA.2 (h.1.uniq _ hQ _ h2 x hx hv)
    simp [d', hxu, hxv]
  · intro x hx
    have := h.2 x hx
    simp only [d']; split_ifs <;> omega

lemma Cover.two_le {W : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ}
    (h : Cover G W 𝒬 d) (hmin : ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card)
    {Q₁ Q₂ : Finset V} (h1 : Q₁ ∈ 𝒬) (h2 : Q₂ ∈ 𝒬) (hne : Q₁ ≠ Q₂) {u : V} (hu : u ∈ Q₁)
    (du : d u ≤ 1) : ∀ p ∈ Q₂, G.Adj u p → 2 ≤ d p := by
  intro p hp e
  by_contra hc
  exact h.ends_not_adj hmin h1 h2 hne hu hp du (by omega) e

/-- Own path: count. -/
lemma Cover.own {W : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ}
    (h : Cover G W 𝒬 d) (hmin : ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card)
    {Q₁ Q₂ : Finset V} (h1 : Q₁ ∈ 𝒬) (h2 : Q₂ ∈ 𝒬) (hne : Q₁ ≠ Q₂) {u v : V} (hu : u ∈ Q₁)
    (hv : v ∈ Q₂) (du : d u ≤ 1) (dv : d v ≤ 1) :
    (Q₁.filter (G.Adj u)).card + (Q₁.filter (G.Adj v)).card + 1 ≤ Q₁.card := by
  have hnuv := h.ends_not_adj hmin h1 h2 hne hu hv du dv
  rcases (h.1.tree _ h1).rotate hu (fun e => hnuv e.symm)
    (h.two_le hmin h2 h1 hne.symm hv dv) with ⟨p, hp, hpu, hvp, hT⟩ | h'
  swap
  · exact h'
  exfalso
  have hdis := h.1.disj h1 h2 hne
  have hvQ : v ∉ Q₁ := fun e => (disjoint_left.1 hdis) e hv
  have hvu : v ≠ u := fun e => hvQ (e ▸ hu)
  have hvp' : v ≠ p := fun e => hvQ (e ▸ hp)
  have hdp := h.two_le hmin h2 h1 hne.symm hv dv p hp hvp
  let d₁ : V → ℕ := fun x => if x = u then d u + 1 else if x = p then d p - 1 else d x
  let d' : V → ℕ := fun x => if x = u then d u + 1 else if x = v then d v + 1 else d x
  have hT1 : TreeDeg G Q₁ d₁ := hT d₁ (by simp [d₁]) (by simp [d₁, hpu]; omega)
    (fun x _ hx hx' => by simp [d₁, hx, hx'])
  have hT2 : TreeDeg G Q₂ d₁ := (h.1.tree _ h2).congr fun x hx => by
    have h3 : x ≠ u := by rintro rfl; exact (disjoint_left.1 hdis) hu hx
    have h4 : x ≠ p := by rintro rfl; exact (disjoint_left.1 hdis) hp hx
    simp [d₁, h3, h4]
  have hT' : TreeDeg G (Q₁ ∪ Q₂) d' := hT1.join hT2 hdis hp hv hvp.symm
    (by simp [d', d₁, hpu, hvp'.symm]; omega) (by simp [d', d₁, hvu, hvp'])
    (fun x _ hx hx' => by simp [d', d₁, hx, hx'])
  have := h.no_replace hmin (𝒜 := {Q₁, Q₂}) (ℬ := {Q₁ ∪ Q₂}) (d' := d')
    (by intro Q hQ; simp at hQ; rcases hQ with rfl | rfl <;> assumption)
    (by simpa using hT') (by simp) (by intro x; simp) ?_ ?_
  · rw [card_pair hne] at this; simp at this
  · intro Q hQ hQA x hx
    simp only [mem_insert, mem_singleton, not_or] at hQA
    have hxu : x ≠ u := by rintro rfl; exact hQA.1 (h.1.uniq _ hQ _ h1 x hx hu)
    have hxv : x ≠ v := by rintro rfl; exact hQA.2 (h.1.uniq _ hQ _ h2 x hx hv)
    simp [d', hxu, hxv]
  · intro x hx
    have := h.2 x hx
    simp only [d']; split_ifs <;> omega

/-- Third path: count. -/
lemma Cover.third {W : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ}
    (h : Cover G W 𝒬 d) (hmin : ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card)
    {Q₁ Q₂ Q : Finset V} (h1 : Q₁ ∈ 𝒬) (h2 : Q₂ ∈ 𝒬) (h3 : Q ∈ 𝒬) (hne : Q₁ ≠ Q₂)
    (n1 : Q₁ ≠ Q) (n2 : Q₂ ≠ Q) {u v : V} (hu : u ∈ Q₁)
    (hv : v ∈ Q₂) (du : d u ≤ 1) (dv : d v ≤ 1) :
    (Q.filter (G.Adj u)).card + (Q.filter (G.Adj v)).card + 1 ≤ Q.card := by
  obtain ⟨a, ha, hda⟩ := (h.1.tree _ h3).end'
  have k1 := h.two_le hmin h1 h3 n1 hu du
  have k2 := h.two_le hmin h2 h3 n2 hv dv
  rcases (h.1.tree _ h3).cut ha hda k1 k2 with ⟨P₁, P₂, p, x, i1, i2, hp, hx, hup, hvx, hT⟩ | h'
  swap
  · exact h'
  exfalso
  have q1 : ∀ y ∈ Q₁, y ∉ Q := fun y hy => disjoint_left.1 (h.1.disj h1 h3 n1) hy
  have q2 : ∀ y ∈ Q₂, y ∉ Q := fun y hy => disjoint_left.1 (h.1.disj h2 h3 n2) hy
  have q12 : ∀ y ∈ Q₁, y ∉ Q₂ := fun y hy => disjoint_left.1 (h.1.disj h1 h2 hne) hy
  have hpQ : p ∈ Q := i2 ▸ mem_union_left _ hp
  have hxQ : x ∈ Q := i2 ▸ mem_union_right _ hx
  have s1 : ∀ y ∈ P₁, y ∈ Q := fun y hy => i2 ▸ mem_union_left _ hy
  have s2 : ∀ y ∈ P₂, y ∈ Q := fun y hy => i2 ▸ mem_union_right _ hy
  have hpx : p ≠ x := by rintro rfl; exact disjoint_left.1 i1 hp hx
  have hup' : p ≠ u := by rintro rfl; exact q1 _ hu hpQ
  have hux : x ≠ u := by rintro rfl; exact q1 _ hu hxQ
  have hvp' : p ≠ v := by rintro rfl; exact q2 _ hv hpQ
  have hvx' : x ≠ v := by rintro rfl; exact q2 _ hv hxQ
  have huv : u ≠ v := by rintro rfl; exact q12 _ hu hv
  have dp := k1 p hpQ hup
  have dx := k2 x hxQ hvx
  let d₁ : V → ℕ := fun y => if y = p then d p - 1 else if y = x then d x - 1 else d y
  let d' : V → ℕ := fun y => if y = u then d u + 1 else if y = v then d v + 1 else d y
  obtain ⟨t1, t2⟩ := hT d₁ (by simp [d₁]; omega) (by simp [d₁, hpx.symm]; omega)
    (fun y _ hy hy' => by simp [d₁, hy, hy'])
  have u1 : TreeDeg G Q₁ d₁ := (h.1.tree _ h1).congr fun y hy => by
    have h3 : y ≠ p := by rintro rfl; exact q1 _ hy hpQ
    have h4 : y ≠ x := by rintro rfl; exact q1 _ hy hxQ
    simp [d₁, h3, h4]
  have u2 : TreeDeg G Q₂ d₁ := (h.1.tree _ h2).congr fun y hy => by
    have h3 : y ≠ p := by rintro rfl; exact q2 _ hy hpQ
    have h4 : y ≠ x := by rintro rfl; exact q2 _ hy hxQ
    simp [d₁, h3, h4]
  have D1 : Disjoint Q₁ P₁ := disjoint_left.2 fun y hy hy' => q1 y hy (s1 y hy')
  have D2 : Disjoint Q₂ P₂ := disjoint_left.2 fun y hy hy' => q2 y hy (s2 y hy')
  have T1 : TreeDeg G (Q₁ ∪ P₁) d' := u1.join t1 D1 hu hp hup
    (by simp [d', d₁, hup'.symm, hux.symm]) (by simp [d', d₁, hup', hvp']; omega) (by
      intro y hy hy1 hy2
      have h4 : y ≠ v := by
        rintro rfl; rcases mem_union.1 hy with hy | hy
        · exact q12 _ hy hv
        · exact q2 _ hv (s1 _ hy)
      have h5 : y ≠ x := by
        rintro rfl; rcases mem_union.1 hy with hy | hy
        · exact q1 _ hy hxQ
        · exact disjoint_left.1 i1 hy hx
      simp [d', d₁, hy1, hy2, h4, h5])
  have T2 : TreeDeg G (Q₂ ∪ P₂) d' := u2.join t2 D2 hv hx hvx
    (by simp [d', d₁, hvp'.symm, hvx'.symm, huv.symm])
    (by simp [d', d₁, hux, hvx', hpx.symm]; omega) (by
      intro y hy hy1 hy2
      have h4 : y ≠ u := by
        rintro rfl; rcases mem_union.1 hy with hy | hy
        · exact q12 _ hu hy
        · exact q1 _ hu (s2 _ hy)
      have h5 : y ≠ p := by
        rintro rfl; rcases mem_union.1 hy with hy | hy
        · exact q2 _ hy hpQ
        · exact disjoint_left.1 i1 hp hy
      simp [d', d₁, hy1, hy2, h4, h5])
  have D : ∀ y ∈ Q₁ ∪ P₁, y ∉ Q₂ ∪ P₂ := by
    intro y hy hy'
    rcases mem_union.1 hy with hy | hy <;> rcases mem_union.1 hy' with hy' | hy'
    · exact q12 y hy hy'
    · exact q1 y hy (s2 y hy')
    · exact q2 y hy' (s1 y hy)
    · exact disjoint_left.1 i1 hy hy'
  have := h.no_replace hmin (𝒜 := {Q₁, Q₂, Q}) (ℬ := {Q₁ ∪ P₁, Q₂ ∪ P₂}) (d' := d')
    (by intro Q hQ; simp at hQ; rcases hQ with rfl | rfl | rfl <;> assumption)
    (by simpa using ⟨T1, T2⟩) ?_ ?_ ?_ ?_
  · have h5 : ({Q₁, Q₂, Q} : Finset (Finset V)).card = 3 :=
      card_eq_three.2 ⟨_, _, _, hne, n1, n2, rfl⟩
    have := card_le_two (a := Q₁ ∪ P₁) (b := Q₂ ∪ P₂)
    omega
  · intro B hB B' hB' y hy hy'
    simp only [mem_insert, mem_singleton] at hB hB'
    rcases hB with rfl | rfl <;> rcases hB' with rfl | rfl
    · rfl
    · exact (D y hy hy').elim
    · exact (D y hy' hy).elim
    · rfl
  · intro y
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left, ← i2, mem_union]
    tauto
  · intro Q' hQ hQA y hy
    simp only [mem_insert, mem_singleton, not_or] at hQA
    have hxu : y ≠ u := by rintro rfl; exact hQA.1 (h.1.uniq _ hQ _ h1 y hy hu)
    have hxv : y ≠ v := by rintro rfl; exact hQA.2.1 (h.1.uniq _ hQ _ h2 y hy hv)
    simp [d', hxu, hxv]
  · intro y hy
    have := h.2 y hy
    simp only [d']; split_ifs <;> omega

lemma Cover.ineq {W : Finset V} {𝒬 : Finset (Finset V)} {d : V → ℕ}
    (h : Cover G W 𝒬 d) (hmin : ∀ 𝒬' d', Cover G W 𝒬' d' → 𝒬.card ≤ 𝒬'.card)
    {Q₁ Q₂ : Finset V} (h1 : Q₁ ∈ 𝒬) (h2 : Q₂ ∈ 𝒬) (hne : Q₁ ≠ Q₂) {u v : V} (hu : u ∈ Q₁)
    (hv : v ∈ Q₂) (du : d u ≤ 1) (dv : d v ≤ 1) :
    (W.filter (G.Adj u)).card + (W.filter (G.Adj v)).card + 𝒬.card ≤ W.card := by
  have hc : ∀ A : Finset V, ∀ x, (A.filter (G.Adj x)).card = ∑ y ∈ A, if G.Adj x y then 1 else 0 :=
    fun A x => card_filter _ _
  rw [hc, hc, h.1.sum, h.1.sum, card_eq_sum_ones 𝒬, card_eq_sum_ones W, h.1.sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  rw [← hc, ← hc, ← card_eq_sum_ones]
  by_cases e1 : Q = Q₁
  · subst e1; exact h.own hmin h1 h2 hne hu hv du dv
  by_cases e2 : Q = Q₂
  · subst e2; have := h.own hmin h2 h1 hne.symm hv hu dv du; omega
  · exact h.third hmin h1 h2 hQ hne (Ne.symm e1) (Ne.symm e2) hu hv du dv

/-- The cover used in the construction, with the consequence of the Ore-type condition. -/
lemma good_cover (hO : Ore G) (S : Finset V) : ∃ 𝒬 d, Fam G Sᶜ 𝒬 d ∧ (∀ x, x ∉ S → d x ≤ 2) ∧
    ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, Q₁ ≠ Q₂ → ∀ u ∈ Q₁, ∀ v ∈ Q₂, d u ≤ 1 → d v ≤ 1 →
      S.card + 𝒬.card + 1 ≤ (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card := by
  obtain ⟨𝒬, d, h, hmin⟩ := cover_min (G := G) Sᶜ
  refine ⟨𝒬, d, h.1, fun x hx => h.2 x (mem_compl.2 hx), ?_⟩
  intro Q₁ h1 Q₂ h2 hne u hu v hv du dv
  have i1 := h.ineq hmin h1 h2 hne hu hv du dv
  have huv : u ≠ v := by rintro rfl; exact hne (h.1.uniq _ h1 _ h2 u hu hv)
  have i2 := hO u v huv (h.ends_not_adj hmin h1 h2 hne hu hv du dv)
  rw [degree_split Sᶜ u, degree_split Sᶜ v] at i2
  have i3 := card_add_card_compl S
  have i4 : ∀ x, dR G Sᶜ x = (S.filter (G.Adj x)).card := fun x => by unfold dR; rw [compl_compl]
  rw [i4, i4] at i2
  omega

end PartC

end OddTree

namespace OddTree
section PartD
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma sum_bump {A : Finset V} {d d' : V → ℕ} {u : V} (hu : u ∈ A) (h1 : d' u = d u + 1)
    (h2 : d u ≤ 1) (h3 : ∀ x ∈ A, x ≠ u → d' x = d x) :
    ∑ x ∈ A, (2 - d' x) + 1 = ∑ x ∈ A, (2 - d x) := by
  rw [← add_sum_erase A _ hu, ← add_sum_erase A (fun x => 2 - d x) hu]
  have : ∑ x ∈ A.erase u, (2 - d' x) = ∑ x ∈ A.erase u, (2 - d x) :=
    sum_congr rfl fun x hx => by rw [h3 x (mem_erase.1 hx).2 (mem_erase.1 hx).1]
  rw [this]; omega

/-- Partial construction: the paths `𝒬` joined by vertices of `S`; `J` cubic, `X` leaves,
`K` of degree two. -/
structure St (G : SimpleGraph V) (S : Finset V) (𝒬 : Finset (Finset V)) (d₀ : V → ℕ)
    (J X K : Finset V) (ℱ : Finset (Finset V)) (d : V → ℕ) : Prop where
  fam : Fam G (Sᶜ ∪ (J ∪ (X ∪ K))) ℱ d
  hJ : J ⊆ S
  hX : X ⊆ S
  hK : K ⊆ S
  JX : ∀ x ∈ J, x ∉ X
  JK : ∀ x ∈ J, x ∉ K
  XK : ∀ x ∈ X, x ∉ K
  dJ : ∀ x ∈ J, d x = 3
  dX : ∀ x ∈ X, d x = 1
  dK : ∀ x ∈ K, d x = 2
  dW : ∀ x, x ∉ S → d x ≤ 2
  mono : ∀ x, x ∉ S → d₀ x ≤ d x
  card : ℱ.card + 2 * J.card + K.card = 𝒬.card + X.card
  sub : ∀ Q ∈ 𝒬, ∃ P ∈ ℱ, Q ⊆ P
  one : ∀ Q ∈ 𝒬, Q ∈ ℱ ∨ ∑ x ∈ Q, (2 - d x) ≤ 1
  mrk : ∀ P ∈ ℱ, 2 ≤ ∑ x ∈ P \ S, (2 - d x)

/-- For a tree with all degrees at most two the deficits sum to two. -/
lemma TreeDeg.deficit {P : Finset V} {d : V → ℕ} (h : TreeDeg G P d) (h2 : ∀ x ∈ P, d x ≤ 2) :
    ∑ x ∈ P, (2 - d x) = 2 := by
  have h1 := h.sum
  have h3 : ∑ x ∈ P, (2 - d x) + ∑ x ∈ P, d x = 2 * P.card := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by have := h2 x hx; omega
  omega

variable {S : Finset V} {𝒬 : Finset (Finset V)} {d₀ : V → ℕ}

lemma St.init (hF : Fam G Sᶜ 𝒬 d₀) (h2 : ∀ x, x ∉ S → d₀ x ≤ 2) : St G S 𝒬 d₀ ∅ ∅ ∅ 𝒬 d₀ := by
  refine ⟨by simpa using hF, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, h2, fun _ _ => le_rfl, by simp, fun Q hQ => ⟨Q, hQ, Subset.refl _⟩,
    fun Q hQ => Or.inl hQ, fun Q hQ => ?_⟩
  have h3 : ∀ x ∈ Q, x ∉ S := fun x hx => mem_compl.1 ((hF.mem x).2 ⟨Q, hQ, hx⟩)
  have : Q \ S = Q := by ext x; simp only [mem_sdiff]; have := h3 x; tauto
  rw [this, (hF.tree Q hQ).deficit fun x hx => h2 x (h3 x hx)]

section
variable {J X K : Finset V} {ℱ : Finset (Finset V)} {d : V → ℕ}

lemma St.mark (h : St G S 𝒬 d₀ J X K ℱ d) {P : Finset V} (hP : P ∈ ℱ) :
    ∃ u ∈ P, u ∉ S ∧ d u ≤ 1 := by
  by_contra hc
  push Not at hc
  have h1 := h.mrk P hP
  have : ∑ x ∈ P \ S, (2 - d x) = 0 := sum_eq_zero fun x hx => by
    have := hc x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2; omega
  omega

/-- The parts of the invariant that concern the family, after merging the members `𝒜`. -/
lemma St.merge (hF : Fam G Sᶜ 𝒬 d₀) (h : St G S 𝒬 d₀ J X K ℱ d) {𝒜 : Finset (Finset V)}
    {P' E : Finset V} {d' : V → ℕ} (hA : 𝒜 ⊆ ℱ) (hAne : 𝒜.Nonempty)
    (hE : ∀ x ∈ E, x ∉ Sᶜ ∪ (J ∪ (X ∪ K)))
    (hT : TreeDeg G P' d') (hm : ∀ x, x ∈ P' ↔ (∃ A ∈ 𝒜, x ∈ A) ∨ x ∈ E)
    (hd : ∀ Q ∈ ℱ, Q ∉ 𝒜 → ∀ x ∈ Q, d' x = d x) (hmono : ∀ x, x ∉ S → d x ≤ d' x)
    (hd2 : ∀ x, x ∉ S → d' x ≤ 2)
    (hu : ∀ A ∈ 𝒜, ∃ u ∈ A, u ∈ S ∨ d u < d' u)
    (hmk : 2 ≤ ∑ x ∈ P' \ S, (2 - d' x)) :
    Fam G ((Sᶜ ∪ (J ∪ (X ∪ K))) ∪ E) (ℱ \ 𝒜 ∪ {P'}) d' ∧
    (∀ Q ∈ 𝒬, ∃ P ∈ ℱ \ 𝒜 ∪ {P'}, Q ⊆ P) ∧
    (∀ Q ∈ 𝒬, Q ∈ ℱ \ 𝒜 ∪ {P'} ∨ ∑ x ∈ Q, (2 - d' x) ≤ 1) ∧
    (∀ P ∈ ℱ \ 𝒜 ∪ {P'}, 2 ≤ ∑ x ∈ P \ S, (2 - d' x)) ∧
    (ℱ \ 𝒜 ∪ {P'}).card + 𝒜.card = ℱ.card + 1 := by
  have hQS : ∀ Q ∈ 𝒬, ∀ x ∈ Q, x ∉ S := fun Q hQ x hx => mem_compl.1 ((hF.mem x).2 ⟨Q, hQ, hx⟩)
  refine ⟨h.fam.replace hA hE (by simpa using hT) (by simp) (by simpa using hm) hd, ?_, ?_, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨P, hP, hQP⟩ := h.sub Q hQ
    by_cases hPA : P ∈ 𝒜
    · exact ⟨P', by simp, fun x hx => (hm x).2 (Or.inl ⟨P, hPA, hQP hx⟩)⟩
    · exact ⟨P, mem_union_left _ (mem_sdiff.2 ⟨hP, hPA⟩), hQP⟩
  · intro Q hQ
    rcases h.one Q hQ with h1 | h1
    · by_cases hQA : Q ∈ 𝒜
      · right
        obtain ⟨u, hu1, hu2⟩ := hu Q hQA
        have hu3 := hu2.resolve_left (hQS Q hQ u hu1)
        have h4 := (h.fam.tree Q h1).deficit fun x hx => h.dW x (hQS Q hQ x hx)
        have h5 : ∑ x ∈ Q, (2 - d' x) < ∑ x ∈ Q, (2 - d x) := by
          apply sum_lt_sum
          · intro x hx; have := hmono x (hQS Q hQ x hx); omega
          · refine ⟨u, hu1, ?_⟩
            have := hd2 u (hQS Q hQ u hu1); omega
        omega
      · exact Or.inl (mem_union_left _ (mem_sdiff.2 ⟨h1, hQA⟩))
    · right
      refine le_trans (sum_le_sum fun x hx => ?_) h1
      have := hmono x (hQS Q hQ x hx); omega
  · intro P hP
    rcases mem_union.1 hP with hP | hP
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hP
      have : ∑ x ∈ P \ S, (2 - d' x) = ∑ x ∈ P \ S, (2 - d x) :=
        sum_congr rfl fun x hx => by rw [hd P h1 h2 x (mem_sdiff.1 hx).1]
      rw [this]; exact h.mrk P h1
    · rw [mem_singleton.1 hP]; exact hmk
  · have hn : P' ∉ ℱ \ 𝒜 := by
      intro hP
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hP
      obtain ⟨A, hA'⟩ := hAne
      obtain ⟨u, hu1, -⟩ := hu A hA'
      have := (hm u).2 (Or.inl ⟨A, hA', hu1⟩)
      exact h2 (h.fam.uniq _ h1 _ (hA hA') u this hu1 ▸ hA')
    rw [card_union_of_disjoint (by simpa using hn), card_singleton]
    have := card_sdiff_add_card_eq_card hA
    omega

variable (hF : Fam G Sᶜ 𝒬 d₀)
include hF

/-- Join two components through a new vertex `e` of `S`. -/
lemma St.pair (h : St G S 𝒬 d₀ J X K ℱ d) {P₁ P₂ : Finset V} (h1 : P₁ ∈ ℱ) (h2 : P₂ ∈ ℱ)
    (hne : P₁ ≠ P₂) {u₁ u₂ e : V} (hu1 : u₁ ∈ P₁) (hu2 : u₂ ∈ P₂) (s1 : u₁ ∉ S) (s2 : u₂ ∉ S)
    (d1' : d u₁ ≤ 1) (d2' : d u₂ ≤ 1) (he : e ∈ S) (heJ : e ∉ J) (heX : e ∉ X) (heK : e ∉ K)
    (a1 : G.Adj u₁ e) (a2 : G.Adj u₂ e) :
    ∃ d', St G S 𝒬 d₀ J X (insert e K) (ℱ \ {P₁, P₂} ∪ {insert e P₁ ∪ P₂}) d' ∧
      (∀ x, x ∉ S → d x ≤ d' x) ∧ ∀ x, x ≠ e → x ≠ u₁ → x ≠ u₂ → d' x = d x := by
  have hdis := h.fam.disj h1 h2 hne
  have heU : e ∉ Sᶜ ∪ (J ∪ (X ∪ K)) := by simp [he, heJ, heX, heK]
  have heP : ∀ P ∈ ℱ, e ∉ P := fun P hP hx => heU ((h.fam.mem e).2 ⟨P, hP, hx⟩)
  have n1 : e ≠ u₁ := fun e' => s1 (e' ▸ he)
  have n2 : e ≠ u₂ := fun e' => s2 (e' ▸ he)
  have n12 : u₁ ≠ u₂ := by rintro rfl; exact disjoint_left.1 hdis hu1 hu2
  let d₁ : V → ℕ := fun x => if x = e then 1 else if x = u₁ then d u₁ + 1 else d x
  let d' : V → ℕ := fun x => if x = e then 2 else if x = u₁ then d u₁ + 1 else
    if x = u₂ then d u₂ + 1 else d x
  have t1 : TreeDeg G (insert e P₁) d₁ := (h.fam.tree _ h1).addLeaf hu1 (heP _ h1) a1
    (by simp [d₁, n1.symm]) (by simp [d₁]) (fun x hx hxu => by
      have : x ≠ e := by rintro rfl; exact heP _ h1 hx
      simp [d₁, this, hxu])
  have t2 : TreeDeg G P₂ d₁ := (h.fam.tree _ h2).congr fun x hx => by
    have : x ≠ e := by rintro rfl; exact heP _ h2 hx
    have h3 : x ≠ u₁ := by rintro rfl; exact disjoint_left.1 hdis hu1 hx
    simp [d₁, this, h3]
  have D : Disjoint (insert e P₁) P₂ := by
    rw [disjoint_insert_left]; exact ⟨heP _ h2, hdis⟩
  have t : TreeDeg G (insert e P₁ ∪ P₂) d' := t1.join t2 D (mem_insert_self _ _) hu2 a2.symm
    (by simp [d', d₁]) (by simp [d', d₁, n2.symm, n12.symm])
    (fun x _ hx hx' => by simp [d', d₁, hx, hx'])
  have hmono : ∀ x, x ∉ S → d x ≤ d' x := by
    intro x hx
    have : x ≠ e := by rintro rfl; exact hx he
    simp only [d', this, ite_false]; split_ifs with h3 h4
    · subst h3; omega
    · subst h4; omega
    · exact le_rfl
  have hd2 : ∀ x, x ∉ S → d' x ≤ 2 := by
    intro x hx
    have : x ≠ e := by rintro rfl; exact hx he
    have := h.dW x hx
    simp only [d', ‹x ≠ e›, ite_false]; split_ifs <;> omega
  have hoff : ∀ x, x ≠ e → x ≠ u₁ → x ≠ u₂ → d' x = d x := fun x h3 h4 h5 => by
    simp [d', h3, h4, h5]
  have hmk : 2 ≤ ∑ x ∈ (insert e P₁ ∪ P₂) \ S, (2 - d' x) := by
    have e1 : (insert e P₁ ∪ P₂) \ S = (P₁ \ S) ∪ (P₂ \ S) := by
      ext x; simp only [mem_sdiff, mem_union, mem_insert]
      constructor
      · rintro ⟨(rfl | h3) | h3, h4⟩
        · exact absurd he h4
        · exact Or.inl ⟨h3, h4⟩
        · exact Or.inr ⟨h3, h4⟩
      · tauto
    rw [e1, sum_union (disjoint_left.2 fun x hx hx' => disjoint_left.1 hdis (mem_sdiff.1 hx).1
      (mem_sdiff.1 hx').1)]
    have b1 := sum_bump (A := P₁ \ S) (d := d) (d' := d') (mem_sdiff.2 ⟨hu1, s1⟩)
      (by simp [d', n1.symm]) d1' (fun x hx hxu => by
        have h3 := mem_sdiff.1 hx
        exact hoff x (fun e' => h3.2 (e' ▸ he)) hxu
          (fun e' => disjoint_left.1 hdis h3.1 (e' ▸ hu2)))
    have b2 := sum_bump (A := P₂ \ S) (d := d) (d' := d') (mem_sdiff.2 ⟨hu2, s2⟩)
      (by simp [d', n2.symm, n12.symm]) d2' (fun x hx hxu => by
        have h3 := mem_sdiff.1 hx
        exact hoff x (fun e' => h3.2 (e' ▸ he))
          (fun e' => disjoint_left.1 hdis (e' ▸ hu1) h3.1) hxu)
    have := h.mrk _ h1
    have := h.mrk _ h2
    omega
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.merge hF (𝒜 := {P₁, P₂}) (P' := insert e P₁ ∪ P₂) (E := {e})
    (d' := d') (by intro Q hQ; simp at hQ; rcases hQ with rfl | rfl <;> assumption) (by simp)
    (by simpa using heU) t (by intro x; simp; tauto) (by
      intro Q hQ hQA x hx
      simp only [mem_insert, mem_singleton, not_or] at hQA
      exact hoff x (fun e' => heP Q hQ (e' ▸ hx))
        (fun e' => hQA.1 (h.fam.uniq _ hQ _ h1 x hx (e' ▸ hu1)))
        (fun e' => hQA.2 (h.fam.uniq _ hQ _ h2 x hx (e' ▸ hu2)))) hmono hd2 (by
      intro A hA
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact ⟨u₁, hu1, Or.inr (by simp [d', n1.symm])⟩
      · exact ⟨u₂, hu2, Or.inr (by simp [d', n2.symm, n12.symm])⟩) hmk
  have hS : ∀ x ∈ S, x ≠ e → d' x = d x := fun x hx hxe =>
    hoff x hxe (fun e' => s1 (e' ▸ hx)) (fun e' => s2 (e' ▸ hx))
  refine ⟨d', ⟨?_, h.hJ, h.hX, insert_subset he h.hK, h.JX, ?_, ?_, ?_, ?_, ?_, hd2,
    fun x hx => (h.mono x hx).trans (hmono x hx), ?_, r2, r3, r4⟩, hmono, hoff⟩
  · convert r1 using 1
    ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
  · intro x hx; rw [mem_insert, not_or]
    exact ⟨fun e' => heJ (e' ▸ hx), h.JK x hx⟩
  · intro x hx; rw [mem_insert, not_or]
    exact ⟨fun e' => heX (e' ▸ hx), h.XK x hx⟩
  · intro x hx; rw [hS x (h.hJ hx) (fun e' => heJ (e' ▸ hx))]; exact h.dJ x hx
  · intro x hx; rw [hS x (h.hX hx) (fun e' => heX (e' ▸ hx))]; exact h.dX x hx
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp [d']
    · rw [hS x (h.hK hx) (fun e' => heK (e' ▸ hx))]; exact h.dK x hx
  · rw [card_insert_of_notMem heK]
    rw [card_pair hne] at r5
    have := h.card
    omega

/-- Give a third branch to a vertex `e` of `K`, joining a further component. -/
lemma St.third (h : St G S 𝒬 d₀ J X K ℱ d) {P P₃ : Finset V} (h1 : P ∈ ℱ) (h3 : P₃ ∈ ℱ)
    (hne : P ≠ P₃) {u e : V} (heP : e ∈ P) (hu : u ∈ P₃) (su : u ∉ S)
    (du : d u ≤ 1) (heK : e ∈ K) (a : G.Adj u e) :
    ∃ ℱ' d', St G S 𝒬 d₀ (insert e J) X (K.erase e) ℱ' d' := by
  have hdis := h.fam.disj h1 h3 hne
  have he := h.hK heK
  have n1 : e ≠ u := fun e' => su (e' ▸ he)
  let d' : V → ℕ := fun x => if x = e then 3 else if x = u then d u + 1 else d x
  have t : TreeDeg G (P ∪ P₃) d' := (h.fam.tree _ h1).join (h.fam.tree _ h3) hdis heP hu a.symm
    (by simp [d', h.dK e heK]) (by simp [d', n1.symm]) (fun x _ hx hx' => by simp [d', hx, hx'])
  have hmono : ∀ x, x ∉ S → d x ≤ d' x := by
    intro x hx
    have : x ≠ e := by rintro rfl; exact hx he
    simp only [d', this, ite_false]; split_ifs with h3
    · subst h3; omega
    · exact le_rfl
  have hd2 : ∀ x, x ∉ S → d' x ≤ 2 := by
    intro x hx
    have : x ≠ e := by rintro rfl; exact hx he
    have := h.dW x hx
    simp only [d', ‹x ≠ e›, ite_false]; split_ifs <;> omega
  have hoff : ∀ x, x ≠ e → x ≠ u → d' x = d x := fun x h3 h4 => by simp [d', h3, h4]
  have hmk : 2 ≤ ∑ x ∈ (P ∪ P₃) \ S, (2 - d' x) := by
    refine (h.mrk _ h1).trans ?_
    have : ∑ x ∈ P \ S, (2 - d x) = ∑ x ∈ P \ S, (2 - d' x) := sum_congr rfl fun x hx => by
      have h4 := mem_sdiff.1 hx
      rw [hoff x (fun e' => h4.2 (e' ▸ he)) (fun e' => disjoint_left.1 hdis h4.1 (e' ▸ hu))]
    rw [this]
    exact sum_le_sum_of_subset (sdiff_subset_sdiff subset_union_left (Subset.refl _))
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.merge hF (𝒜 := {P, P₃}) (P' := P ∪ P₃) (E := ∅)
    (d' := d') (by intro Q hQ; simp at hQ; rcases hQ with rfl | rfl <;> assumption) (by simp)
    (by simp) t (by intro x; simp) (by
      intro Q hQ hQA x hx
      simp only [mem_insert, mem_singleton, not_or] at hQA
      exact hoff x (fun e' => hQA.1 (h.fam.uniq _ hQ _ h1 x hx (e' ▸ heP)))
        (fun e' => hQA.2 (h.fam.uniq _ hQ _ h3 x hx (e' ▸ hu)))) hmono hd2 (by
      intro A hA
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact ⟨e, heP, Or.inl he⟩
      · exact ⟨u, hu, Or.inr (by simp [d', n1.symm])⟩) hmk
  have hS : ∀ x ∈ S, x ≠ e → d' x = d x := fun x hx hxe =>
    hoff x hxe (fun e' => su (e' ▸ hx))
  have heJ : e ∉ J := fun hx => h.JK e hx heK
  have heX : e ∉ X := fun hx => h.XK e hx heK
  refine ⟨_, d', ⟨?_, insert_subset he h.hJ, h.hX, (erase_subset _ _).trans h.hK, ?_, ?_, ?_,
    ?_, ?_, ?_, hd2, fun x hx => (h.mono x hx).trans (hmono x hx), ?_, r2, r3, r4⟩⟩
  · convert r1 using 1
    ext x; simp only [mem_union, mem_insert, mem_erase, notMem_empty, or_false]
    by_cases hxe : x = e
    · subst hxe; simp [heK]
    · simp [hxe]
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact heX
    · exact h.JX x hx
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · exact fun hx' => h.JK x hx (mem_erase.1 hx').2
  · exact fun x hx hx' => h.XK x hx (mem_erase.1 hx').2
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp [d']
    · rw [hS x (h.hJ hx) (fun e' => heJ (e' ▸ hx))]; exact h.dJ x hx
  · intro x hx; rw [hS x (h.hX hx) (fun e' => heX (e' ▸ hx))]; exact h.dX x hx
  · intro x hx
    obtain ⟨h4, h5⟩ := mem_erase.1 hx
    rw [hS x (h.hK h5) h4]; exact h.dK x h5
  · rw [card_insert_of_notMem heJ]
    rw [card_pair hne] at r5
    have := h.card
    have := card_erase_add_one heK
    omega

/-- Hang a new leaf on a vertex `e` of `K`. -/
lemma St.pendant (h : St G S 𝒬 d₀ J X K ℱ d) {e y : V} (heK : e ∈ K) (hy : y ∈ S)
    (hyJ : y ∉ J) (hyX : y ∉ X) (hyK : y ∉ K) (a : G.Adj e y) :
    ∃ ℱ' d', St G S 𝒬 d₀ (insert e J) (insert y X) (K.erase e) ℱ' d' ∧ ℱ'.card = ℱ.card ∧
      ∀ x, x ∉ S → d' x = d x := by
  have he := h.hK heK
  obtain ⟨P, h1, heP⟩ := (h.fam.mem e).1 (by simp [heK])
  have hyU : y ∉ Sᶜ ∪ (J ∪ (X ∪ K)) := by simp [hy, hyJ, hyX, hyK]
  have hyP : ∀ P ∈ ℱ, y ∉ P := fun P hP hx => hyU ((h.fam.mem y).2 ⟨P, hP, hx⟩)
  have n1 : e ≠ y := a.ne
  let d' : V → ℕ := fun x => if x = e then 3 else if x = y then 1 else d x
  have t : TreeDeg G (insert y P) d' := (h.fam.tree _ h1).addLeaf heP (hyP _ h1) a
    (by simp [d', h.dK e heK]) (by simp [d', n1.symm]) (fun x hx hxe => by
      have : x ≠ y := by rintro rfl; exact hyP _ h1 hx
      simp [d', hxe, this])
  have hoff : ∀ x, x ≠ e → x ≠ y → d' x = d x := fun x h3 h4 => by simp [d', h3, h4]
  have hW : ∀ x, x ∉ S → d' x = d x := fun x hx =>
    hoff x (fun e' => hx (e' ▸ he)) (fun e' => hx (e' ▸ hy))
  have hmk : 2 ≤ ∑ x ∈ (insert y P) \ S, (2 - d' x) := by
    have e1 : (insert y P) \ S = P \ S := by
      ext x; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨rfl | h3, h4⟩
        · exact absurd hy h4
        · exact ⟨h3, h4⟩
      · tauto
    rw [e1, sum_congr rfl fun x hx => by rw [hW x (mem_sdiff.1 hx).2]]
    exact h.mrk _ h1
  obtain ⟨r1, r2, r3, r4, r5⟩ := h.merge hF (𝒜 := {P}) (P' := insert y P) (E := {y})
    (d' := d') (by simpa using h1) (by simp)
    (by simpa using hyU) t (by intro x; simp; tauto) (by
      intro Q hQ hQA x hx
      simp only [mem_singleton] at hQA
      exact hoff x (fun e' => hQA (h.fam.uniq _ hQ _ h1 x hx (e' ▸ heP)))
        (fun e' => hyP Q hQ (e' ▸ hx))) (fun x hx => (hW x hx).ge)
        (fun x hx => (hW x hx).trans_le (h.dW x hx)) (by
      intro A hA
      rw [mem_singleton.1 hA]
      exact ⟨e, heP, Or.inl he⟩) hmk
  have heJ : e ∉ J := fun hx => h.JK e hx heK
  have heX : e ∉ X := fun hx => h.XK e hx heK
  rw [card_singleton] at r5
  refine ⟨_, d', ⟨?_, insert_subset he h.hJ, insert_subset hy h.hX,
    (erase_subset _ _).trans h.hK, ?_, ?_, ?_,
    ?_, ?_, ?_, fun x hx => (hW x hx).trans_le (h.dW x hx),
    fun x hx => (h.mono x hx).trans (hW x hx).ge, ?_, r2, r3, r4⟩, by omega, hW⟩
  · convert r1 using 1
    ext x; simp only [mem_union, mem_insert, mem_erase, mem_singleton]
    by_cases hxe : x = e
    · subst hxe; simp [heK]
    · simp [hxe]; tauto
  · intro x hx
    rw [mem_insert, not_or]
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨n1, heX⟩
    · exact ⟨fun e' => hyJ (e' ▸ hx), h.JX x hx⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp
    · exact fun hx' => h.JK x hx (mem_erase.1 hx').2
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact fun hx' => hyK (mem_erase.1 hx').2
    · exact fun hx' => h.XK x hx (mem_erase.1 hx').2
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp [d']
    · rw [hoff x (fun e' => heJ (e' ▸ hx)) (fun e' => hyJ (e' ▸ hx))]; exact h.dJ x hx
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · simp [d', n1.symm]
    · rw [hoff x (fun e' => heX (e' ▸ hx)) (fun e' => hyX (e' ▸ hx))]; exact h.dX x hx
  · intro x hx
    obtain ⟨h4, h5⟩ := mem_erase.1 hx
    rw [hoff x h4 (fun e' => hyK (e' ▸ h5))]; exact h.dK x h5
  · rw [card_insert_of_notMem heJ, card_insert_of_notMem hyX]
    have := h.card
    have := card_erase_add_one heK
    omega

variable [DecidableRel G.Adj]

lemma St.ineq (hc : ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, Q₁ ≠ Q₂ → ∀ u ∈ Q₁, ∀ v ∈ Q₂, d₀ u ≤ 1 → d₀ v ≤ 1 →
      S.card + 𝒬.card + 1 ≤ (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card)
    (h : St G S 𝒬 d₀ J X K ℱ d) {P₁ P₂ : Finset V} (h1 : P₁ ∈ ℱ) (h2 : P₂ ∈ ℱ)
    (hne : P₁ ≠ P₂) {u v : V} (hu : u ∈ P₁) (hv : v ∈ P₂) (su : u ∉ S) (sv : v ∉ S)
    (du : d u ≤ 1) (dv : d v ≤ 1) :
    S.card + 𝒬.card + 1 ≤ (S.filter (G.Adj u)).card + (S.filter (G.Adj v)).card := by
  obtain ⟨Q₁, q1, m1⟩ := (hF.mem u).1 (mem_compl.2 su)
  obtain ⟨Q₂, q2, m2⟩ := (hF.mem v).1 (mem_compl.2 sv)
  refine hc Q₁ q1 Q₂ q2 ?_ u m1 v m2 ((h.mono u su).trans du) ((h.mono v sv).trans dv)
  rintro rfl
  obtain ⟨P, hP, hQP⟩ := h.sub Q₁ q1
  exact hne ((h.fam.uniq _ h1 _ hP u hu (hQP m1)).trans (h.fam.uniq _ h2 _ hP v hv (hQP m2)).symm)

end
end PartD

end OddTree

namespace OddTree
section PartE
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V} {𝒬 : Finset (Finset V)} {d₀ : V → ℕ}

lemma three_aux {a b c : Prop} [Decidable a] [Decidable b] [Decidable c]
    (k : a → b → c → False) :
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) ≤ 2 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]
  exact k ha hb hc

lemma four_aux {a b c e : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable e]
    (k1 : a → b → c → False) (k2 : a → b → e → False) (k3 : a → c → e → False)
    (k4 : b → c → e → False) :
    (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
      (if e then 1 else 0) ≤ 2 := by
  by_cases he : e
  · by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc, he] <;>
      first | exact k1 ha hb hc | exact k2 ha hb he | exact k3 ha hc he | exact k4 hb hc he
  · simp only [he, ite_false, add_zero]; exact three_aux k1

/-- neighbours of `u` in `S` -/
def nS (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) : ℕ :=
  (S.filter (G.Adj u)).card

/-- The inequality for ends of distinct paths. -/
def Big (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (𝒬 : Finset (Finset V))
    (d₀ : V → ℕ) : Prop :=
  ∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, Q₁ ≠ Q₂ → ∀ u ∈ Q₁, ∀ v ∈ Q₂, d₀ u ≤ 1 → d₀ v ≤ 1 →
      S.card + 𝒬.card + 1 ≤ nS G S u + nS G S v

lemma nS_le (u : V) : nS G S u ≤ S.card := card_le_card (filter_subset _ _)

lemma nS_ge (hF : Fam G Sᶜ 𝒬 d₀) (hc : Big G S 𝒬 d₀) (ht : 2 ≤ 𝒬.card) {u : V} (hu : u ∉ S)
    (du : d₀ u ≤ 1) : 𝒬.card + 1 ≤ nS G S u := by
  obtain ⟨Q₁, q1, m1⟩ := (hF.mem u).1 (mem_compl.2 hu)
  obtain ⟨Q₂, q2, hne⟩ := exists_mem_ne ht Q₁
  obtain ⟨v, hv, dv⟩ := (hF.tree _ q2).end'
  have := hc Q₁ q1 Q₂ q2 hne.symm u m1 v hv du dv
  have := nS_le (G := G) (S := S) v
  omega

lemma stage1 (hF : Fam G Sᶜ 𝒬 d₀) (h2 : ∀ x, x ∉ S → d₀ x ≤ 2) (hc : Big G S 𝒬 d₀)
    (ht : 2 ≤ 𝒬.card) : ∃ J ℱ d, St G S 𝒬 d₀ J ∅ ∅ ℱ d ∧ 1 ≤ ℱ.card ∧ ℱ.card ≤ 3 ∧
      (ℱ.card = 3 → 2 * 𝒬.card + 6 ≤ S.card ∧ ∀ u, u ∉ S → d u ≤ 1 → 𝒬.card + 2 ≤ nS G S u) := by
  classical
  obtain ⟨J, hJ, hmax⟩ := exists_max_image
    (univ.filter fun J : Finset V => ∃ ℱ d, St G S 𝒬 d₀ J ∅ ∅ ℱ d) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, 𝒬, d₀, St.init hF h2⟩⟩
  obtain ⟨-, ℱ, d, h⟩ := mem_filter.1 hJ
  have hno : ∀ P₁ ∈ ℱ, ∀ P₂ ∈ ℱ, ∀ P₃ ∈ ℱ, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → ∀ u₁ ∈ P₁, ∀ u₂ ∈ P₂,
      ∀ u₃ ∈ P₃, u₁ ∉ S → u₂ ∉ S → u₃ ∉ S → d u₁ ≤ 1 → d u₂ ≤ 1 → d u₃ ≤ 1 → ∀ e ∈ S, e ∉ J →
      G.Adj u₁ e → G.Adj u₂ e → G.Adj u₃ e → False := by
    intro P₁ h1 P₂ h2 P₃ h3 n12 n13 n23 u₁ m1 u₂ m2 u₃ m3 s1 s2 s3 d1 d2 d3 e he heJ a1 a2 a3
    obtain ⟨d', h', -, hoff⟩ := h.pair hF h1 h2 n12 m1 m2 s1 s2 d1 d2 he heJ (by simp) (by simp)
      a1 a2
    have heP : e ∉ P₃ := fun hx => by
      have := (h.fam.mem e).2 ⟨P₃, h3, hx⟩
      simp [he, heJ] at this
    have hne : insert e P₁ ∪ P₂ ≠ P₃ := by
      rintro rfl; exact heP (by simp)
    obtain ⟨ℱ', d'', h''⟩ := h'.third hF (P := insert e P₁ ∪ P₂) (P₃ := P₃) (by simp)
      (by simp [h3, n13.symm, n23.symm]) hne (u := u₃) (e := e) (by simp) m3 s3
      (by rw [hoff u₃ (fun e' => s3 (e' ▸ he))
            (fun e' => n13 (h.fam.uniq _ h1 _ h3 u₃ (e' ▸ m1) m3))
            (fun e' => n23 (h.fam.uniq _ h2 _ h3 u₃ (e' ▸ m2) m3))]; exact d3) (by simp) a3
    have := hmax (insert e J) (mem_filter.2 ⟨mem_univ _, ℱ', d'', by simpa using h''⟩)
    rw [card_insert_of_notMem heJ] at this
    omega
  have hcard := h.card
  simp only [card_empty, add_zero] at hcard
  have hnS : ∀ u, nS G S u = ∑ e ∈ S, if G.Adj u e then 1 else 0 := fun u => card_filter _ _
  have hJc : J.card = ∑ e ∈ S, if e ∈ J then 1 else 0 := by
    rw [← card_filter]; congr 1; ext x; simp only [mem_filter]
    exact ⟨fun hx => ⟨h.hJ hx, hx⟩, fun hx => hx.2⟩
  have hSc : S.card * 2 = ∑ e ∈ S, 2 := by simp
  refine ⟨J, ℱ, d, h, ?_, ?_, ?_⟩
  · obtain ⟨Q, hQ⟩ := card_pos.1 (by omega : 0 < 𝒬.card)
    obtain ⟨P, hP, -⟩ := h.sub Q hQ
    exact card_pos.2 ⟨P, hP⟩
  · by_contra hgt
    obtain ⟨ℱ₀, hsub, hc4⟩ := exists_subset_card_eq (by omega : 4 ≤ ℱ.card)
    obtain ⟨P₁, P₂, P₃, P₄, n12, n13, n14, n23, n24, n34, rfl⟩ := card_eq_four.1 hc4
    have h1 : P₁ ∈ ℱ := hsub (by simp)
    have h2 : P₂ ∈ ℱ := hsub (by simp)
    have h3 : P₃ ∈ ℱ := hsub (by simp)
    have h4 : P₄ ∈ ℱ := hsub (by simp)
    obtain ⟨u₁, m1, s1, d1⟩ := h.mark h1
    obtain ⟨u₂, m2, s2, d2⟩ := h.mark h2
    obtain ⟨u₃, m3, s3, d3⟩ := h.mark h3
    obtain ⟨u₄, m4, s4, d4⟩ := h.mark h4
    have i12 : _ ≤ nS G S u₁ + nS G S u₂ := h.ineq hF hc h1 h2 n12 m1 m2 s1 s2 d1 d2
    have i34 : _ ≤ nS G S u₃ + nS G S u₄ := h.ineq hF hc h3 h4 n34 m3 m4 s3 s4 d3 d4
    have key : nS G S u₁ + nS G S u₂ + nS G S u₃ + nS G S u₄ ≤ S.card * 2 + J.card * 2 := by
      rw [hnS, hnS, hnS, hnS, hSc, hJc, sum_mul, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro e he
      by_cases heJ : e ∈ J
      · simp only [heJ, ite_true]; split_ifs <;> omega
      · have k1 := hno P₁ h1 P₂ h2 P₃ h3 n12 n13 n23 u₁ m1 u₂ m2 u₃ m3 s1 s2 s3 d1 d2 d3 e he heJ
        have k2 := hno P₁ h1 P₂ h2 P₄ h4 n12 n14 n24 u₁ m1 u₂ m2 u₄ m4 s1 s2 s4 d1 d2 d4 e he heJ
        have k3 := hno P₁ h1 P₃ h3 P₄ h4 n13 n14 n34 u₁ m1 u₃ m3 u₄ m4 s1 s3 s4 d1 d3 d4 e he heJ
        have k4 := hno P₂ h2 P₃ h3 P₄ h4 n23 n24 n34 u₂ m2 u₃ m3 u₄ m4 s2 s3 s4 d2 d3 d4 e he heJ
        simpa only [heJ, ite_false, zero_mul, add_zero] using four_aux k1 k2 k3 k4
    omega
  · intro h3c
    have key : ∀ P₁ ∈ ℱ, ∀ P₂ ∈ ℱ, ∀ P₃ ∈ ℱ, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → ∀ u₁ ∈ P₁, ∀ u₂ ∈ P₂,
        ∀ u₃ ∈ P₃, u₁ ∉ S → u₂ ∉ S → u₃ ∉ S → d u₁ ≤ 1 → d u₂ ≤ 1 → d u₃ ≤ 1 →
        nS G S u₁ + nS G S u₂ + nS G S u₃ ≤ S.card * 2 + J.card := by
      intro P₁ h1 P₂ h2 P₃ h3 n12 n13 n23 u₁ m1 u₂ m2 u₃ m3 s1 s2 s3 d1 d2 d3
      rw [hnS, hnS, hnS, hSc, hJc, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro e he
      by_cases heJ : e ∈ J
      · simp only [heJ, ite_true]; split_ifs <;> omega
      · have k1 := hno P₁ h1 P₂ h2 P₃ h3 n12 n13 n23 u₁ m1 u₂ m2 u₃ m3 s1 s2 s3 d1 d2 d3 e he heJ
        simpa only [heJ, ite_false, add_zero] using three_aux k1
    constructor
    · obtain ⟨P₁, P₂, P₃, n12, n13, n23, rfl⟩ := card_eq_three.1 h3c
      have h1 : P₁ ∈ ({P₁, P₂, P₃} : Finset (Finset V)) := by simp
      have h2 : P₂ ∈ ({P₁, P₂, P₃} : Finset (Finset V)) := by simp
      have h3 : P₃ ∈ ({P₁, P₂, P₃} : Finset (Finset V)) := by simp
      obtain ⟨u₁, m1, s1, d1⟩ := h.mark h1
      obtain ⟨u₂, m2, s2, d2⟩ := h.mark h2
      obtain ⟨u₃, m3, s3, d3⟩ := h.mark h3
      have i12 : _ ≤ nS G S u₁ + nS G S u₂ := h.ineq hF hc h1 h2 n12 m1 m2 s1 s2 d1 d2
      have i13 : _ ≤ nS G S u₁ + nS G S u₃ := h.ineq hF hc h1 h3 n13 m1 m3 s1 s3 d1 d3
      have i23 : _ ≤ nS G S u₂ + nS G S u₃ := h.ineq hF hc h2 h3 n23 m2 m3 s2 s3 d2 d3
      have := key P₁ h1 P₂ h2 P₃ h3 n12 n13 n23 u₁ m1 u₂ m2 u₃ m3 s1 s2 s3 d1 d2 d3
      omega
    · intro u hu du
      obtain ⟨P₁, h1, m1⟩ := (h.fam.mem u).1 (by simp [hu])
      have hce := card_erase_add_one h1
      obtain ⟨P₂, P₃, n23, he⟩ := card_eq_two.1 (by omega : (ℱ.erase P₁).card = 2)
      have h2' : P₂ ∈ ℱ.erase P₁ := by simp [he]
      have h3' : P₃ ∈ ℱ.erase P₁ := by simp [he]
      obtain ⟨n12, h2⟩ := mem_erase.1 h2'
      obtain ⟨n13, h3⟩ := mem_erase.1 h3'
      obtain ⟨u₂, m2, s2, d2⟩ := h.mark h2
      obtain ⟨u₃, m3, s3, d3⟩ := h.mark h3
      have i12 : _ ≤ nS G S u + nS G S u₂ := h.ineq hF hc h1 h2 n12.symm m1 m2 hu s2 du d2
      have i13 : _ ≤ nS G S u + nS G S u₃ := h.ineq hF hc h1 h3 n13.symm m1 m3 hu s3 du d3
      have := key P₁ h1 P₂ h2 P₃ h3 n12.symm n13.symm n23 u m1 u₂ m2 u₃ m3 hu s2 s3 du d2 d3
      have := nS_ge hF hc ht hu ((h.mono u hu).trans du)
      omega

/-- `B` is isolated from the vertices of `S` outside `J ∪ X`. -/
def Iso (G : SimpleGraph V) (S J X B : Finset V) : Prop :=
  ∀ p ∈ B, p ∉ J → p ∉ X → ∀ x ∈ S, x ∉ J → x ∉ X → ¬ G.Adj p x

/-- common neighbours in `S` -/
def cn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) : Finset V :=
  S.filter fun e => G.Adj u e ∧ G.Adj v e

lemma cn_card (u v : V) : nS G S u + nS G S v ≤ S.card + (cn G S u v).card := by
  have h : cn G S u v = S.filter (G.Adj u) ∩ S.filter (G.Adj v) := by
    ext x; simp only [cn, mem_filter, mem_inter]; tauto
  rw [h, nS, nS, ← card_union_add_card_inter]
  have := card_le_card (union_subset (filter_subset (G.Adj u) S) (filter_subset (G.Adj v) S))
  omega

/-- Marks of distinct components have isolated common neighbourhoods. -/
def AllIso (G : SimpleGraph V) [DecidableRel G.Adj] (S J X : Finset V) (ℱ : Finset (Finset V))
    (d : V → ℕ) : Prop :=
  ∀ P₁ ∈ ℱ, ∀ P₂ ∈ ℱ, P₁ ≠ P₂ → ∀ u ∈ P₁, ∀ v ∈ P₂, u ∉ S → v ∉ S → d u ≤ 1 → d v ≤ 1 →
    Iso G S J X (cn G S u v)

lemma stage2 (hF : Fam G Sᶜ 𝒬 d₀) {J₁ : Finset V} {ℱ₁ : Finset (Finset V)} {d₁ : V → ℕ}
    (h₁ : St G S 𝒬 d₀ J₁ ∅ ∅ ℱ₁ d₁) : ∃ J X ℱ d, St G S 𝒬 d₀ J X ∅ ℱ d ∧
      ℱ.card + X.card = ℱ₁.card ∧ (∀ x, x ∉ S → d₁ x ≤ d x) ∧ AllIso G S J X ℱ d := by
  classical
  obtain ⟨X, hX, hmax⟩ := exists_max_image
    (univ.filter fun X : Finset V => ∃ J ℱ d, St G S 𝒬 d₀ J X ∅ ℱ d ∧
      ℱ.card + X.card = ℱ₁.card ∧ (∀ x, x ∉ S → d₁ x ≤ d x)) card
    ⟨∅, mem_filter.2 ⟨mem_univ _, J₁, ℱ₁, d₁, h₁, by simp, fun _ _ => le_rfl⟩⟩
  obtain ⟨-, J, ℱ, d, h, hc, hm⟩ := mem_filter.1 hX
  refine ⟨J, X, ℱ, d, h, hc, hm, ?_⟩
  intro P₁ h1 P₂ h2 hne u hu v hv su sv du dv p hp hpJ hpX x hx hxJ hxX hadj
  obtain ⟨hpS, a1, a2⟩ := mem_filter.1 hp
  obtain ⟨d', h', hm', -⟩ := h.pair hF h1 h2 hne hu hv su sv du dv hpS hpJ hpX (by simp) a1 a2
  obtain ⟨ℱ'', d'', h'', hc'', hm''⟩ := h'.pendant hF (e := p) (y := x) (by simp) hx hxJ hxX
    (by simpa using hadj.ne.symm) hadj
  have e1 := h.card
  have e2 := h'.card
  have e3 : (insert p (∅ : Finset V)).erase p = ∅ := by simp
  rw [e3] at h''
  simp only [insert_empty_eq, card_singleton, card_empty] at e1 e2
  have := hmax (insert x X) (mem_filter.2 ⟨mem_univ _, _, _, _, h'', by
    rw [card_insert_of_notMem hxX]; omega, fun y hy => by
      rw [hm'' y hy]; exact (hm y hy).trans (hm' y hy)⟩)
  rw [card_insert_of_notMem hxX] at this
  omega

/-- The set `B` witnessing that a connector may be exchanged. -/
def KOK (G : SimpleGraph V) (S J X : Finset V) (t : ℕ) (K : Finset V) : Prop :=
  ∀ c ∈ K, ∃ B ⊆ S, t + 1 ≤ B.card ∧ c ∈ B ∧ Iso G S J X B

lemma stage3 (hF : Fam G Sᶜ 𝒬 d₀) (hc : Big G S 𝒬 d₀) {J X : Finset V} :
    ∀ n K ℱ d, St G S 𝒬 d₀ J X K ℱ d → ℱ.card = n + 1 → AllIso G S J X ℱ d →
      KOK G S J X 𝒬.card K → (n = 0 ∨ J.card + X.card + K.card + n ≤ 𝒬.card) →
      ∃ K' ℱ' d', St G S 𝒬 d₀ J X K' ℱ' d' ∧ ℱ'.card = 1 ∧ KOK G S J X 𝒬.card K' ∧
        K'.card = K.card + n ∧ ∀ x, x ∉ S → d x ≤ d' x := by
  intro n
  induction n with
  | zero => exact fun K ℱ d h h1 _ h3 _ => ⟨K, ℱ, d, h, h1, h3, rfl, fun _ _ => le_rfl⟩
  | succ n ih =>
    intro K ℱ d h h1 h2 h3 h4
    obtain ⟨P₁, p1, P₂, p2, hne⟩ := one_lt_card.1 (by omega : 1 < ℱ.card)
    obtain ⟨u, hu, su, du⟩ := h.mark p1
    obtain ⟨v, hv, sv, dv⟩ := h.mark p2
    have i12 : _ ≤ nS G S u + nS G S v := h.ineq hF hc p1 p2 hne hu hv su sv du dv
    have hcn := cn_card (G := G) (S := S) u v
    have hex : ∃ c ∈ cn G S u v, c ∉ J ∪ (X ∪ K) := by
      by_contra hcon
      push Not at hcon
      have := card_le_card (show cn G S u v ⊆ J ∪ (X ∪ K) from hcon)
      have := card_union_le J (X ∪ K)
      have := card_union_le X K
      omega
    obtain ⟨c, hcc, hcn'⟩ := hex
    simp only [mem_union, not_or] at hcn'
    obtain ⟨hcJ, hcX, hcK⟩ := hcn'
    obtain ⟨hcS, a1, a2⟩ := mem_filter.1 hcc
    obtain ⟨d', h', hm', -⟩ := h.pair hF p1 p2 hne hu hv su sv du dv hcS hcJ hcX hcK a1 a2
    have e1 := h.card
    have e2 := h'.card
    have e3 := card_insert_of_notMem hcK
    obtain ⟨K', ℱ', d'', k1, k2, k3, k4, k5⟩ := ih _ _ _ h' (by omega) (by
      intro R₁ r1 R₂ r2 hR x hx y hy sx sy dx dy
      obtain ⟨Q₁, q1, m1⟩ := (h.fam.mem x).1 (by simp [sx])
      obtain ⟨Q₂, q2, m2⟩ := (h.fam.mem y).1 (by simp [sy])
      refine h2 Q₁ q1 Q₂ q2 ?_ x m1 y m2 sx sy ((hm' x sx).trans dx) ((hm' y sy).trans dy)
      rintro rfl
      have : ∃ R ∈ ℱ \ {P₁, P₂} ∪ {insert c P₁ ∪ P₂}, Q₁ ⊆ R := by
        by_cases hQ : Q₁ ∈ ({P₁, P₂} : Finset (Finset V))
        · refine ⟨insert c P₁ ∪ P₂, by simp, ?_⟩
          simp only [mem_insert, mem_singleton] at hQ
          rcases hQ with rfl | rfl
          · exact (subset_insert _ _).trans subset_union_left
          · exact subset_union_right
        · exact ⟨Q₁, mem_union_left _ (mem_sdiff.2 ⟨q1, hQ⟩), Subset.refl _⟩
      obtain ⟨R, r, hQR⟩ := this
      exact hR ((h'.fam.uniq _ r1 _ r x hx (hQR m1)).trans
        (h'.fam.uniq _ r2 _ r y hy (hQR m2)).symm)) (by
      intro c' hc'
      rcases mem_insert.1 hc' with rfl | hc'
      · exact ⟨cn G S u v, filter_subset _ _, by omega, hcc,
          h2 P₁ p1 P₂ p2 hne u hu v hv su sv du dv⟩
      · exact h3 c' hc') (by omega)
    exact ⟨K', ℱ', d'', k1, k2, k3, by omega, fun x hx => (hm' x hx).trans (k5 x hx)⟩

lemma fill_one {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d) (hW : ∀ x, x ∉ S → x ∈ P)
    {u : V} (hu : u ∉ S) (h : (P ∩ S).card < nS G S u) :
    ∃ y ∈ S, y ∉ P ∧ ∃ d', TreeDeg G (insert y P) d' ∧ d' u = d u + 1 ∧ d' y = 1 ∧
      ∀ x ∈ P, x ≠ u → d' x = d x := by
  have : ∃ y ∈ S.filter (G.Adj u), y ∉ P ∩ S := by
    by_contra hc
    push Not at hc
    have := card_le_card (show S.filter (G.Adj u) ⊆ P ∩ S from hc)
    unfold nS at h; omega
  obtain ⟨y, hy, hyP⟩ := this
  obtain ⟨hyS, a⟩ := mem_filter.1 hy
  have hyP' : y ∉ P := fun e => hyP (mem_inter.2 ⟨e, hyS⟩)
  have h1 : u ≠ y := a.ne
  have h3 : ∀ x ∈ P, x ≠ u → d1 d u y (d u + 1) x = d x := fun x hx hxu => by
    have : x ≠ y := by rintro rfl; exact hyP' hx
    simp [d1, this, hxu]
  exact ⟨y, hyS, hyP', d1 d u y (d u + 1), hT.addLeaf (hW u hu) hyP' a (by simp [d1, h1])
    (by simp [d1]) h3, by simp [d1, h1], by simp [d1], h3⟩

lemma card_inter_insert {P : Finset V} {y : V} (hy : y ∈ S) (hyP : y ∉ P) :
    (insert y P ∩ S).card = (P ∩ S).card + 1 := by
  rw [insert_inter_of_mem hy, card_insert_of_notMem (fun e => hyP (mem_inter.1 e).1)]

lemma fill (N : ℕ) : ∀ μ, ∀ (P : Finset V) (d : V → ℕ), TreeDeg G P d → (∀ x, x ∉ S → x ∈ P) →
    (∀ x, x ∉ S → d x = 1 ∨ d x = 2) → ∑ x ∈ Sᶜ, (2 - d x) = μ →
    (∀ u, u ∉ S → d u = 1 → N ≤ nS G S u) → (P ∩ S).card + μ ≤ N →
    ∃ P' d', TreeDeg G P' d' ∧ P ⊆ P' ∧ (∀ x, x ∉ S → d' x = 2) ∧
      (∀ x ∈ P, x ∈ S → d' x = d x) ∧ (∀ x ∈ P', x ∉ P → d' x = 1) ∧
      (P' ∩ S).card = (P ∩ S).card + μ := by
  intro μ
  induction μ with
  | zero =>
    intro P d hT hW hd hs _ _
    refine ⟨P, d, hT, Subset.refl _, fun x hx => ?_, fun _ _ _ => rfl, fun x h1 h2 => absurd h1 h2,
      rfl⟩
    have := (sum_eq_zero_iff.1 hs) x (mem_compl.2 hx)
    have := hd x hx; omega
  | succ μ ih =>
    intro P d hT hW hd hs hN hc
    have : ∃ u, u ∉ S ∧ d u = 1 := by
      by_contra hcon
      push Not at hcon
      have : ∑ x ∈ Sᶜ, (2 - d x) = 0 := sum_eq_zero fun x hx => by
        have h1 := mem_compl.1 hx
        have := hd x h1; have := hcon x h1; omega
      omega
    obtain ⟨u, hu, du⟩ := this
    obtain ⟨y, hyS, hyP, d', hT', e1, e2, e3⟩ := fill_one (d := d) hT hW hu
      (lt_of_lt_of_le (by omega) (hN u hu du))
    have hbump := sum_bump (A := Sᶜ) (d := d) (d' := d') (mem_compl.2 hu) e1 (by omega)
      (fun x hx hxu => e3 x (hW x (mem_compl.1 hx)) hxu)
    have hci := card_inter_insert hyS hyP
    obtain ⟨P', d'', f1, f2, f3, f4, f5, f6⟩ := ih (insert y P) d' hT'
      (fun x hx => mem_insert_of_mem (hW x hx)) (fun x hx => by
        by_cases hxu : x = u
        · subst hxu; right; omega
        · rw [e3 x (hW x hx) hxu]; exact hd x hx) (by omega) (fun x hx dx => by
        by_cases hxu : x = u
        · subst hxu; omega
        · rw [e3 x (hW x hx) hxu] at dx; exact hN x hx dx) (by omega)
    refine ⟨P', d'', f1, (subset_insert _ _).trans f2, f3, fun x hx hxS => ?_, fun x hx hxP => ?_,
      by omega⟩
    · rw [f4 x (mem_insert_of_mem hx) hxS, e3 x hx (fun e => hu (e ▸ hxS))]
    · by_cases hxy : x = y
      · subst hxy; rw [f4 x (mem_insert_self _ _) hyS, e2]
      · exact f5 x hx (by simp [hxy, hxP])

/-- Give a third branch, a new leaf, to a connector `c` of degree two. -/
lemma fix_one (hO : Ore G) {P J X B : Finset V} {d : V → ℕ} {t i : ℕ} (hT : TreeDeg G P d)
    (hW : ∀ x, x ∉ S → x ∈ P) (dW : ∀ x, x ∉ S → d x = 2) (hJP : J ⊆ P) (hXP : X ⊆ P)
    (dJ : ∀ x ∈ J, d x = 3) (dS : ∀ x ∈ P, 1 ≤ d x) {c : V}
    (hc : c ∈ P) (hcJ : c ∉ J) (hcX : c ∉ X) (hBS : B ⊆ S) (hB : t + 1 ≤ B.card)
    (hcB : c ∈ B) (hiso : Iso G S J X B) (hcard : (P ∩ S).card = t + 1 + X.card + i)
    (hi : 2 * X.card + i ≤ 2) (hlt : (P ∩ S).card < S.card) :
    ∃ y ∈ S, y ∉ P ∧ ∃ d', TreeDeg G (insert y P) d' ∧ d' c = d c + 1 ∧ d' y = 1 ∧
      ∀ x ∈ P, x ≠ c → d' x = d x := by
  have hPc : ∀ x, x ∉ P → x ∈ S := fun x hx => by by_contra h; exact hx (hW x h)
  have hPcS : Pᶜ.card + (P ∩ S).card = S.card := by
    have : S = Pᶜ ∪ (P ∩ S) := by
      ext x; simp only [mem_union, mem_compl, mem_inter]; have := hPc x; tauto
    conv_rhs => rw [this]
    rw [card_union_of_disjoint]
    rw [disjoint_left]; intro x h1 h2; exact mem_compl.1 h1 (mem_inter.1 h2).1
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < Pᶜ.card)
  have hyP := mem_compl.1 hy
  have hyS := hPc y hyP
  have hcad : ∀ x, x ∉ P → ¬ G.Adj c x := fun x hx =>
    hiso c hcB hcJ hcX x (hPc x hx) (fun e => hx (hJP e)) (fun e => hx (hXP e))
  have hcy : c ≠ y := fun e => hyP (e ▸ hc)
  have h3 : ∀ x ∈ P, x ≠ c → d1 d c y (d c + 1) x = d x := fun x hx hxu => by
    have : x ≠ y := by rintro rfl; exact hyP hx
    simp [d1, this, hxu]
  refine ⟨y, hyS, hyP, d1 d c y (d c + 1), ?_, by simp [d1, hcy], by simp [d1], h3⟩
  rcases hT.exchange' hO hc hyP (hcad y hyP) ∅ (by simp) with h | h | h
  · exact h _ (by simp [d1, hcy]) (by simp [d1]) h3
  · simp at h
  exfalso
  have hR : dR G P c = 0 := by
    unfold dR; rw [card_eq_zero, filter_eq_empty_iff]
    exact fun x hx => hcad x (mem_compl.1 hx)
  let F := S.filter fun p => (p ∉ J ∧ p ∉ X) ∧ G.Adj y p
  have hsum : (dR G P y : ℤ) + ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) ≤ X.card + F.card := by
    have h4 : ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) ≤
        ∑ p ∈ P.filter (G.Adj y), ((if p ∈ X then (1 : ℤ) else 0) + if p ∈ F then 1 else 0) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      have hd1 := dS p hp1
      by_cases hpX : p ∈ X
      · simp only [hpX, ite_true]; split_ifs <;> omega
      by_cases hpJ : p ∈ J
      · rw [dJ p hpJ]; split_ifs <;> simp
      by_cases hpS : p ∈ S
      · have : p ∈ F := mem_filter.2 ⟨hpS, ⟨hpJ, hpX⟩, hp2⟩
        simp only [this, hpX, ite_true, ite_false]; omega
      · rw [dW p hpS]; split_ifs <;> simp
    rw [sum_add_distrib, ← sum_filter, ← sum_filter] at h4
    simp only [sum_const, nsmul_eq_mul, mul_one] at h4
    have h5 : ((P.filter (G.Adj y)).filter (· ∈ X)).card ≤ X.card :=
      card_le_card fun x hx => (mem_filter.1 hx).2
    have h6 : dR G P y + ((P.filter (G.Adj y)).filter (· ∈ F)).card ≤ F.card := by
      unfold dR
      rw [← card_union_of_disjoint]
      · apply card_le_card
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · obtain ⟨h7, h8⟩ := mem_filter.1 hx
          have h9 := mem_compl.1 h7
          exact mem_filter.2 ⟨hPc x h9, ⟨fun e => h9 (hJP e), fun e => h9 (hXP e)⟩, h8⟩
        · exact (mem_filter.1 hx).2
      · rw [disjoint_left]; intro x h7 h8
        exact mem_compl.1 (mem_filter.1 h7).1 (mem_filter.1 (mem_filter.1 h8).1).1
    omega
  have hFc : F.card + t + 2 ≤ S.card ∨ F.card = 0 := by
    by_cases hyB : y ∈ B
    · right
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro p hp ⟨⟨h7, h8⟩, h9⟩
      exact hiso y hyB (fun e => hyP (hJP e)) (fun e => hyP (hXP e)) p hp h7 h8 h9
    · left
      have h7 : Disjoint F (insert y B) := by
        rw [disjoint_left]; intro p hp hp'
        obtain ⟨h8, h9, h10⟩ := mem_filter.1 hp
        rcases mem_insert.1 hp' with rfl | hp'
        · exact h10.ne rfl
        · exact hiso p hp' h9.1 h9.2 y hyS (fun e => hyP (hJP e)) (fun e => hyP (hXP e)) h10.symm
      have h8 := card_le_card (union_subset (filter_subset _ _ : F ⊆ S) (insert_subset hyS hBS))
      rw [card_union_of_disjoint h7, card_insert_of_notMem hyB] at h8
      omega
  rw [hR] at h
  simp only [card_empty] at h
  omega

end PartE

end OddTree

namespace OddTree
section PartF
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S : Finset V}

/-- One end of a path-like tree can be extended, when the tree has no cubic vertex. -/
lemma grow (hO : Ore G) {P : Finset V} {d : V → ℕ} (hT : TreeDeg G P d)
    (hd : ∀ x ∈ P, d x ≤ 2) {a : V} (ha : a ∈ P) (hP : P ≠ univ) :
    ∃ y, y ∉ P ∧ ∃ d', TreeDeg G (insert y P) d' ∧ d' a = d a + 1 ∧ d' y = 1 ∧
      ∀ x ∈ P, x ≠ a → d' x = d x := by
  have h3 : ∀ y, y ∉ P → d1 d a y (d a + 1) a = d a + 1 ∧ d1 d a y (d a + 1) y = 1 ∧
      ∀ x ∈ P, x ≠ a → d1 d a y (d a + 1) x = d x := by
    intro y hy
    have : a ≠ y := fun e => hy (e ▸ ha)
    refine ⟨by simp [d1, this], by simp [d1], fun x hx hxa => ?_⟩
    have : x ≠ y := by rintro rfl; exact hy hx
    simp [d1, this, hxa]
  by_cases h : ∃ y, y ∉ P ∧ G.Adj a y
  · obtain ⟨y, hy, e⟩ := h
    obtain ⟨e1, e2, e3⟩ := h3 y hy
    exact ⟨y, hy, _, hT.addLeaf ha hy e e1 e2 e3, e1, e2, e3⟩
  · push Not at h
    obtain ⟨y, hy⟩ : ∃ y, y ∉ P := by
      by_contra hc; push Not at hc; exact hP (eq_univ_iff_forall.2 hc)
    obtain ⟨e1, e2, e3⟩ := h3 y hy
    refine ⟨y, hy, _, ?_, e1, e2, e3⟩
    rcases hT.exchange' hO ha hy (h y hy) ∅ (by simp) with k | k | k
    · exact k _ e1 e2 e3
    · simp at k
    exfalso
    have hR : dR G P a = 0 := by
      unfold dR; rw [card_eq_zero, filter_eq_empty_iff]
      exact fun x hx => h x (mem_compl.1 hx)
    have h4 := dR_lt (G := G) hy
    have h5 : ∑ p ∈ P.filter (G.Adj y), (2 - (d p : ℤ)) ≤ ∑ p ∈ P, (2 - (d p : ℤ)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => by
        have := hd p hp; omega
    have h6 : ∑ p ∈ P, (2 - (d p : ℤ)) = 2 := by
      have := hT.sum
      rw [sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul]
      have h2 : ((∑ p ∈ P, d p : ℕ) : ℤ) = ∑ p ∈ P, (d p : ℤ) := by push_cast; rfl
      rw [← h2]; omega
    rw [hR] at k
    simp only [card_empty] at k
    omega

/-- The case of one path. -/
lemma adm_one (hO : Ore G) (hS : 2 ≤ S.card) {d : V → ℕ} (hT : TreeDeg G Sᶜ d)
    (hd : ∀ x, x ∉ S → d x ≤ 2) : ∃ P d', Adm G S P d' := by
  have hd' : ∀ x ∈ Sᶜ, d x ≤ 2 := fun x hx => hd x (mem_compl.1 hx)
  obtain ⟨a, ha, da⟩ := hT.end'
  have hcc := card_add_card_compl S
  obtain ⟨y, hy, d₁, hT1, e1, e2, e3⟩ := grow hO hT hd' ha (by
    intro e; rw [e, card_univ] at hcc; omega)
  have hyS : y ∈ S := by simpa using hy
  have hdef := hT.deficit hd'
  have hb := sum_bump ha e1 da e3
  have hle : ∀ x ∈ Sᶜ, d₁ x ≤ 2 := fun x hx => by
    by_cases hxa : x = a
    · subst hxa; omega
    · rw [e3 x hx hxa]; exact hd' x hx
  obtain ⟨b, hb1, hb2⟩ : ∃ b ∈ Sᶜ, d₁ b ≤ 1 := by
    by_contra hc
    push Not at hc
    have : ∑ x ∈ Sᶜ, (2 - d₁ x) = 0 := sum_eq_zero fun x hx => by have := hc x hx; omega
    omega
  obtain ⟨z, hz, d₂, hT2, f1, f2, f3⟩ := grow hO hT1 (by
    intro x hx; rcases mem_insert.1 hx with rfl | hx
    · omega
    · exact hle x hx) (mem_insert_of_mem hb1) (by
    intro e
    have := card_insert_of_notMem hy
    rw [e, card_univ] at this; omega)
  have hbump := sum_bump hb1 f1 hb2 (fun x hx hxb => f3 x (mem_insert_of_mem hx) hxb)
  have hzero : ∑ x ∈ Sᶜ, (2 - d₂ x) = 0 := by omega
  have hyb : y ≠ b := fun e => hy (e ▸ hb1)
  rw [mem_insert, not_or] at hz
  have hzS : z ∈ S := by simpa using hz.2
  refine ⟨_, d₂, hT2, fun x hx => by simp [hx], fun x hx => ⟨fun hxS => ?_, fun hxS => ?_⟩⟩
  · simp only [mem_insert, mem_compl, hxS, not_true_eq_false, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl f2
    · left; rw [f3 x (mem_insert_self _ _) hyb, e2]
  · have h1 := (sum_eq_zero_iff.1 hzero) x (mem_compl.2 hxS)
    by_cases hxb : x = b
    · subst hxb; omega
    · rw [f3 x (by simp [hxS]) hxb] at h1 ⊢
      have := hle x (mem_compl.2 hxS); omega

set_option maxHeartbeats 1600000 in
/-- The case of at least two paths. -/
lemma adm_many (hO : Ore G) (hS : Even S.card) {𝒬 : Finset (Finset V)} {d₀ : V → ℕ}
    (hF : Fam G Sᶜ 𝒬 d₀) (h2 : ∀ x, x ∉ S → d₀ x ≤ 2) (hc : Big G S 𝒬 d₀)
    (ht : 2 ≤ 𝒬.card) : ∃ P d', Adm G S P d' := by
  obtain ⟨J₁, ℱ₁, d₁, h₁, hpos, hle3, hthree⟩ := stage1 hF h2 hc ht
  obtain ⟨J, X, ℱ₂, d₂, h₂, hcard2, hm12, hiso⟩ := stage2 hF h₁
  have hc1 := h₁.card
  have hc2 := h₂.card
  simp only [card_empty, add_zero] at hc1 hc2
  -- `t + 1 ≤ s`
  have hts : 𝒬.card + 1 ≤ S.card := by
    obtain ⟨Q, hQ⟩ := card_pos.1 (by omega : 0 < 𝒬.card)
    obtain ⟨u, hu, du⟩ := (hF.tree _ hQ).end'
    have := nS_ge hF hc ht (mem_compl.1 ((hF.mem u).2 ⟨Q, hQ, hu⟩)) du
    have := nS_le (G := G) (S := S) u
    omega
  have hts2 : ℱ₁.card = 2 → 𝒬.card + 2 ≤ S.card := by
    intro h; rw [Nat.even_iff] at hS; omega
  have hpos2 : 1 ≤ ℱ₂.card := by
    obtain ⟨Q, hQ⟩ := card_pos.1 (by omega : 0 < 𝒬.card)
    obtain ⟨P, hP, -⟩ := h₂.sub Q hQ
    exact card_pos.2 ⟨P, hP⟩
  obtain ⟨K, ℱ, d, h, hone, hK, hKc, hm23⟩ := stage3 hF hc (ℱ₂.card - 1) ∅ ℱ₂ d₂ h₂ (by omega)
    hiso (by intro c hc; simp at hc) (by simp only [card_empty]; omega)
  obtain ⟨P, rfl⟩ := card_eq_one.1 hone
  have hc3 := h.card
  simp only [card_empty, card_singleton] at hc3 hKc
  have hPm : ∀ x, x ∈ P ↔ x ∉ S ∨ x ∈ J ∨ x ∈ X ∨ x ∈ K := fun x => by
    have := h.fam.mem x; simpa using this.symm
  have hT := h.fam.tree P (by simp)
  have hWP : ∀ x, x ∉ S → x ∈ P := fun x hx => (hPm x).2 (Or.inl hx)
  -- every path has at most one mark left
  have hone' : ∀ Q ∈ 𝒬, ∑ x ∈ Q, (2 - d x) ≤ 1 := by
    intro Q hQ
    refine (h.one Q hQ).resolve_left fun e => ?_
    obtain ⟨Q', hQ', hne⟩ := exists_mem_ne ht Q
    obtain ⟨x, hx⟩ := (hF.tree _ hQ').nonempty
    have hxS := mem_compl.1 ((hF.mem x).2 ⟨Q', hQ', hx⟩)
    rw [mem_singleton.1 e] at hne hQ
    exact hne (hF.uniq _ hQ' _ hQ x hx (hWP x hxS))
  have hd12 : ∀ x, x ∉ S → d x = 1 ∨ d x = 2 := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := (hF.mem x).1 (mem_compl.2 hx)
    have h3 := single_le_sum (f := fun x => 2 - d x) (fun _ _ => Nat.zero_le _) hxQ
    have := hone' Q hQ
    have := h.dW x hx
    omega
  have hpair : ∀ u v, u ∉ S → v ∉ S → u ≠ v → d u = 1 → d v = 1 →
      S.card + 𝒬.card + 1 ≤ nS G S u + nS G S v := by
    intro u v hu hv huv du dv
    obtain ⟨Q₁, q1, m1⟩ := (hF.mem u).1 (mem_compl.2 hu)
    obtain ⟨Q₂, q2, m2⟩ := (hF.mem v).1 (mem_compl.2 hv)
    refine hc Q₁ q1 Q₂ q2 ?_ u m1 v m2 ((h.mono u hu).trans du.le) ((h.mono v hv).trans dv.le)
    rintro rfl
    have h3 : ∑ x ∈ ({u, v} : Finset V), (2 - d x) ≤ ∑ x ∈ Q₁, (2 - d x) :=
      sum_le_sum_of_subset (by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    rw [sum_pair huv, du, dv] at h3
    have := hone' Q₁ q1
    omega
  -- the set of used vertices of `S`
  have hPS : P ∩ S = J ∪ (X ∪ K) := by
    ext x; rw [mem_inter, hPm]; simp only [mem_union]
    constructor
    · rintro ⟨e | e, e'⟩
      · exact absurd e' e
      · exact e
    · rintro (e | e | e)
      · exact ⟨Or.inr (Or.inl e), h.hJ e⟩
      · exact ⟨Or.inr (Or.inr (Or.inl e)), h.hX e⟩
      · exact ⟨Or.inr (Or.inr (Or.inr e)), h.hK e⟩
  have hdXK : Disjoint X K := disjoint_left.2 h.XK
  have hdJ : Disjoint J (X ∪ K) := disjoint_left.2 fun x hx hx' => by
    rcases mem_union.1 hx' with e | e
    · exact h.JX x hx e
    · exact h.JK x hx e
  have hPSc : (P ∩ S).card = J.card + (X.card + K.card) := by
    rw [hPS, card_union_of_disjoint hdJ, card_union_of_disjoint hdXK]
  -- number of marks
  have hμ : ∑ x ∈ Sᶜ, (2 - d x) + X.card = 2 + J.card := by
    have h3 := hT.sum
    have h4 : P = Sᶜ ∪ (J ∪ (X ∪ K)) := by ext x; rw [hPm]; simp
    have h5 : Disjoint Sᶜ (J ∪ (X ∪ K)) := by
      rw [← hPS, disjoint_left]; intro x hx hx'
      exact mem_compl.1 hx (mem_inter.1 hx').2
    have h6 : P.card = Sᶜ.card + (J.card + (X.card + K.card)) := by
      rw [← hPSc, hPS, ← card_union_of_disjoint h5, ← h4]
    rw [h6, h4, sum_union h5, sum_union hdJ, sum_union hdXK, sum_congr rfl h.dJ,
      sum_congr rfl h.dX, sum_congr rfl h.dK] at h3
    simp only [sum_const, smul_eq_mul] at h3
    have h7 : ∑ x ∈ Sᶜ, (2 - d x) + ∑ x ∈ Sᶜ, d x = 2 * Sᶜ.card := by
      rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => by have := h.dW x (mem_compl.1 hx); omega
    omega
  -- fill the marks
  have hfill : ∃ P' d', TreeDeg G P' d' ∧ P ⊆ P' ∧ (∀ x, x ∉ S → d' x = 2) ∧
      (∀ x ∈ P, x ∈ S → d' x = d x) ∧ (∀ x ∈ P', x ∉ P → d' x = 1) ∧
      (P' ∩ S).card = 𝒬.card + 1 + X.card := by
    by_cases hM : ∃ u, u ∉ S ∧ d u = 1
    · obtain ⟨u, hu, humin⟩ := exists_min_image (univ.filter fun u => u ∉ S ∧ d u = 1) (nS G S)
        (by obtain ⟨u, hu⟩ := hM; exact ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩⟩)
      obtain ⟨-, huS, du⟩ := mem_filter.1 hu
      have b1 := nS_ge hF hc ht huS ((h.mono u huS).trans du.le)
      have b2 : ℱ₁.card = 3 → 𝒬.card + 2 ≤ nS G S u := fun e =>
        (hthree e).2 u huS (((hm12 u huS).trans (hm23 u huS)).trans du.le)
      obtain ⟨y, hyS, hyP, d', hT', e1, e2, e3⟩ := fill_one hT hWP huS (by omega)
      have hbump := sum_bump (A := Sᶜ) (d := d) (d' := d') (mem_compl.2 huS) e1 (by omega)
        (fun x hx hxu => e3 x (hWP x (mem_compl.1 hx)) hxu)
      have hci := card_inter_insert hyS hyP
      obtain ⟨P', d'', f1, f2, f3, f4, f5, f6⟩ := fill (𝒬.card + X.card + 1)
        (∑ x ∈ Sᶜ, (2 - d' x)) (insert y P) d' hT'
        (fun x hx => mem_insert_of_mem (hWP x hx)) (fun x hx => by
          by_cases hxu : x = u
          · subst hxu; right; omega
          · rw [e3 x (hWP x hx) hxu]; exact hd12 x hx) rfl (fun x hx dx => by
          by_cases hxu : x = u
          · subst hxu; omega
          · rw [e3 x (hWP x hx) hxu] at dx
            have i1 := hpair x u hx huS hxu dx du
            have i2 := humin x (mem_filter.2 ⟨mem_univ _, hx, dx⟩)
            by_contra hlt
            by_cases h3 : ℱ₁.card = 3
            · have := (hthree h3).1; omega
            · omega) (by omega)
      refine ⟨P', d'', f1, (subset_insert _ _).trans f2, f3, fun x hx hxS => ?_,
        fun x hx hxP => ?_, by omega⟩
      · rw [f4 x (mem_insert_of_mem hx) hxS, e3 x hx (fun e => huS (e ▸ hxS))]
      · by_cases hxy : x = y
        · subst hxy; rw [f4 x (mem_insert_self _ _) hyS, e2]
        · exact f5 x hx (by simp [hxy, hxP])
    · push Not at hM
      have hd2 : ∀ x, x ∉ S → d x = 2 := fun x hx => (hd12 x hx).resolve_left (hM x hx)
      have : ∑ x ∈ Sᶜ, (2 - d x) = 0 := sum_eq_zero fun x hx => by
        simp [hd2 x (mem_compl.1 hx)]
      exact ⟨P, d, hT, Subset.refl _, hd2, fun _ _ _ => rfl, fun x h1 h2 => absurd h1 h2,
        by omega⟩
  obtain ⟨P', d', hT', hPP', dW', dS', dN', hcard'⟩ := hfill
  have hsubP : ∀ x, x ∈ J ∨ x ∈ X ∨ x ∈ K → x ∈ P := fun x hx => (hPm x).2 (Or.inr hx)
  have dJ' : ∀ x ∈ J, d' x = 3 := fun x hx =>
    (dS' x (hsubP x (Or.inl hx)) (h.hJ hx)).trans (h.dJ x hx)
  have dX' : ∀ x ∈ X, d' x = 1 := fun x hx =>
    (dS' x (hsubP x (Or.inr (Or.inl hx))) (h.hX hx)).trans (h.dX x hx)
  have dK' : ∀ x ∈ K, d' x = 2 := fun x hx =>
    (dS' x (hsubP x (Or.inr (Or.inr hx))) (h.hK hx)).trans (h.dK x hx)
  have dval : ∀ x ∈ P', x ∈ S → x ∉ K → d' x = 1 ∨ d' x = 3 := by
    intro x hx hxS hxK
    by_cases hxP : x ∈ P
    · rcases (hPm x).1 hxP with e | e | e | e
      · exact absurd hxS e
      · exact Or.inr (dJ' x e)
      · exact Or.inl (dX' x e)
      · exact absurd e hxK
    · exact Or.inl (dN' x hx hxP)
  have dpos : ∀ x ∈ P', 1 ≤ d' x := by
    intro x hx
    by_cases hxS : x ∈ S
    · by_cases hxK : x ∈ K
      · rw [dK' x hxK]; omega
      · rcases dval x hx hxS hxK with e | e <;> omega
    · rw [dW' x hxS]; omega
  have hWP' : ∀ x, x ∉ S → x ∈ P' := fun x hx => hPP' (hWP x hx)
  have hJP' : J ⊆ P' := fun x hx => hPP' (hsubP x (Or.inl hx))
  have hXP' : X ⊆ P' := fun x hx => hPP' (hsubP x (Or.inr (Or.inl hx)))
  have hKP' : K ⊆ P' := fun x hx => hPP' (hsubP x (Or.inr (Or.inr hx)))
  have hslack : ℱ₁.card = 3 → 2 * 𝒬.card + 6 ≤ S.card := fun e => (hthree e).1
  rcases (by omega : K.card = 0 ∨ K.card = 1 ∨ K.card = 2) with hk | hk | hk
  · have hK0 := card_eq_zero.1 hk
    exact ⟨P', d', hT', hWP', fun x hx => ⟨fun hxS => dval x hx hxS (by simp [hK0]), dW' x⟩⟩
  · obtain ⟨c, rfl⟩ := card_eq_one.1 hk
    have hcK : c ∈ ({c} : Finset V) := mem_singleton_self c
    obtain ⟨B, hBS, hBc, hcB, hBi⟩ := hK c hcK
    obtain ⟨y, hyS, hyP, d'', hT'', e1, e2, e3⟩ := fix_one (i := 0) hO hT' hWP' dW' hJP' hXP' dJ'
      dpos (hKP' hcK) (fun e => h.JK c e hcK) (fun e => h.XK c e hcK) hBS hBc hcB hBi
      (by omega) (by omega) (by omega)
    refine ⟨_, d'', hT'', fun x hx => mem_insert_of_mem (hWP' x hx), fun x hx =>
      ⟨fun hxS => ?_, fun hxS => ?_⟩⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl e2
      by_cases hxc : x = c
      · subst hxc; right; rw [e1, dK' x hcK]
      · rw [e3 x hx hxc]; exact dval x hx hxS (by simpa using hxc)
    · rw [e3 x (hWP' x hxS) (fun e => hxS (e ▸ h.hK hcK))]; exact dW' x hxS
  · obtain ⟨c, c', hcc, rfl⟩ := card_eq_two.1 hk
    have hcK : c ∈ ({c, c'} : Finset V) := by simp
    have hcK' : c' ∈ ({c, c'} : Finset V) := by simp
    obtain ⟨B, hBS, hBc, hcB, hBi⟩ := hK c hcK
    obtain ⟨B', hBS', hBc', hcB', hBi'⟩ := hK c' hcK'
    obtain ⟨y, hyS, hyP, d'', hT'', e1, e2, e3⟩ := fix_one (i := 0) hO hT' hWP' dW' hJP' hXP' dJ'
      dpos (hKP' hcK) (fun e => h.JK c e hcK) (fun e => h.XK c e hcK) hBS hBc hcB hBi
      (by omega) (by omega) (by omega)
    have hci := card_inter_insert hyS hyP
    have g1 : ∀ x, x ∉ S → d'' x = 2 := fun x hxS => by
      rw [e3 x (hWP' x hxS) (fun e => hxS (e ▸ h.hK hcK))]; exact dW' x hxS
    obtain ⟨z, hzS, hzP, d₃, hT₃, f1, f2, f3⟩ := fix_one (i := 1) hO hT''
      (fun x hx => mem_insert_of_mem (hWP' x hx)) g1 (hJP'.trans (subset_insert _ _))
      (hXP'.trans (subset_insert _ _))
      (fun x hx => by
        rw [e3 x (hJP' hx) (fun e => h.JK x hx (e ▸ hcK))]; exact dJ' x hx)
      (fun x hx => by
        rcases mem_insert.1 hx with rfl | hx
        · omega
        by_cases hxc : x = c
        · subst hxc; omega
        · rw [e3 x hx hxc]; exact dpos x hx)
      (mem_insert_of_mem (hKP' hcK')) (fun e => h.JK c' e hcK') (fun e => h.XK c' e hcK') hBS' hBc'
      hcB' hBi' (by omega) (by omega) (by omega)
    refine ⟨_, d₃, hT₃, fun x hx => mem_insert_of_mem (mem_insert_of_mem (hWP' x hx)), fun x hx =>
      ⟨fun hxS => ?_, fun hxS => ?_⟩⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl f2
      by_cases hxc' : x = c'
      · subst hxc'; right; rw [f1, e3 x (hKP' hcK') hcc.symm, dK' x hcK']
      rw [f3 x hx hxc']
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inl e2
      by_cases hxc : x = c
      · subst hxc; right; rw [e1, dK' x hcK]
      · rw [e3 x hx hxc]; exact dval x hx hxS (by simp [hxc, hxc'])
    · rw [f3 x (mem_insert_of_mem (hWP' x hxS)) (fun e => hxS (e ▸ h.hK hcK'))]; exact g1 x hxS

/-- Existence of an admissible tree (Proposition 2.4 of Wang and Wu, under the condition on
nonadjacent pairs only). -/
lemma exists_adm (hO : Ore G) (hS : Even S.card) (hne : S.Nonempty) : ∃ P d, Adm G S P d := by
  have hS2 : 2 ≤ S.card := by
    have := card_pos.2 hne
    rw [Nat.even_iff] at hS; omega
  obtain ⟨𝒬, d, hF, h2, hc⟩ := good_cover hO S
  rcases (by omega : 𝒬.card = 0 ∨ 𝒬.card = 1 ∨ 2 ≤ 𝒬.card) with h | h | h
  · have hS' : ∀ x, x ∈ S := by
      intro x; by_contra hx
      obtain ⟨Q, hQ, -⟩ := (hF.mem x).1 (mem_compl.2 hx)
      rw [card_eq_zero.1 h] at hQ; simp at hQ
    obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by
      by_contra hc'
      push Not at hc'
      obtain ⟨x, -, y, -, hxy⟩ := one_lt_card.1 hS2
      have h3 := hO x y hxy (hc' x y)
      have h4 : ∀ x, G.degree x = 0 := fun x => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro z hz; exact hc' x z ((SimpleGraph.mem_neighborFinset _ _ _).1 hz)
      rw [h4, h4] at h3; omega
    refine ⟨insert y {x}, fun _ => 1, ?_, fun z hz => absurd (hS' z) hz,
      fun z _ => ⟨fun _ => Or.inl rfl, fun hz => absurd (hS' z) hz⟩⟩
    exact (TreeDeg.single x (d := fun _ => 0) rfl).addLeaf (mem_singleton_self x)
      (by simpa using hxy.ne.symm) hxy rfl rfl (fun z hz hz' => absurd (mem_singleton.1 hz) hz')
  · obtain ⟨Q, rfl⟩ := card_eq_one.1 h
    have : Q = Sᶜ := by ext x; have := hF.mem x; simpa using this.symm
    exact adm_one hO hS2 (this ▸ hF.tree Q (by simp)) h2
  · exact adm_many hO hS hF h2 hc h

/-- An admissible tree exists. -/
theorem exists_admissible (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hS : Even S.card) (hne : S.Nonempty) :
    ∃ T : G.Subgraph, Admissible G S T := by
  obtain ⟨P, d, hA⟩ := exists_adm (G := G) hO hS hne
  obtain ⟨⟨T, h1, h2, h3⟩, h4, h5⟩ := id hA
  have hm : ∀ x, x ∈ T.verts ↔ x ∈ P := fun x => by rw [h1]; simp
  refine ⟨T, h2, ?_, fun v hv => (hm v).2 (h4 v hv), fun v hv hS => ?_, fun v hv hS => ?_⟩
  · rw [h1, Set.ncard_coe_finset]
    have h6 := hA.1.sum
    have h7 : P.card ≤ ∑ x ∈ P, d x := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun x hx => by rcases hA.val hx with e | e | e <;> omega
    omega
  · rw [h3 v ((hm v).1 hv)]; exact (h5 v ((hm v).1 hv)).1 hS
  · rw [h3 v ((hm v).1 hv)]; exact (h5 v ((hm v).1 hv)).2 hS

/-- **Main theorem** (answer to Question 4.2 of Wang and Wu). If `d(x) + d(y) ≥ n + 1` for all
distinct nonadjacent `x, y`, then for every nonempty `S` of even size `G` has a spanning tree `H`
with degree `1` or `3` at the vertices of `S` and degree `2` at all other vertices. -/
theorem main (G : SimpleGraph V) [DecidableRel G.Adj]
    (hO : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card V + 1 ≤ G.degree x + G.degree y)
    (S : Finset V) (hS : Even S.card) (hne : S.Nonempty) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTree ∧
      (∀ v ∈ S, (H.neighborSet v).ncard = 1 ∨ (H.neighborSet v).ncard = 3) ∧
      ∀ v, v ∉ S → (H.neighborSet v).ncard = 2 :=
  exists_spanning_tree G hO S hS (exists_admissible G hO S hS hne)

end PartF

end OddTree

#print axioms OddTree.main
#print axioms OddTree.exists_spanning_admissible
#print axioms OddTree.exists_admissible
#print axioms OddTree.leaf_facts
