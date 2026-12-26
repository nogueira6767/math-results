import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Conjecture G.55 of Bajnok's book holds

Source: B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, arXiv:1705.07444v2,
Section G.1.2 (printed page 348), Conjecture G.55:
"For all positive integers n, we have `μ(Z_n, [0,2]) = v_2(n, 4)`."
Here `μ(G,[0,s]) = max { |A| : A ⊆ G; 0 ≤ l < k ≤ s ⇒ kA ∩ lA = ∅ }` (p. 345) and
`v_g(n,h) = max { (⌊(d-1-gcd(d,g))/h⌋+1)·n/d : d ∣ n }` (p. 84).

COVERS: `conjecture_G55`, the full conjecture for every `n ≥ 1`, both bounds, with no hypothesis.
The lower bound (Corollary G.54) is reproved.

DOES NOT COVER: `s ≥ 3`, the closed form of `v_2(n,4)`, or non-cyclic groups.

KNESER'S THEOREM. Mathlib v4.37.1 does not contain it (`grep -ri kneser` finds only a blog link in
`Mathlib/Combinatorics/Additive/VerySmallDoubling.lean`). It is NOT assumed here: `theorem kneser`
below proves it for every finite abelian group. The same proof is in `Kneser.lean`.
-/

open Finset
open scoped Pointwise

namespace G55

/-- Kneser's addition theorem for the group `G`: for non-empty finite `A, B` there is a subgroup `H`
with `A + B + H = A + B` and `|A+B| ≥ |A+H| + |B+H| - |H|`. -/
def Kneser (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A B : Finset G, A.Nonempty → B.Nonempty → ∃ H : AddSubgroup G,
    (A : Set G) + (B : Set G) + (H : Set G) = (A : Set G) + (B : Set G) ∧
    ((A : Set G) + (H : Set G)).ncard + ((B : Set G) + (H : Set G)).ncard
      ≤ ((A : Set G) + (B : Set G)).ncard + Nat.card H

/-! ### Kneser's theorem for finite abelian groups

`W C N` says that `C` is a union of cosets of a subgroup `H` with `N ≤ |C| + |H|`. Two facts give
the theorem: `W` passes to unions (`W_union`), and each element of `A + B` lies in some `C ⊆ A + B`
with `W C (|A|+|B|)` (`exists_W`, by the e-transform). -/
section KneserProof
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The elements of a subgroup as a `Finset`. -/
noncomputable def fs (H : AddSubgroup G) : Finset G := by
  classical exact Finset.univ.filter fun x => x ∈ H

omit [DecidableEq G] in
theorem mem_fs {H : AddSubgroup G} {x : G} : x ∈ fs H ↔ x ∈ H := by simp [fs]

omit [DecidableEq G] in
theorem card_fs (H : AddSubgroup G) : (fs H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

def Per (C : Finset G) (H : AddSubgroup G) : Prop := ∀ x ∈ C, ∀ h ∈ H, x + h ∈ C

def W (C : Finset G) (N : ℕ) : Prop := ∃ H : AddSubgroup G, Per C H ∧ N ≤ C.card + (fs H).card

omit [Fintype G] [DecidableEq G] in
theorem Per.not_mem {C : Finset G} {H : AddSubgroup G} (hC : Per C H) {x h : G} (hh : h ∈ H)
    (hx : x ∉ C) : x + h ∉ C := fun h' => hx (by
  have := hC _ h' (-h) (H.neg_mem hh)
  rwa [add_neg_cancel_right] at this)

omit [DecidableEq G] in
theorem card_fs_le (L : AddSubgroup G) (X : Finset G) (hX : Per X L) (hne : X.Nonempty) :
    (fs L).card ≤ X.card := by
  obtain ⟨a, ha⟩ := hne
  refine Finset.card_le_card_of_injOn (fun h => a + h) ?_ ?_
  · intro h hh; exact hX a ha h (mem_fs.1 hh)
  · intro h _ h' _ e; exact add_left_cancel e

theorem card_prod_le (H₁ H₂ : AddSubgroup G) (X Y P : Finset G) (x : G)
    (hX : ∀ a ∈ X, a ∈ H₁) (hY : ∀ b ∈ Y, b ∈ H₂) (hP : ∀ a ∈ X, ∀ b ∈ Y, x + a + b ∈ P) :
    X.card * Y.card ≤ (fs (H₁ ⊓ H₂)).card * P.card := by
  rw [← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p : G × G => x + p.1 + p.2) ?_ _ ?_
  · rintro ⟨a, b⟩ h
    rw [Finset.mem_product] at h
    exact hP a h.1 b h.2
  · intro c _
    rcases (Finset.filter (fun p : G × G => x + p.1 + p.2 = c) (X ×ˢ Y)).eq_empty_or_nonempty
      with h | ⟨⟨a₀, b₀⟩, h₀⟩
    · rw [h]; simp
    · rw [Finset.mem_filter, Finset.mem_product] at h₀
      obtain ⟨⟨ha₀, hb₀⟩, e₀⟩ := h₀
      simp only at ha₀ hb₀ e₀
      refine Finset.card_le_card_of_injOn (fun p => p.1 - a₀) ?_ ?_
      · rintro ⟨a, b⟩ h
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h
        obtain ⟨⟨ha, hb⟩, e⟩ := h
        simp only at ha hb e
        rw [Finset.mem_coe, mem_fs, AddSubgroup.mem_inf]
        refine ⟨H₁.sub_mem (hX a ha) (hX _ ha₀), ?_⟩
        have : a - a₀ = b₀ - b := by
          have := e.trans e₀.symm
          rw [add_assoc, add_assoc, add_right_inj] at this
          rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
        simp only [this]
        exact H₂.sub_mem (hY _ hb₀) (hY b hb)
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
        rw [Finset.mem_coe, Finset.mem_filter] at h h'
        have e1 : a = a' := sub_left_injective e
        have e2 := h.2.trans h'.2.symm
        simp only at e2
        subst e1
        rw [add_right_inj] at e2
        rw [e2]

/-- Arithmetic core of the union lemma. -/
theorem arith {l h₁ h₂ p j q r P Q : ℕ} (hl : 0 < l) (e₁ : p + j = h₁) (e₂ : q + r = h₂)
    (hp : l ≤ p) (hq : l ≤ q) (hj : j = 0 ∨ l ≤ j) (hr : r = 0 ∨ l ≤ r)
    (hP : p * q ≤ l * P) (hQ : j * r ≤ l * Q) : h₁ ≤ P + l ∨ h₂ ≤ Q + l ∨ h₂ ≤ P := by
  subst e₁; subst e₂
  rcases hj with rfl | hj
  · left
    have : l * p ≤ l * P := by nlinarith
    have := Nat.le_of_mul_le_mul_left this hl
    omega
  rcases hr with rfl | hr
  · right; right
    have : l * q ≤ l * P := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hl
  rcases le_total j q with h | h
  · left
    have h1 : p * j ≤ p * q := Nat.mul_le_mul_left _ h
    have h2 : l * (p + j) ≤ l * (P + l) := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
      nlinarith [Nat.zero_le (p' * j')]
    exact Nat.le_of_mul_le_mul_left h2 hl
  · right; left
    have h1 : q * r ≤ j * r := Nat.mul_le_mul_right _ h
    have h2 : l * (q + r) ≤ l * (Q + l) := by
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
      obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
      nlinarith [Nat.zero_le (q' * r')]
    exact Nat.le_of_mul_le_mul_left h2 hl

theorem union_core (C₁ C₂ : Finset G) (H₁ H₂ : AddSubgroup G) (h₁ : Per C₁ H₁) (h₂ : Per C₂ H₂)
    (x : G) (hx₂ : x ∈ C₂) (hx₁ : x ∉ C₁) :
    (fs H₁).card ≤ (C₂ \ C₁).card + (fs (H₁ ⊓ H₂)).card ∨
    (fs H₂).card ≤ (C₁ \ C₂).card + (fs (H₁ ⊓ H₂)).card ∨
    (fs H₂).card ≤ (C₂ \ C₁).card := by
  classical
  have split : ∀ (S : Finset G) (p : G → Prop) [DecidablePred p],
      (S.filter p).card + (S.filter fun a => ¬ p a).card = S.card := fun S p _ =>
    Finset.card_filter_add_card_filter_not (s := S) p
  have alt : ∀ X : Finset G, Per X (H₁ ⊓ H₂) → X.card = 0 ∨ (fs (H₁ ⊓ H₂)).card ≤ X.card := by
    intro X hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · left; rfl
    · right; exact card_fs_le _ X hX hne
  have hl : 0 < (fs (H₁ ⊓ H₂)).card := Finset.card_pos.2 ⟨0, mem_fs.2 (AddSubgroup.zero_mem _)⟩
  refine arith hl (split (fs H₁) fun a => x + a ∈ C₂)
    ((add_comm _ _).trans (split (fs H₂) fun b => x + b ∈ C₁)) ?_ ?_ (alt _ ?_) (alt _ ?_) ?_ ?_
  · refine card_fs_le _ _ ?_ ⟨0, ?_⟩
    · intro a ha k hk
      rw [Finset.mem_filter, mem_fs] at ha ⊢
      exact ⟨H₁.add_mem ha.1 hk.1, by rw [← add_assoc]; exact h₂ _ ha.2 k hk.2⟩
    · rw [Finset.mem_filter, mem_fs]; exact ⟨H₁.zero_mem, by simpa using hx₂⟩
  · refine card_fs_le _ _ ?_ ⟨0, ?_⟩
    · intro a ha k hk
      rw [Finset.mem_filter, mem_fs] at ha ⊢
      exact ⟨H₂.add_mem ha.1 hk.2, by rw [← add_assoc]; exact h₁.not_mem hk.1 ha.2⟩
    · rw [Finset.mem_filter, mem_fs]; exact ⟨H₂.zero_mem, by simpa using hx₁⟩
  · intro a ha k hk
    rw [Finset.mem_filter, mem_fs] at ha ⊢
    exact ⟨H₁.add_mem ha.1 hk.1, by rw [← add_assoc]; exact h₂.not_mem hk.2 ha.2⟩
  · intro a ha k hk
    rw [Finset.mem_filter, mem_fs] at ha ⊢
    exact ⟨H₂.add_mem ha.1 hk.2, by rw [← add_assoc]; exact h₁ _ ha.2 k hk.1⟩
  · refine card_prod_le H₁ H₂ _ _ _ x (fun a ha => mem_fs.1 (Finset.mem_filter.1 ha).1)
      (fun a ha => mem_fs.1 (Finset.mem_filter.1 ha).1) ?_
    intro a ha b hb
    rw [Finset.mem_filter, mem_fs] at ha hb
    rw [Finset.mem_sdiff]
    refine ⟨h₂ _ ha.2 b hb.1, ?_⟩
    rw [add_right_comm]; exact h₁.not_mem ha.1 hb.2
  · refine card_prod_le H₁ H₂ _ _ _ x (fun a ha => mem_fs.1 (Finset.mem_filter.1 ha).1)
      (fun a ha => mem_fs.1 (Finset.mem_filter.1 ha).1) ?_
    intro a ha b hb
    rw [Finset.mem_filter, mem_fs] at ha hb
    rw [Finset.mem_sdiff]
    refine ⟨?_, h₂.not_mem hb.1 ha.2⟩
    rw [add_right_comm]; exact h₁ _ hb.2 a ha.1

theorem W_union {C₁ C₂ : Finset G} {N : ℕ} (w₁ : W C₁ N) (w₂ : W C₂ N) : W (C₁ ∪ C₂) N := by
  by_cases s₁ : C₁ ⊆ C₂
  · rwa [Finset.union_eq_right.2 s₁]
  by_cases s₂ : C₂ ⊆ C₁
  · rwa [Finset.union_eq_left.2 s₂]
  obtain ⟨H₁, p₁, n₁⟩ := w₁
  obtain ⟨H₂, p₂, n₂⟩ := w₂
  obtain ⟨y, hy₁, hy₂⟩ := Finset.not_subset.1 s₁
  obtain ⟨x, hx₂, hx₁⟩ := Finset.not_subset.1 s₂
  refine ⟨H₁ ⊓ H₂, ?_, ?_⟩
  · intro z hz k hk
    rw [Finset.mem_union] at hz ⊢
    exact hz.imp (fun h => p₁ z h k hk.1) fun h => p₂ z h k hk.2
  · have u₁ : (C₁ ∪ C₂).card = C₁.card + (C₂ \ C₁).card := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have u₂ : (C₁ ∪ C₂).card = C₂.card + (C₁ \ C₂).card := by
      rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have a := union_core C₁ C₂ H₁ H₂ p₁ p₂ x hx₂ hx₁
    have b := union_core C₂ C₁ H₂ H₁ p₂ p₁ y hy₁ hy₂
    rw [inf_comm] at b
    omega

/-- The e-transform argument. -/
theorem exists_W (k : ℕ) : ∀ A B : Finset G, B.card ≤ k → ∀ a ∈ A, (0 : G) ∈ B →
    ∃ C ⊆ A + B, a ∈ C ∧ W C (A.card + B.card) := by
  induction k with
  | zero => intro A B hB a _ h0; simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hB)] at h0
  | succ k ih =>
    intro A B hB a ha h0
    by_cases hall : ∀ e ∈ A, ∀ b ∈ B, e + b ∈ A
    · -- `B` lies in the stabiliser of `A`
      let H : AddSubgroup G :=
        { carrier := {g | ∀ x, x + g ∈ A ↔ x ∈ A}
          zero_mem' := fun x => by rw [add_zero]
          add_mem' := fun {g h} hg hh x => by rw [← add_assoc, hh, hg]
          neg_mem' := fun {g} hg x => by rw [← hg (x + -g), neg_add_cancel_right] }
      refine ⟨A, fun x hx => ?_, ha, H, fun x hx h hh => (hh x).2 hx, ?_⟩
      · simpa using Finset.add_mem_add hx h0
      · refine Nat.add_le_add_left (Finset.card_le_card fun b hb => mem_fs.2 ?_) _
        have himg : A.image (fun x => x + b) = A :=
          Finset.eq_of_subset_of_card_le
            (fun y hy => by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hall x hx b hb)
            (Finset.card_image_of_injective _ (add_left_injective b)).ge
        intro x
        constructor
        · intro hx
          rw [← himg, Finset.mem_image] at hx
          obtain ⟨y, hy, e⟩ := hx
          rwa [← add_right_cancel e]
        · intro hx; exact hall x hx b hb
    · push Not at hall
      obtain ⟨e, he, b, hb, heb⟩ := hall
      let A' := A ∪ B.image (fun x => e + x)
      let B' := B.filter fun x => e + x ∈ A
      have hc : A'.card + B'.card = A.card + B.card := by
        have h1 := Finset.card_union_add_card_inter A (B.image fun x => e + x)
        have h2 : (A ∩ B.image fun x => e + x) = B'.image fun x => e + x := by
          ext y
          simp only [B', Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨hy, x, hx, rfl⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨hy, x, hx, rfl⟩
        rw [h2, Finset.card_image_of_injective _ (add_right_injective e),
          Finset.card_image_of_injective _ (add_right_injective e)] at h1
        exact h1
      have hlt : B'.card < B.card := Finset.card_lt_card
        ⟨Finset.filter_subset _ _, fun h => heb (Finset.mem_filter.1 (h hb)).2⟩
      obtain ⟨C, hC, haC, hW⟩ := ih A' B' (by omega) a (Finset.mem_union_left _ ha)
        (Finset.mem_filter.2 ⟨h0, by simpa using he⟩)
      refine ⟨C, hC.trans ?_, haC, hc ▸ hW⟩
      intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hz
      rw [Finset.mem_filter] at hv
      rcases Finset.mem_union.1 hu with hu | hu
      · exact Finset.add_mem_add hu hv.1
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
        rw [add_right_comm]; exact Finset.add_mem_add hv.2 hw

theorem W_add (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    W (A + B) (A.card + B.card) := by
  have h1 : ∀ c ∈ A + B, ∃ C ⊆ A + B, c ∈ C ∧ W C (A.card + B.card) := by
    intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hc
    -- translate so that `b` becomes `0`
    let A' := A.image fun x => x + b
    let B' := B.image fun x => x - b
    have hA' : A'.card = A.card := Finset.card_image_of_injective _ (add_left_injective b)
    have hB' : B'.card = B.card := Finset.card_image_of_injective _ sub_left_injective
    have hAB : A' + B' = A + B := by
      ext z
      simp only [A', B', Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨u, hu, v, hv, by abel⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, by abel⟩
    have := exists_W B'.card A' B' le_rfl (a + b) (Finset.mem_image_of_mem _ ha)
      (Finset.mem_image.2 ⟨b, hb, sub_self b⟩)
    rwa [hAB, hA', hB'] at this
  have h2 : ∀ T : Finset G, T ⊆ A + B → T.Nonempty →
      ∃ C ⊆ A + B, T ⊆ C ∧ W C (A.card + B.card) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
    | insert c T _ ih =>
      intro hT _
      obtain ⟨C, hC, hcC, hW⟩ := h1 c (hT (Finset.mem_insert_self c T))
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact ⟨C, hC, by simpa using hcC, hW⟩
      · obtain ⟨D, hD, hTD, hW'⟩ := ih ((Finset.subset_insert c T).trans hT) hne
        exact ⟨C ∪ D, Finset.union_subset hC hD, Finset.insert_subset
          (Finset.mem_union_left _ hcC) (hTD.trans Finset.subset_union_right), W_union hW hW'⟩
  obtain ⟨C, hC, hC', hW⟩ := h2 (A + B) (Finset.Subset.refl _) (hA.add hB)
  rwa [Finset.Subset.antisymm hC hC'] at hW

end KneserProof

/-- **Kneser's theorem** for finite abelian groups. -/
theorem kneser (G : Type*) [AddCommGroup G] [Finite G] : Kneser G := by
  classical
  have := Fintype.ofFinite G
  intro A B hA hB
  let S : AddSubgroup G :=
    { carrier := {g | ∀ x, x + g ∈ A + B ↔ x ∈ A + B}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := fun {g h} hg hh x => by rw [← add_assoc, hh, hg]
      neg_mem' := fun {g} hg x => by rw [← hg (x + -g), neg_add_cancel_right] }
  have hS : A + B + fs S = A + B := by
    ext z
    rw [Finset.mem_add]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩; exact (mem_fs.1 hg x).2 hx
    · intro hz; exact ⟨z, hz, 0, mem_fs.2 S.zero_mem, add_zero z⟩
  have hSS : fs S + fs S = fs S := by
    ext z
    rw [Finset.mem_add]
    constructor
    · rintro ⟨x, hx, g, hg, rfl⟩; exact mem_fs.2 (S.add_mem (mem_fs.1 hx) (mem_fs.1 hg))
    · intro hz; exact ⟨z, hz, 0, mem_fs.2 S.zero_mem, add_zero z⟩
  have hsum : (A + fs S) + (B + fs S) = A + B := by
    rw [add_add_add_comm, hSS, hS]
  have hco : ((fs S : Finset G) : Set G) = (S : Set G) := by ext x; simp [mem_fs]
  have hSne : (fs S).Nonempty := ⟨0, mem_fs.2 S.zero_mem⟩
  obtain ⟨H, hper, hN⟩ := W_add (A + fs S) (B + fs S) (hA.add hSne) (hB.add hSne)
  rw [hsum] at hper hN
  have hle : (fs H).card ≤ (fs S).card := Finset.card_le_card fun g hg => mem_fs.2 fun x =>
    ⟨fun h => by
      have := hper _ h (-g) (H.neg_mem (mem_fs.1 hg))
      rwa [add_neg_cancel_right] at this, fun h => hper x h g (mem_fs.1 hg)⟩
  refine ⟨S, ?_, ?_⟩
  · rw [← hco, ← Finset.coe_add, ← Finset.coe_add, hS]
  · rw [← hco, ← Finset.coe_add, ← Finset.coe_add, ← Finset.coe_add, Set.ncard_coe_finset,
      Set.ncard_coe_finset, Set.ncard_coe_finset, ← card_fs]
    omega

/-- `v_g(n,h) = max { (⌊(d-1-gcd(d,g))/h⌋+1)·n/d : d ∣ n }` (book, p. 84).
The quotient is integer division in `ℤ`, i.e. the floor for `h > 0`. -/
def vterm (g h n d : ℕ) : ℤ := (((d : ℤ) - 1 - (Nat.gcd d g : ℕ)) / (h : ℤ) + 1) * ((n / d : ℕ) : ℤ)

def vg (g n h : ℕ) : ℕ := n.divisors.sup fun d => (vterm g h n d).toNat

/-- Every term is non-negative, so `toNat` above loses nothing. -/
theorem vterm_nonneg (g h n d : ℕ) (hh : 0 < h) (hd : 0 < d) : 0 ≤ vterm g h n d := by
  have h1 : ((Nat.gcd d g : ℕ) : ℤ) ≤ d := by exact_mod_cast Nat.gcd_le_left g hd
  have h2 : (-1 : ℤ) ≤ ((d : ℤ) - 1 - (Nat.gcd d g : ℕ)) / (h : ℤ) := by
    rw [Int.le_ediv_iff_mul_le (by exact_mod_cast hh)]
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh
    linarith
  exact mul_nonneg (by linarith) (by positivity)

theorem le_vg {g n h d c : ℕ} (hn : 0 < n) (hd : d ∣ n) (hc : (c : ℤ) ≤ vterm g h n d) :
    c ≤ vg g n h := by
  have : (vterm g h n d).toNat ≤ vg g n h :=
    Finset.le_sup (f := fun d => (vterm g h n d).toNat) (Nat.mem_divisors.2 ⟨hd, hn.ne'⟩)
  omega

/-- A union of cosets of `H` has size a multiple of `|H|`. -/
theorem ncard_add_subgroup {G : Type*} [AddCommGroup G] (A : Set G) (H : AddSubgroup G) :
    ∃ t : ℕ, (A + (H : Set G)).ncard = t * Nat.card H := by
  have h : A + (H : Set G) = (QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' (QuotientAddGroup.mk '' A) := by
    ext x
    simp only [Set.mem_add, Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, h, hh, rfl⟩
      exact ⟨a, ha, by rw [QuotientAddGroup.eq]; simpa using hh⟩
    · rintro ⟨a, ha, h⟩
      rw [QuotientAddGroup.eq] at h
      exact ⟨a, ha, _, h, by abel⟩
  refine ⟨Nat.card (QuotientAddGroup.mk '' A : Set (G ⧸ H)), ?_⟩
  rw [h, ← Nat.card_coe_set_eq, Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H _),
    Nat.card_prod, mul_comm]

/-- A symmetric set without `0` in `Z_n`, `n` odd, has even size. -/
theorem even_card_of_symm {n : ℕ} (hn : Odd n) (S : Finset (ZMod n)) (h0 : (0 : ZMod n) ∉ S)
    (hS : ∀ x ∈ S, -x ∈ S) : Even S.card := by
  have h : ∑ _x ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => -x) (fun _ _ => by decide) ?_ (fun x hx => hS x hx)
      (fun x _ => neg_neg x)
    intro x hx _ h
    have h2 : (2 : ZMod n) * x = 0 := by linear_combination -h
    have hu : IsUnit ((2 : ℕ) : ZMod n) :=
      (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hn)
    have := (hu.mul_right_eq_zero).1 (by exact_mod_cast h2)
    exact h0 (this ▸ hx)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
  exact even_iff_two_dvd.2 h

/-- The residues of `Z_n` that lie in `[lo,hi)` modulo `d`. -/
def pull (n d lo hi : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun x => lo ≤ x.val % d ∧ x.val % d < hi

theorem card_pull (n d lo hi : ℕ) [NeZero n] (hd : d ∣ n) (hhi : hi ≤ d) :
    (hi - lo) * (n / d) ≤ (pull n d lo hi).card := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨e, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hdpos]
  have hlt : ∀ r q, r < d → q < e → r + d * q < d * e := by
    intro r q hr hq
    calc r + d * q < d + d * q := by omega
      _ = d * (q + 1) := by ring
      _ ≤ d * e := Nat.mul_le_mul_left _ hq
  have hprod : (hi - lo) * e = (Finset.Ico lo hi ×ˢ Finset.range e).card := by
    rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
  rw [hprod]
  refine Finset.card_le_card_of_injOn (fun p => ((p.1 + d * p.2 : ℕ) : ZMod (d * e))) ?_ ?_
  · rintro ⟨r, q⟩ h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
      Finset.mem_range] at h
    have hr : r < d := by omega
    rw [Finset.mem_coe, pull, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only
    rw [ZMod.val_natCast_of_lt (hlt r q hr h.2), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    exact h.1
  · rintro ⟨r, q⟩ h ⟨r', q'⟩ h' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Ico,
      Finset.mem_range] at h h'
    have hr : r < d := by omega
    have hr' : r' < d := by omega
    have := congrArg ZMod.val heq
    simp only at this
    rw [ZMod.val_natCast_of_lt (hlt r q hr h.2), ZMod.val_natCast_of_lt (hlt r' q' hr' h'.2)] at this
    have h1 := congrArg (· % d) this
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h1
    subst h1
    have h2 : q = q' := Nat.eq_of_mul_eq_mul_left hdpos (by omega)
    rw [h2]

/-- `A` is `[0,s]`-sum-free: `kA ∩ lA = ∅` for `0 ≤ l < k ≤ s`; here `kA = k • A` is the `k`-fold
sumset (book, G.1.2, p. 345). -/
def SumFree {G : Type*} [AddCommGroup G] [DecidableEq G] (s : ℕ) (A : Finset G) : Prop :=
  ∀ l k : ℕ, l < k → k ≤ s → Disjoint (k • A) (l • A)

/-- `μ(G,[0,s])`: the largest size of a `[0,s]`-sum-free subset. -/
noncomputable def mu (G : Type*) [AddCommGroup G] [DecidableEq G] (s : ℕ) : ℕ :=
  sSup {c | ∃ A : Finset G, SumFree s A ∧ c = A.card}

/-- For `s = 2`: `{0}`, `A`, `2A` are pairwise disjoint. -/
theorem sumFree_two {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    SumFree 2 A ↔ (0 : G) ∉ A ∧ (∀ a ∈ A, ∀ b ∈ A, a + b ≠ 0) ∧
      ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A := by
  constructor
  · intro h
    have h1 := h 0 1 (by norm_num) (by norm_num)
    have h2 := h 0 2 (by norm_num) (by norm_num)
    have h3 := h 1 2 (by norm_num) (by norm_num)
    rw [zero_nsmul, one_nsmul] at h1
    rw [zero_nsmul, two_nsmul] at h2
    rw [one_nsmul, two_nsmul] at h3
    refine ⟨fun h0 => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
    · exact Finset.disjoint_left.1 h1 h0 (by simp)
    · exact Finset.disjoint_left.1 h2 (Finset.add_mem_add ha hb) (by simp [hab])
    · exact Finset.disjoint_left.1 h3 (Finset.add_mem_add ha hb) hab
  · rintro ⟨h1, h2, h3⟩ l k hlk hk
    rw [Finset.disjoint_left]
    interval_cases k <;> interval_cases l
    · intro x hx hx'
      rw [one_nsmul] at hx; rw [zero_nsmul, Finset.mem_zero] at hx'
      exact h1 (hx' ▸ hx)
    · intro x hx hx'
      rw [two_nsmul, Finset.mem_add] at hx; rw [zero_nsmul, Finset.mem_zero] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact h2 a ha b hb hx'
    · intro x hx hx'
      rw [two_nsmul, Finset.mem_add] at hx; rw [one_nsmul] at hx'
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact h3 a ha b hb hx'

/-- Lower bound (Corollary G.54 of the book), no hypothesis needed. -/
theorem lower (n : ℕ) [NeZero n] : vg 2 n 4 ≤ mu (ZMod n) 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine Finset.sup_le fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hval : ∀ x : ZMod n, ((x.val : ℕ) : ZMod n) = x := fun x => ZMod.natCast_zmod_val x
  -- congruence transfer
  have tr : ∀ a b c : ZMod n, a + b = c → (a.val % d + b.val % d) % d = c.val % d := by
    intro a b c h
    have : (a.val + b.val) % n = c.val := by rw [← h, ZMod.val_add]
    rw [← this, Nat.mod_mod_of_dvd _ hdn, ← Nat.add_mod]
  have h0 : (0 : ZMod n).val % d = 0 := by simp
  have hfree : SumFree 2 (pull n d ((d + 1) / 4) (2 * ((d + 1) / 4))) := by
    rw [sumFree_two]
    simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
    · rw [h0] at h; omega
    · have := tr a b 0 hab
      rw [h0, Nat.mod_eq_of_lt (by omega)] at this; omega
    · have := tr a b _ rfl
      rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hcard := card_pull n d ((d + 1) / 4) (2 * ((d + 1) / 4)) hdn (by omega)
  have hle : (pull n d ((d + 1) / 4) (2 * ((d + 1) / 4))).card ≤ mu (ZMod n) 2 :=
    le_csSup ⟨n, by rintro c ⟨A, -, rfl⟩; simpa [ZMod.card] using Finset.card_le_univ A⟩
      ⟨_, hfree, rfl⟩
  refine le_trans ?_ (hcard.trans hle)
  rw [show 2 * ((d + 1) / 4) - (d + 1) / 4 = (d + 1) / 4 by omega, Int.toNat_le, vterm]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases Nat.even_or_odd d with h | h
  · rw [Nat.gcd_eq_right h.two_dvd]; push_cast; omega
  · rw [(Nat.coprime_two_right.2 h : Nat.gcd d 2 = 1)]; push_cast
    have := Nat.odd_iff.1 h; omega

theorem upper_set (n : ℕ) [NeZero n] (K : Kneser (ZMod n)) (A : Finset (ZMod n))
    (hA : SumFree 2 A) : A.card ≤ vg 2 n 4 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [sumFree_two] at hA
  obtain ⟨h0, h2, h3⟩ := hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨H, hH, hcard⟩ := K A (-A) hne hne.neg
  let S : Finset (ZMod n) := A ∪ -A
  have hS : S.card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_neg, two_mul]
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_neg'] at hx'
    exact h2 x hx _ hx' (by abel)
  have hU : (S : Set (ZMod n)) + (H : Set (ZMod n)) =
      ((A : Set (ZMod n)) + (H : Set (ZMod n))) ∪ (((-A : Finset (ZMod n)) : Set (ZMod n)) + (H : Set (ZMod n))) := by
    simp only [S]; rw [Finset.coe_union, Set.union_add]
  have hneg : (((-A : Finset (ZMod n)) : Set (ZMod n)) + (H : Set (ZMod n))).ncard =
      ((A : Set (ZMod n)) + (H : Set (ZMod n))).ncard := by
    rw [← Set.ncard_neg ((A : Set (ZMod n)) + (H : Set (ZMod n)))]
    congr 1
    rw [neg_add]; simp
  obtain ⟨u, hu⟩ := ncard_add_subgroup (A : Set (ZMod n)) H
  obtain ⟨t, ht⟩ := ncard_add_subgroup (S : Set (ZMod n)) H
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have htu : t ≤ 2 * u := by
    have := Set.ncard_union_le ((A : Set (ZMod n)) + (H : Set (ZMod n))) (((-A : Finset (ZMod n)) : Set (ZMod n)) + (H : Set (ZMod n)))
    rw [← hU, ht, hneg, hu] at this
    exact Nat.le_of_mul_le_mul_right (by linarith) hHpos
  -- `A - A` misses `S + H`
  have hdisj : Disjoint ((A : Set (ZMod n)) + ((-A : Finset (ZMod n)) : Set (ZMod n)))
      ((S : Set (ZMod n)) + (H : Set (ZMod n))) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨s, hs, k, hk, rfl⟩
    have hs' : s ∈ (A : Set (ZMod n)) + ((-A : Finset (ZMod n)) : Set (ZMod n)) := by
      rw [← hH]
      exact ⟨_, hx, -k, H.neg_mem hk, by simp⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hs'
    rw [Finset.mem_coe, Finset.mem_neg'] at hb
    rw [Finset.mem_coe] at ha
    simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_neg'] at hs
    rcases hs with hs | hs
    · exact h3 _ hs _ hb (by simpa using ha)
    · exact h3 _ hs _ ha (by simpa using hb)
  have hdn : Nat.card H ∣ n := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at this
  obtain ⟨d, hd⟩ := hdn
  have htot : ((A : Set (ZMod n)) + ((-A : Finset (ZMod n)) : Set (ZMod n))).ncard +
      t * Nat.card H ≤ d * Nat.card H := by
    rw [← ht, ← Set.ncard_union_eq hdisj, mul_comm d, ← hd]
    have := Set.ncard_le_ncard (Set.subset_univ
      ((A : Set (ZMod n)) + ((-A : Finset (ZMod n)) : Set (ZMod n)) ∪ (S + (H : Set (ZMod n)))))
    rwa [Set.ncard_univ, Nat.card_zmod] at this
  rw [hneg, hu] at hcard
  have h1 : 2 * u + t ≤ d + 1 :=
    Nat.le_of_mul_le_mul_right (by linarith) hHpos
  have hSle : 2 * A.card ≤ t * Nat.card H := by
    rw [← hS, ← ht, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun x hx => ⟨x, hx, 0, H.zero_mem, add_zero x⟩
  rcases Nat.even_or_odd' t with ⟨r, hr | hr⟩
  · have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · omega
      · exact h
    refine le_vg hn (d := d) ⟨Nat.card H, hd.trans (mul_comm _ _)⟩ ?_
    have hnd : n / d = Nat.card H := by
      exact Nat.div_eq_of_eq_mul_left hdpos hd
    rw [vterm, hnd]
    have hAr : A.card ≤ r * Nat.card H := by rw [hr] at hSle; linarith
    have h4 : 4 * r ≤ d + 1 := by omega
    have hAr' : (A.card : ℤ) ≤ (r : ℤ) * (Nat.card H : ℤ) := by exact_mod_cast hAr
    refine hAr'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rcases Nat.even_or_odd d with h | h
    · rw [Nat.gcd_eq_right h.two_dvd]; push_cast; omega
    · rw [(Nat.coprime_two_right.2 h : Nat.gcd d 2 = 1)]; push_cast
      have := Nat.odd_iff.1 h; omega
  · have h4 : 4 * A.card ≤ n := by
      have : 2 * t ≤ d := by omega
      have := Nat.mul_le_mul_right (Nat.card H) this
      linarith
    rcases Nat.even_or_odd n with h | h
    · refine le_vg hn (dvd_refl n) ?_
      rw [vterm, Nat.gcd_eq_right h.two_dvd, Nat.div_self hn]; push_cast; omega
    · exfalso
      have he := even_card_of_symm h ((S : Set (ZMod n)) + (H : Set (ZMod n))).toFinset
        (by
          rw [Set.mem_toFinset]
          intro h'
          refine Set.disjoint_left.1 hdisj ?_ h'
          obtain ⟨a, ha⟩ := hne
          exact ⟨a, ha, -a, by simpa using ha, by simp⟩)
        (by
          intro x hx
          rw [Set.mem_toFinset] at hx ⊢
          obtain ⟨s, hs, k, hk, rfl⟩ := hx
          refine ⟨-s, ?_, -k, H.neg_mem hk, by simp [add_comm]⟩
          simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_neg', neg_neg] at hs ⊢
          exact hs.symm)
      rw [← Set.ncard_eq_toFinset_card', ht, hr] at he
      have hHo : Odd (Nat.card H) := Odd.of_dvd_nat h ⟨d, hd⟩
      exact (Nat.not_even_iff_odd.2 (Odd.mul ⟨r, rfl⟩ hHo)) he

/-- Conjecture G.55, conditional on Kneser's theorem for `Z_n`. -/
theorem G55_of_kneser (n : ℕ) (hn : 0 < n) (K : Kneser (ZMod n)) :
    mu (ZMod n) 2 = vg 2 n 4 := by
  have : NeZero n := ⟨hn.ne'⟩
  apply le_antisymm _ (lower n)
  refine csSup_le ⟨0, ∅, ?_, by simp⟩ ?_
  · rw [sumFree_two]; simp
  · rintro c ⟨A, hA, rfl⟩
    exact upper_set n K A hA

/-- **Conjecture G.55** (p. 348): `μ(Z_n,[0,2]) = v_2(n,4)` for every positive integer `n`. -/
theorem conjecture_G55 (n : ℕ) (hn : 0 < n) : mu (ZMod n) 2 = vg 2 n 4 := by
  have : NeZero n := ⟨hn.ne'⟩
  exact G55_of_kneser n hn (kneser _)

end G55

#print axioms G55.kneser
#print axioms G55.conjecture_G55
