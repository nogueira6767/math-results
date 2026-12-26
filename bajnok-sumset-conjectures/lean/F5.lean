import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Conjecture F.5 of Bajnok's book holds

Source: B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, arXiv:1705.07444v2,
Section F (Conjecture F.5, printed page 268). For positive integers `n, h`, the largest size of a
set `A ⊆ Z_n` with `0 ∉ hA` is
`v_h(n,h) = max { (⌊(d-1-gcd(d,h))/h⌋+1)·n/d : d ∣ n }` (`v_g(n,h)` is defined on p. 84).

COVERS: `conjecture_F5` and `conjecture_F5_isGreatest`, the full conjecture for all `n, h ≥ 1`,
both bounds, with no hypothesis. Kneser's theorem is proved here (`kneser`, as in `Kneser.lean`).

METHOD. As in the paper: Kneser's theorem and "atoms" (sets `X` with `|X+B|-|X|` minimal, a method of
Hamidoune, arXiv:1011.1797), then `holes`, `holesF`, `pair_one`, `pair_two`, `three`. No preprint is
used or assumed.

DOES NOT COVER: the description of the extremal sets, or non-cyclic groups.
-/

section
open Finset
open scoped Pointwise

namespace F5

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

end F5
end

section
open Finset
open scoped Pointwise
namespace F5
open Classical in
/-- `kf B k` is `kB`, the set of sums of `k` elements of `B`, repetitions allowed. -/
noncomputable def hf {G : Type*} [AddCommMonoid G] (B : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => hf B k + B

section basic
variable {G : Type*} [AddCommMonoid G] {B : Finset G}

theorem hf_zero : hf B 0 = {0} := rfl

theorem mem_hf_succ {k : ℕ} {x : G} : x ∈ hf B (k + 1) ↔ ∃ u ∈ hf B k, ∃ b ∈ B, u + b = x := by
  classical
  rw [hf, Finset.mem_add]

theorem hf_add {j k : ℕ} {x y : G} (hx : x ∈ hf B j) (hy : y ∈ hf B k) : x + y ∈ hf B (j + k) := by
  induction k generalizing y with
  | zero => rw [hf_zero, Finset.mem_singleton] at hy; simpa [hy] using hx
  | succ k ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hy
    rw [← add_assoc]; exact mem_hf_succ.2 ⟨_, ih hu, b, hb, add_assoc _ _ _⟩

theorem hf_one {x : G} (hx : x ∈ B) : x ∈ hf B 1 :=
  mem_hf_succ.2 ⟨0, by simp [hf_zero], x, hx, zero_add x⟩

theorem hf_const {x : G} (hx : x ∈ B) (k : ℕ) : k • x ∈ hf B k := by
  induction k with
  | zero => simp [hf_zero]
  | succ k ih => rw [succ_nsmul]; exact mem_hf_succ.2 ⟨_, ih, x, hx, rfl⟩

theorem hf_mono {C : Finset G} (h : B ⊆ C) (k : ℕ) : hf B k ⊆ hf C k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    intro x hx
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hx
    exact mem_hf_succ.2 ⟨u, ih hu, b, h hb, rfl⟩

theorem hf_nonempty (h : B.Nonempty) (k : ℕ) : (hf B k).Nonempty :=
  h.elim fun _ hx => ⟨_, hf_const hx k⟩

/-- Sums map to sums. -/
theorem hf_map {K : Type*} [AddCommMonoid K] {C : Finset K} (φ : G →+ K) (h : ∀ x ∈ B, φ x ∈ C)
    {k : ℕ} {x : G} (hx : x ∈ hf B k) : φ x ∈ hf C k := by
  induction k generalizing x with
  | zero => rw [hf_zero, Finset.mem_singleton] at hx; simp [hx, hf_zero]
  | succ k ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hx
    rw [map_add]; exact mem_hf_succ.2 ⟨_, ih hu, _, h b hb, rfl⟩

/-- Sums lift to sums. -/
theorem hf_lift {K : Type*} [AddCommMonoid K] {C : Finset K} (φ : G →+ K)
    (h : ∀ y ∈ C, ∃ x ∈ B, φ x = y) {k : ℕ} {y : K} (hy : y ∈ hf C k) :
    ∃ x ∈ hf B k, φ x = y := by
  induction k generalizing y with
  | zero => rw [hf_zero, Finset.mem_singleton] at hy; exact ⟨0, by simp [hf_zero], by simp [hy]⟩
  | succ k ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hy
    obtain ⟨x, hx, rfl⟩ := ih hu
    obtain ⟨x', hx', rfl⟩ := h b hb
    exact ⟨x + x', mem_hf_succ.2 ⟨x, hx, x', hx', rfl⟩, map_add _ _ _⟩

/-- Either all summands lie in `C`, or one summand outside `C` can be split off. -/
theorem hf_split (C : Finset G) {k : ℕ} {x : G} (hx : x ∈ hf B k) :
    x ∈ hf C k ∨ ∃ j, k = j + 1 ∧ ∃ u ∈ hf B j, ∃ b ∈ B, b ∉ C ∧ u + b = x := by
  induction k generalizing x with
  | zero => left; exact hx
  | succ k ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hx
    by_cases hbC : b ∈ C
    · rcases ih hu with h | ⟨j, rfl, v, hv, b', hb', hn, rfl⟩
      · left; exact mem_hf_succ.2 ⟨u, h, b, hbC, rfl⟩
      · right; exact ⟨j + 1, rfl, v + b, mem_hf_succ.2 ⟨v, hv, b, hb, rfl⟩, b', hb', hn,
          add_right_comm _ _ _⟩
    · right; exact ⟨k, rfl, u, hu, b, hb, hbC, rfl⟩

theorem hf_singleton {a x : G} {k : ℕ} (hx : x ∈ hf {a} k) : x = k • a := by
  induction k generalizing x with
  | zero => simpa [hf_zero] using hx
  | succ k ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hx
    rw [ih hu, Finset.mem_singleton.1 hb, succ_nsmul]

end basic

section grp
variable {G : Type*} [AddCommGroup G]

/-- Translation: `k(c + B) = kc + kB`. -/
theorem hf_translate {B C : Finset G} {c : G} (h : ∀ x ∈ C, x + c ∈ B) {k : ℕ} {x : G}
    (hx : x ∈ hf C k) : x + k • c ∈ hf B k := by
  induction k generalizing x with
  | zero => simpa [hf_zero] using hx
  | succ k ih =>
    obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hx
    exact mem_hf_succ.2 ⟨_, ih hu, _, h b hb, by rw [succ_nsmul]; abel⟩

/-- `S` is aperiodic: only `0` stabilises it. -/
def Aper (S : Finset G) : Prop := ∀ x : G, (∀ s ∈ S, s + x ∈ S) → x = 0

theorem Aper.add_left {S T : Finset G} [DecidableEq G] (h : Aper (S + T)) : Aper S := by
  intro x hx
  refine h x fun s hs => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hs
  rw [add_right_comm]; exact Finset.add_mem_add (hx a ha) hb

variable [Fintype G]

theorem aper_step [DecidableEq G] {S T : Finset G} (hS : S.Nonempty) (hT : T.Nonempty)
    (h : Aper (S + T)) : S.card + T.card ≤ (S + T).card + 1 := by
  obtain ⟨H, h1, h2⟩ := W_add S T hS hT
  have : fs H ⊆ {0} := fun x hx =>
    Finset.mem_singleton.2 (h x fun s hs => h1 s hs x (mem_fs.1 hx))
  have := Finset.card_le_card this
  rw [Finset.card_singleton] at this
  omega

/-- Kneser's bound for an aperiodic `kB`. -/
theorem aper_card {B : Finset G} (hB : B.Nonempty) (k : ℕ) (h : Aper (hf B k)) :
    k * (B.card - 1) + 1 ≤ (hf B k).card := by
  classical
  have hpos := hB.card_pos
  induction k with
  | zero => simp [hf_zero]
  | succ k ih =>
    have h' : Aper (hf B k + B) := h
    have h1 := ih h'.add_left
    have h2 := aper_step (hf_nonempty hB k) hB h'
    have h3 : (hf B (k + 1)).card = (hf B k + B).card := rfl
    rw [h3, Nat.succ_mul]; omega

/-- If `u + v = c` has only one solution, Kneser's bound holds as if `S + T` were aperiodic
(Lemma `unique` of the paper). -/
theorem unique_card [DecidableEq G] {S T : Finset G} {s t : G} (hs : s ∈ S) (ht : t ∈ T)
    (h : ∀ u ∈ S, ∀ v ∈ T, u + v = s + t → v = t) : S.card + T.card ≤ (S + T).card + 1 := by
  obtain ⟨H, h1, h2⟩ := kneser G S T ⟨s, hs⟩ ⟨t, ht⟩
  have hco : ((fs H : Finset G) : Set G) = (H : Set G) := by ext x; simp [mem_fs]
  rw [← hco, ← Finset.coe_add, ← Finset.coe_add, ← Finset.coe_add, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Set.ncard_coe_finset, ← card_fs] at h2
  -- translates of `H` meet `S` and `T` in at most `|H| + 1` points in total
  let P := (fs H).filter fun k => s + k ∈ S
  let R := (fs H).filter fun k => t - k ∈ T
  have hPR : P ∩ R ⊆ {0} := by
    intro k hk
    simp only [P, R, Finset.mem_inter, Finset.mem_filter] at hk
    have := h _ hk.1.2 _ hk.2.2 (by abel)
    rw [Finset.mem_singleton]; simpa using this
  have hc1 := Finset.card_union_add_card_inter P R
  have hc2 : (P ∪ R).card ≤ (fs H).card := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hc3 := Finset.card_le_card hPR
  rw [Finset.card_singleton] at hc3
  have hP : S.card + ((fs H).filter fun k => ¬ s + k ∈ S).card ≤ (S + fs H).card := by
    rw [← Finset.card_image_of_injective ((fs H).filter fun k => ¬ s + k ∈ S) (add_right_injective s), ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · intro x hx
        simpa using Finset.add_mem_add hx (mem_fs.2 H.zero_mem)
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.add_mem_add hs (Finset.mem_filter.1 hk).1
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx'
      exact (Finset.mem_filter.1 hk).2 hx
  have hR : T.card + ((fs H).filter fun k => ¬ t - k ∈ T).card ≤ (T + fs H).card := by
    rw [← Finset.card_image_of_injective ((fs H).filter fun k => ¬ t - k ∈ T) (sub_right_injective (b := t)),
      ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · intro x hx
        simpa using Finset.add_mem_add hx (mem_fs.2 H.zero_mem)
      · intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        simp only [sub_eq_add_neg]
        exact Finset.add_mem_add ht (mem_fs.2 (H.neg_mem (mem_fs.1 (Finset.mem_filter.1 hk).1)))
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx'
      exact (Finset.mem_filter.1 hk).2 hx
  have e1 := Finset.card_filter_add_card_filter_not (s := fs H) fun k => s + k ∈ S
  have e2 := Finset.card_filter_add_card_filter_not (s := fs H) fun k => t - k ∈ T
  change P.card + _ = _ at e1
  change R.card + _ = _ at e2
  omega

/-- Two sets in cosets of `H` with more than `|H|` elements in total fill the sum of the cosets. -/
theorem fill [DecidableEq G] {H : AddSubgroup G} {S T : Finset G} {s t u : G}
    (hS : ∀ x ∈ S, x - s ∈ H) (hT : ∀ x ∈ T, x - t ∈ H) (hc : (fs H).card + 1 ≤ S.card + T.card)
    (hu : u - s - t ∈ H) : ∃ x ∈ S, ∃ y ∈ T, x + y = u := by
  by_contra hcon
  push Not at hcon
  have hd : Disjoint (S.image fun x => x - s) (T.image fun y => u - s - y) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hz'
    refine hcon x hx y hy ?_
    have e' : u - s - y = x - s := e
    have : u - s - y + s + y = x - s + s + y := by rw [e']
    rw [sub_add_cancel] at this
    rw [← this]; abel
  have := Finset.card_le_card (s := (S.image fun x => x - s) ∪ (T.image fun y => u - s - y))
    (t := fs H) (by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact mem_fs.2 (hS x hx)
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        rw [mem_fs]
        have := H.sub_mem hu (hT y hy)
        convert this using 1; abel)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ sub_left_injective,
    Finset.card_image_of_injective _ (sub_right_injective (b := u - s))] at this
  omega

end grp
end F5
end

section
open Finset
open scoped Pointwise
namespace F5

/-- `⌊(c-1-gcd(c,h))/h⌋ + 1`, written in `ℕ`. -/
def Q (h c : ℕ) : ℕ := (c + h - 1 - Nat.gcd c h) / h

/-- The bound for sets of size `b` in a group of order `d`: `b ≤ d·max_{c ∣ d} Q(c)/c`. -/
def Good (h d b : ℕ) : Prop := ∃ c, c ∣ d ∧ b * c ≤ Q h c * d

/-- The upper bound for all cyclic groups of order `d`. -/
def Claim (h d : ℕ) : Prop := ∀ (G : Type) [AddCommGroup G] [Fintype G] [IsAddCyclic G]
  (B : Finset G), Fintype.card G = d → (0 : G) ∉ hf B h → Good h d B.card

theorem Good.lift {h D f b β : ℕ} (hb : b ≤ β * f) (hg : Good h D β) : Good h (D * f) b := by
  obtain ⟨c, hc, h1⟩ := hg
  refine ⟨c, hc.mul_right f, ?_⟩
  calc b * c ≤ β * f * c := Nat.mul_le_mul_right _ hb
    _ = β * c * f := by ring
    _ ≤ Q h c * D * f := Nat.mul_le_mul_right _ h1
    _ = _ := by ring

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem card_quot (H : AddSubgroup G) [Fintype (G ⧸ H)] :
    Fintype.card (G ⧸ H) * (fs H).card = Fintype.card G := by
  rw [card_fs, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm

omit [Fintype G] in
theorem mk_eq {H : AddSubgroup G} {x y : G} :
    QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y ↔ x - y ∈ H := by
  rw [← sub_eq_zero, ← map_sub, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

open Classical in
theorem card_fib_le (H : AddSubgroup G) (B : Finset G) (γ : G ⧸ H) :
    (B.filter fun x => QuotientAddGroup.mk' H x = γ).card ≤ (fs H).card := by
  rcases (B.filter fun x => QuotientAddGroup.mk' H x = γ).eq_empty_or_nonempty with h | ⟨a, ha⟩
  · rw [h]; simp
  · refine Finset.card_le_card_of_injOn (fun x => x - a) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_filter] at ha
      exact mem_fs.2 (mk_eq.1 (hx.2.trans ha.2.symm))
    · intro x _ y _ e; exact sub_left_injective e

open Classical in
theorem card_add_fs (H : AddSubgroup G) (B : Finset G) :
    (B + fs H).card = (B.image (QuotientAddGroup.mk' H)).card * (fs H).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := QuotientAddGroup.mk' H)
    (t := B.image (QuotientAddGroup.mk' H)), Finset.sum_const_nat]
  · intro γ hγ
    refine le_antisymm (card_fib_le H _ γ) ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hγ
    refine Finset.card_le_card_of_injOn (fun x => a + x) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.add_mem_add ha hx, mk_eq.2 (by simpa using mem_fs.1 hx)⟩
    · intro x _ y _ e; exact add_right_injective a e
  · intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.1 hx
    exact Finset.mem_image.2 ⟨a, ha, (mk_eq.2 (by simpa using mem_fs.1 hy)).symm⟩

open Classical in
/-- One fibre is large if there are few holes. -/
theorem fib_one (H : AddSubgroup G) (B : Finset G) {γ : G ⧸ H}
    (hγ : γ ∈ B.image (QuotientAddGroup.mk' H)) :
    B.card ≤ ((B.image (QuotientAddGroup.mk' H)).card - 1) * (fs H).card +
      (B.filter fun x => QuotientAddGroup.mk' H x = γ).card := by
  rw [Finset.card_eq_sum_card_image (QuotientAddGroup.mk' H) B, ← Finset.sum_erase_add _ _ hγ,
    ← Finset.card_erase_of_mem hγ]
  exact Nat.add_le_add_right (Finset.sum_le_card_nsmul _ _ _ fun x _ => card_fib_le H B x) _

open Classical in
theorem fib_two (H : AddSubgroup G) (B : Finset G) {γ γ' : G ⧸ H}
    (hγ : γ ∈ B.image (QuotientAddGroup.mk' H)) (hγ' : γ' ∈ B.image (QuotientAddGroup.mk' H))
    (hne : γ' ≠ γ) :
    B.card ≤ ((B.image (QuotientAddGroup.mk' H)).card - 2) * (fs H).card +
      (B.filter fun x => QuotientAddGroup.mk' H x = γ').card +
      (B.filter fun x => QuotientAddGroup.mk' H x = γ).card := by
  have h1 := Finset.mem_erase.2 ⟨hne, hγ'⟩
  rw [Finset.card_eq_sum_card_image (QuotientAddGroup.mk' H) B, ← Finset.sum_erase_add _ _ hγ,
    ← Finset.sum_erase_add _ _ h1]
  have h2 := Finset.card_erase_of_mem h1
  rw [Finset.card_erase_of_mem hγ] at h2
  have h3 : (B.image (QuotientAddGroup.mk' H)).card - 2 =
    (((B.image (QuotientAddGroup.mk' H)).erase γ).erase γ').card := by omega
  rw [h3]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Finset.sum_le_card_nsmul _ _ _ fun x _ => card_fib_le H B x) _) _

theorem Q_mul {h c e : ℕ} (hh : 0 < h) (hc : 0 < c) : Q h ((h * e + 1) * c) = Q h c + e * c := by
  have hg : Nat.gcd ((h * e + 1) * c) h = Nat.gcd c h := by
    have : (h * e + 1) * c = c + h * (e * c) := by ring
    rw [this, Nat.gcd_add_mul_left_left]
  have := Nat.gcd_le_left h hc
  rw [Q, Q, hg, ← Nat.add_mul_div_left _ _ hh]
  congr 1
  have : (h * e + 1) * c = c + h * (e * c) := by ring
  omega
end

open Classical in
/-- **Few holes.** If `B` misses at most `|H|-1` elements of `B + H`, the bound holds. -/
theorem holes {k d : ℕ} (IH : ∀ d' < d, Claim (k + 2) d') {G : Type} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] {B : Finset G} (hd : Fintype.card G = d) (h0 : (0 : G) ∉ hf B (k + 2))
    (hap : Aper (hf B (k + 2))) (hb : 1 ≤ B.card)
    (hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d) (H : AddSubgroup G) (hbot : H ≠ ⊥)
    (htop : H ≠ ⊤) (hol : (B + fs H).card + 1 ≤ B.card + (fs H).card) : Good (k + 2) d B.card := by
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcyc : IsAddCyclic (G ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  set φ := QuotientAddGroup.mk' H with hφ
  set E := B.image φ with hE
  set f := (fs H).card with hf_def
  set D := Fintype.card (G ⧸ H) with hD
  have hDf : D * f = d := hd ▸ card_quot H
  have hfpos : 0 < f := Finset.card_pos.2 ⟨0, mem_fs.2 H.zero_mem⟩
  have hf1 : 1 < f := by
    rw [hf_def, card_fs]
    rcases Nat.lt_or_ge 1 (Nat.card H) with h | h
    · exact h
    · exact absurd (AddSubgroup.eq_bot_of_card_le H h) hbot
  have hD1 : 1 < D := by
    by_contra h
    have : D = 1 := by have : 0 < D := Fintype.card_pos; omega
    refine htop (AddSubgroup.eq_top_of_card_eq H ?_)
    rw [← card_fs, Nat.card_eq_fintype_card, hd, ← hDf, this, one_mul]
  have hdpos : 0 < d := by rw [← hDf]; positivity
  have hDd : D < d := by rw [← hDf]; nlinarith
  have hfd : f < d := by rw [← hDf]; nlinarith
  rw [card_add_fs] at hol
  change E.card * f + 1 ≤ B.card + f at hol
  have hβ : 1 ≤ E.card := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hb
    exact Finset.card_pos.2 ⟨φ x, Finset.mem_image_of_mem _ hx⟩
  obtain ⟨e, he⟩ : ∃ e, E.card = e + 1 := ⟨E.card - 1, by omega⟩
  have liftE : ∀ y ∈ E, ∃ x ∈ B, φ x = y := fun y hy => Finset.mem_image.1 hy
  have mapE : ∀ x ∈ B, φ x ∈ E := fun x hx => Finset.mem_image_of_mem _ hx
  let F : G ⧸ H → Finset G := fun γ => B.filter fun x => φ x = γ
  have memF : ∀ γ x, x ∈ F γ ↔ x ∈ B ∧ φ x = γ := fun γ x => Finset.mem_filter
  have two : ∀ γ ∈ E, ∀ γ' ∈ E, γ' ≠ γ → f + 1 ≤ (F γ').card + (F γ).card := by
    intro γ hγ γ' hγ' hne
    have h1 : B.card ≤ (E.card - 2) * f + (F γ').card + (F γ).card := fib_two H B hγ hγ' hne
    have : 1 < E.card := Finset.one_lt_card.2 ⟨γ, hγ, γ', hγ', hne.symm⟩
    obtain ⟨m, hm⟩ : ∃ m, E.card = m + 2 := ⟨E.card - 2, by omega⟩
    rw [hm] at h1 hol
    simp only [Nat.add_sub_cancel] at h1
    nlinarith
  have one : ∀ γ ∈ E, B.card ≤ e * f + (F γ).card := by
    intro γ hγ
    have h1 : B.card ≤ (E.card - 1) * f + (F γ).card := fib_one H B hγ
    rwa [he, Nat.add_sub_cancel] at h1
  -- two summands from large fibres fill a coset
  have fill2 : ∀ γ γ', f + 1 ≤ (F γ).card + (F γ').card → ∀ u, φ u = γ + γ' →
      ∃ x ∈ B, ∃ y ∈ B, φ x = γ ∧ φ y = γ' ∧ x + y = u := by
    intro γ γ' hc u hu
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk'_surjective H γ
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective H γ'
    obtain ⟨x, hx, y, hy, e⟩ := fill (H := H) (S := F γ) (T := F γ') (s := s) (t := t) (u := u)
      (fun x hx => mk_eq.1 (((memF _ _).1 hx).2.trans hs.symm))
      (fun x hx => mk_eq.1 (((memF _ _).1 hx).2.trans ht.symm)) hc
      (by rw [sub_sub]; exact mk_eq.1 (by rw [map_add, hs, ht]; exact hu))
    exact ⟨x, ((memF _ _).1 hx).1, y, ((memF _ _).1 hy).1, ((memF _ _).1 hx).2,
      ((memF _ _).1 hy).2, e⟩
  have noF : ∀ γ γ', f + 1 ≤ (F γ).card + (F γ').card → ∀ w ∈ hf E k, w + γ + γ' = 0 → False := by
    intro γ γ' hc w hw h
    obtain ⟨v, hv, rfl⟩ := hf_lift φ liftE hw
    obtain ⟨x, hx, y, hy, -, -, e⟩ := fill2 γ γ' hc (-v) (by
      rw [map_neg, neg_eq_iff_add_eq_zero, ← add_assoc]; exact h)
    refine h0 (mem_hf_succ.2 ⟨v + x, mem_hf_succ.2 ⟨v, hv, x, hx, rfl⟩, y, hy, ?_⟩)
    rw [add_assoc, e, add_neg_cancel]
  by_cases hE0 : (0 : G ⧸ H) ∉ hf E (k + 2)
  · rw [← hDf]
    refine Good.lift ?_ (IH D hDd (G ⧸ H) E rfl hE0)
    rw [he]
    obtain ⟨γ, hγ⟩ := Finset.card_pos.1 hβ
    have := one γ hγ
    have h2 : (F γ).card ≤ f := card_fib_le H B γ
    nlinarith
  push Not at hE0
  obtain ⟨u, hu, γ, hγ, huγ⟩ := mem_hf_succ.1 hE0
  have const : ∀ u ∈ hf E (k + 1), ∀ e ∈ E, u + e = 0 → (k + 2) • e = 0 := by
    intro u hu e he h
    rcases hf_split {e} hu with h1 | ⟨j, hj, v, hv, e', he', hne, rfl⟩
    · rw [hf_singleton h1] at h
      rw [succ_nsmul]; exact h
    · obtain rfl : k = j := by omega
      rw [Finset.mem_singleton] at hne
      exact (noF e' e (two e he e' he' hne) v hv h).elim
  have hγ0 := const u hu γ hγ huγ
  have small : ∀ e ∈ E, (k + 2) • e = 0 → (F e).card + (F e).card ≤ f := by
    intro e he h
    by_contra hc
    refine noF e e (by omega) (k • e) (hf_const he k) ?_
    rw [← h, succ_nsmul, succ_nsmul]
  have uniq : ∀ u ∈ hf E (k + 1), ∀ e ∈ E, u + e = 0 → e = γ := by
    intro u hu e he h
    by_contra hne
    have h1 := small e he (const u hu e he h)
    have h2 := small γ hγ hγ0
    have h3 := two γ hγ e he hne
    omega
  have hsmall := small γ hγ hγ0
  have hEcard : ∀ j ≤ k + 2, j * e + 1 ≤ (hf E j).card := by
    intro j
    induction j with
    | zero => intro _; simp [hf_zero]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := unique_card (hf_const hγ j) hγ (fun u hu v hv h => by
        refine uniq (u + (k + 1 - j) • γ) ?_ v hv ?_
        · have := hf_add hu (hf_const hγ (k + 1 - j))
          rwa [show j + (k + 1 - j) = k + 1 by omega] at this
        · rw [add_right_comm, h, ← succ_nsmul, ← add_nsmul,
            show j + 1 + (k + 1 - j) = k + 2 by omega, hγ0])
      have h3 : (hf E (j + 1)).card = (hf E j + E).card := by rw [hf]; congr!
      rw [h3, Nat.succ_mul]; omega
  have hDge : (k + 2) * e + 1 ≤ D := (hEcard (k + 2) le_rfl).trans (Finset.card_le_univ _)
  obtain ⟨s, hs⟩ : ∃ s, D = (k + 2) * e + 1 + s := ⟨D - ((k + 2) * e + 1), by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, B.card = e * f + 1 + a := ⟨B.card - (e * f + 1), by
    rw [he] at hol; have : (e + 1) * f = e * f + f := by ring
    omega⟩
  have hfib := one γ hγ
  have key : (k + 2) * a + Nat.gcd d (k + 2) = (1 + s) * f := by
    have e1 : B.card - 1 = e * f + a := by omega
    rw [e1] at hstar
    have e2 : (k + 2) * (e * f + a) + Nat.gcd d (k + 2) = D * f := by rw [hstar, hDf]
    rw [hs] at e2
    have : ((k + 2) * e + 1 + s) * f = (k + 2) * (e * f) + (1 + s) * f := by ring
    rw [this, Nat.mul_add] at e2
    omega
  obtain ⟨x, hxB, hxγ⟩ := liftE γ hγ
  have hB0 : ∀ y ∈ hf (F γ) (k + 2), y ∈ H := by
    intro y hy
    have := hf_map (C := {γ}) φ (fun x hx => by simpa using ((memF _ _).1 hx).2) hy
    have := (hf_singleton this).trans hγ0
    rwa [← map_zero φ, mk_eq, sub_zero] at this
  have hB00 : (0 : G) ∉ hf (F γ) (k + 2) := fun h => h0 (hf_mono (Finset.filter_subset _ _) _ h)
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · -- `D ≡ 1` modulo `h`
    rw [Nat.add_zero] at hs
    have hγz : γ = 0 := by
      have h1 : D • γ = 0 := by rw [hD]; exact card_nsmul_eq_zero
      rw [hs, add_nsmul, mul_nsmul, hγ0] at h1
      simpa using h1
    have hFH : ∀ x ∈ F γ, x ∈ H := by
      intro x hx
      have := ((memF _ _).1 hx).2
      rwa [hγz, ← map_zero φ, mk_eq, sub_zero] at this
    let B' : Finset H := Finset.univ.filter fun x => (x : G) ∈ F γ
    have hB'c : B'.card = (F γ).card := by
      rw [← Finset.card_image_of_injective B' (Subtype.val_injective)]
      congr 1
      ext x
      simp only [B', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx; exact ⟨⟨x, hFH x hx⟩, hx, rfl⟩
    have hB'0 : (0 : H) ∉ hf B' (k + 2) := by
      intro h
      refine hB00 ?_
      have := hf_map (C := F γ) H.subtype (fun x hx => (Finset.mem_filter.1 hx).2) h
      simpa using this
    have hHc : Fintype.card H = f := by rw [hf_def, card_fs, Nat.card_eq_fintype_card]
    obtain ⟨c, hc, h1⟩ := IH f hfd H B' hHc hB'0
    rw [hB'c] at h1
    refine ⟨D * c, by rw [← hDf]; exact Nat.mul_dvd_mul_left _ hc, ?_⟩
    have hcpos : 0 < c := Nat.pos_of_dvd_of_pos hc hfpos
    rw [hs, Q_mul (by omega) hcpos, ← hs, ← hDf]
    calc B.card * (D * c) ≤ (e * f + (F γ).card) * (D * c) := Nat.mul_le_mul_right _ hfib
      _ = D * (e * c * f + (F γ).card * c) := by ring
      _ ≤ D * (e * c * f + Q (k + 2) c * f) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
      _ = _ := by ring
  · -- `D ≢ 1` modulo `h`: impossible
    exfalso
    have hFap : Aper (hf (F γ) (k + 2)) := by
      intro z hz
      have hzH : z ∈ H := by
        have h1 := hf_const ((memF γ x).2 ⟨hxB, hxγ⟩) (k + 2)
        have := H.sub_mem (hB0 _ (hz _ h1)) (hB0 _ h1)
        simpa using this
      refine hap z fun w hw => ?_
      rcases hf_split (F γ) hw with h1 | ⟨j, hj, v, hv, p, hp, hpF, rfl⟩
      · exact hf_mono (Finset.filter_subset _ _) _ (hz w h1)
      · obtain rfl : j = k + 1 := by omega
        obtain ⟨v, hv', q, hq, rfl⟩ := mem_hf_succ.1 hv
        have hpγ : φ p ≠ γ := fun h => hpF ((memF _ _).2 ⟨hp, h⟩)
        have hbig := two γ hγ (φ p) (mapE p hp) hpγ
        have hc : f + 1 ≤ (F (φ p)).card + (F (φ q)).card := by
          by_cases hqp : φ q = φ p
          · rw [hqp]; omega
          · exact two _ (mapE q hq) _ (mapE p hp) (Ne.symm hqp)
        obtain ⟨p', hp', q', hq', -, -, e⟩ := fill2 _ _ hc (p + q + z) (by
          rw [map_add, map_add]
          have : φ z = 0 := (QuotientAddGroup.eq_zero_iff z).2 hzH
          rw [this, add_zero])
        refine mem_hf_succ.2 ⟨v + p', mem_hf_succ.2 ⟨v, hv', p', hp', rfl⟩, q', hq', ?_⟩
        rw [add_assoc, e]; abel
    have hne : (F γ).Nonempty := ⟨x, (memF γ x).2 ⟨hxB, hxγ⟩⟩
    have h1 := aper_card hne _ hFap
    have h2 : (hf (F γ) (k + 2)).card + 1 ≤ f := by
      have : hf (F γ) (k + 2) ⊆ (fs H).erase 0 := fun y hy =>
        Finset.mem_erase.2 ⟨fun h => hB00 (h ▸ hy), mem_fs.2 (hB0 y hy)⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (mem_fs.2 H.zero_mem)] at this
      omega
    have h3 : (k + 2) * a ≤ (k + 2) * ((F γ).card - 1) := Nat.mul_le_mul_left _ (by omega)
    have hgle : Nat.gcd d (k + 2) ≤ k + 2 := Nat.gcd_le_right _ (by omega)
    have h4 : f ≤ s * f := Nat.le_mul_of_pos_left _ hspos
    have h5 : (1 + s) * f = f + s * f := by ring
    have ha0 : a = 0 := by
      by_contra ha0
      have : k + 2 ≤ (k + 2) * a := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [ha0, Nat.mul_zero, Nat.zero_add] at key
    -- `g = (1+s) f`, so `h x = 0`
    have hd1 : (1 + s) ∣ Nat.gcd D (k + 2) := by
      refine Nat.dvd_gcd ?_ ?_
      · have h6 : (1 + s) ∣ k + 2 := (Dvd.intro _ key.symm).trans (Nat.gcd_dvd_right d (k + 2))
        rw [hs, show (k + 2) * e + 1 + s = (k + 2) * e + (1 + s) by ring]
        exact dvd_add (h6.mul_right e) dvd_rfl
      · exact (Dvd.intro _ key.symm).trans (Nat.gcd_dvd_right d (k + 2))
    have hd2 : Nat.gcd D (k + 2) ∣ 1 + s := by
      have h7 : Nat.gcd D (k + 2) ∣ (k + 2) * e + (1 + s) := by
        rw [← show (k + 2) * e + 1 + s = (k + 2) * e + (1 + s) by ring, ← hs]
        exact Nat.gcd_dvd_left _ _
      exact (Nat.dvd_add_right ((Nat.gcd_dvd_right D (k + 2)).mul_right e)).1 h7
    have h8 : (1 + s) • γ = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at hγ0 ⊢
      refine (Nat.dvd_gcd ?_ hγ0).trans hd2
      rw [hD]; exact addOrderOf_dvd_card
    have h9 : (1 + s) • x ∈ H := by
      rw [← hxγ, ← map_nsmul, ← map_zero φ, mk_eq, sub_zero] at h8
      exact h8
    have h10 : f • ((1 + s) • x) = 0 := by
      have := card_nsmul_eq_zero (G := H) (x := ⟨_, h9⟩)
      have h11 := congrArg Subtype.val this
      rw [← Nat.card_eq_fintype_card, ← card_fs] at h11
      simpa using h11
    rw [← mul_nsmul, ← key, ← addOrderOf_dvd_iff_nsmul_eq_zero] at h10
    have h12 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (h10.trans (Nat.gcd_dvd_right d (k + 2)))
    exact h0 (h12 ▸ hf_const hxB (k + 2))
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false
section
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Admissible test sets for the second isoperimetric number of `S`. -/
def Test (S X : Finset G) : Prop := 2 ≤ X.card ∧ (X + S).card + 2 ≤ Fintype.card G

/-- `A` is a smallest set reaching the least possible `κ = |A+T| - |A|`. -/
structure Atom (T : Finset G) (κ : ℕ) (A : Finset G) : Prop where
  test : Test T A
  card : (A + T).card = A.card + κ
  low : ∀ X, Test T X → X.card + κ ≤ (X + T).card
  min : ∀ X, Test T X → (X + T).card = X.card + κ → A.card ≤ X.card
  two : 2 * A.card + κ ≤ Fintype.card G

theorem card_le_add {X S : Finset G} (hS : S.Nonempty) : X.card ≤ (X + S).card :=
  Finset.card_le_card_add_right hS

theorem exists_atom {S : Finset G} (hS : S.Nonempty) {c : ℕ}
    (hX : ∃ X, Test S X ∧ (X + S).card ≤ X.card + c) :
    ∃ T, (T = S ∨ T = -S) ∧ ∃ κ ≤ c, ∃ A, Atom T κ A := by
  let P : ℕ → Prop := fun κ => ∃ T, (T = S ∨ T = -S) ∧ ∃ X, Test T X ∧ (X + T).card = X.card + κ
  have hne : ∀ T, (T = S ∨ T = -S) → T.Nonempty := by
    rintro T (rfl | rfl)
    · exact hS
    · exact hS.neg
  have hP : ∃ κ, P κ := by
    obtain ⟨X, h1, h2⟩ := hX
    exact ⟨(X + S).card - X.card, S, Or.inl rfl, X, h1, by
      have := card_le_add (X := X) hS; omega⟩
  obtain ⟨κ, hκ, hκm⟩ : ∃ κ, P κ ∧ ∀ m, P m → κ ≤ m :=
    ⟨Nat.find hP, Nat.find_spec hP, fun m hm => Nat.find_min' hP hm⟩
  let R : ℕ → Prop := fun a => ∃ T, (T = S ∨ T = -S) ∧ ∃ X, Test T X ∧
    (X + T).card = X.card + κ ∧ X.card = a
  have hR : ∃ a, R a := by obtain ⟨T, h1, X, h2, h3⟩ := hκ; exact ⟨_, T, h1, X, h2, h3, rfl⟩
  obtain ⟨a, ⟨T, hT, A, h1, h2, h3⟩, ham⟩ : ∃ a, R a ∧ ∀ m, R m → a ≤ m :=
    ⟨Nat.find hR, Nat.find_spec hR, fun m hm => Nat.find_min' hR hm⟩
  subst h3
  have low : ∀ T, (T = S ∨ T = -S) → ∀ X, Test T X → X.card + κ ≤ (X + T).card := by
    intro T hT X hX
    have h4 := card_le_add (X := X) (hne T hT)
    have := hκm ((X + T).card - X.card) ⟨T, hT, X, hX, by omega⟩
    omega
  refine ⟨T, hT, κ, ?_, A, h1, h2, low T hT, fun X hX h => ham _ ⟨T, hT, X, hX, h, rfl⟩, ?_⟩
  · obtain ⟨X, h4, h5⟩ := hX
    have := low S (Or.inl rfl) X h4
    omega
  · have hT' : -T = S ∨ -T = -S := by
      rcases hT with rfl | rfl
      · right; rfl
      · left; exact neg_neg _
    have hc := Finset.card_compl (A + T)
    have hsub : (A + T)ᶜ + -T ⊆ Aᶜ := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 hz
      rw [Finset.mem_compl] at hx ⊢
      intro h
      apply hx
      have := Finset.add_mem_add h (Finset.mem_neg'.1 hy)
      simpa using this
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_compl] at hc2
    have h5 := h1.1
    have h6 := h1.2
    have hte : Test (-T) (A + T)ᶜ := ⟨by omega, by omega⟩
    have h7 := low (-T) hT' _ hte
    have := ham _ ⟨-T, hT', (A + T)ᶜ, hte, by omega, rfl⟩
    omega

/-- Submodularity: a set reaching `κ` that meets the atom twice contains it. -/
theorem Atom.sub {T : Finset G} {κ : ℕ} {A : Finset G} (hA : Atom T κ A) {M A' : Finset G}
    (hM : Test T M) (hMc : (M + T).card = M.card + κ) (hA' : A'.card = A.card)
    (hA'c : (A' + T).card = A'.card + κ) (hN : M.card + A.card + κ ≤ Fintype.card G)
    (hI : 2 ≤ (M ∩ A').card) : A' ⊆ M := by
  have e1 : (M ∪ A') + T = (M + T) ∪ (A' + T) := Finset.union_add
  have e2 : (M ∩ A') + T ⊆ (M + T) ∩ (A' + T) := Finset.inter_add_subset
  have c1 := Finset.card_union_add_card_inter (M + T) (A' + T)
  have c2 := Finset.card_union_add_card_inter M A'
  have c3 := Finset.card_le_card e2
  have tI : Test T (M ∩ A') := ⟨hI, by
    have := Finset.card_le_card (Finset.add_subset_add_right (t := T) (Finset.inter_subset_left (s₁ := M) (s₂ := A')))
    have := hM.2; omega⟩
  have l1 := hA.low _ tI
  rw [← e1] at c1
  have tU : Test T (M ∪ A') := ⟨by have := Finset.card_le_card (Finset.inter_subset_union (s := M) (t := A')); omega, by omega⟩
  have l2 := hA.low _ tU
  have l3 := hA.min _ tI (by omega)
  have : M ∩ A' = A' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact this ▸ Finset.inter_subset_left

theorem translate_add (A T : Finset G) (t : G) :
    (A.image (· + t)) + T = (A + T).image (· + t) := by
  ext z
  simp only [Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩; exact ⟨_, ⟨a, ha, b, hb, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, b, hb, by abel⟩

theorem card_translate (A : Finset G) (t : G) : (A.image (· + t)).card = A.card :=
  Finset.card_image_of_injective _ (add_left_injective t)

/-- Different translates of `A` have at most one common element. -/
def Sid (A : Finset G) : Prop := ∀ t : G, t ≠ 0 → (A ∩ A.image (· + t)).card ≤ 1

theorem Atom.subgroup_or_sid {T : Finset G} {κ : ℕ} {A : Finset G} (hA : Atom T κ A) :
    (∃ H : AddSubgroup G, (fs H).card = A.card ∧ (fs H + T).card = A.card + κ) ∨ Sid A := by
  have key : ∀ t, 2 ≤ (A ∩ A.image (· + t)).card → A.image (· + t) = A := by
    intro t ht
    refine Finset.eq_of_subset_of_card_le (hA.sub hA.test hA.card (card_translate A t) ?_ ?_ ht)
      (card_translate A t).ge
    · rw [translate_add, card_translate, card_translate, hA.card]
    · have := hA.two; omega
  by_cases h : Sid A
  · exact Or.inr h
  left
  unfold Sid at h
  push Not at h
  obtain ⟨t, ht0, ht⟩ := h
  have ht1 := key t (by omega)
  let H : AddSubgroup G :=
    { carrier := {g | ∀ x, x + g ∈ A ↔ x ∈ A}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := fun {g h} hg hh x => by rw [← add_assoc, hh, hg]
      neg_mem' := fun {g} hg x => by rw [← hg (x + -g), neg_add_cancel_right] }
  have memH : ∀ t, A.image (· + t) = A → t ∈ H := by
    intro t ht x
    constructor
    · intro h
      rw [← ht, Finset.mem_image] at h
      obtain ⟨y, hy, e⟩ := h
      rwa [← add_right_cancel e]
    · intro h; rw [← ht]; exact Finset.mem_image_of_mem _ h
  have htH := memH t ht1
  obtain ⟨x, hx⟩ : A.Nonempty := Finset.card_pos.1 (by have := hA.test.1; omega)
  have e : A = (fs H).image (· + x) := by
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      refine ⟨y - x, mem_fs.2 (memH _ (key _ ?_)), sub_add_cancel _ _⟩
      have : ({y, y + t} : Finset G) ⊆ A ∩ A.image (· + (y - x)) := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter, Finset.mem_image]
        rcases hz with rfl | rfl
        · exact ⟨hy, x, hx, by abel⟩
        · exact ⟨(htH y).2 hy, x + t, (htH x).2 hx, by abel⟩
      have h2 := Finset.card_le_card this
      rwa [Finset.card_pair (by simpa using ht0)] at h2
    · rintro ⟨h, hh, rfl⟩
      rw [add_comm]; exact (mem_fs.1 hh x).2 hx
  refine ⟨H, by rw [e, card_translate], ?_⟩
  rw [← hA.card]
  conv_rhs => rw [e, translate_add, card_translate]

theorem Sid.mono {A A' : Finset G} (h : Sid A) (hs : A' ⊆ A) : Sid A' := fun t ht =>
  (Finset.card_le_card (Finset.inter_subset_inter hs (Finset.image_subset_image hs))).trans (h t ht)

theorem Sid.neg {A : Finset G} (h : Sid A) : Sid (-A) := by
  intro t ht
  refine le_trans ?_ (h (-t) (neg_ne_zero.2 ht))
  rw [← Finset.card_neg (-A ∩ _)]
  refine Finset.card_le_card fun x hx => ?_
  rw [Finset.mem_neg', Finset.mem_inter, Finset.mem_neg', neg_neg, Finset.mem_image] at hx
  obtain ⟨h1, y, hy, e⟩ := hx
  rw [Finset.mem_inter, Finset.mem_image]
  exact ⟨h1, -y, Finset.mem_neg'.1 hy, by rw [← neg_add, e, neg_neg]⟩

theorem Sid.pair {A : Finset G} (h : Sid A) {x y : G} (hxy : x ≠ y) :
    (A.image (· + x) ∩ A.image (· + y)).card ≤ 1 := by
  refine le_trans ?_ (h (y - x) (sub_ne_zero.2 hxy.symm))
  rw [← card_translate (A ∩ _) x]
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_inter, Finset.mem_image] at hz ⊢
  obtain ⟨⟨a, ha, rfl⟩, b, hb, e⟩ := hz
  exact ⟨a, ⟨ha, b, hb, by rw [← add_sub_assoc, e, add_sub_cancel_right]⟩, rfl⟩

theorem Sid.two {A V : Finset G} (h : Sid A) {x y : G} (hxy : x ≠ y)
    (hx : ∀ a ∈ A, a + x ∈ V) (hy : ∀ a ∈ A, a + y ∈ V) : 2 * A.card ≤ V.card + 1 := by
  have h1 := h.pair hxy
  have h2 := Finset.card_union_add_card_inter (A.image (· + x)) (A.image (· + y))
  rw [card_translate, card_translate] at h2
  have h3 := Finset.card_le_card (s := A.image (· + x) ∪ A.image (· + y)) (t := V)
    (Finset.union_subset (Finset.image_subset_iff.2 hx) (Finset.image_subset_iff.2 hy))
  omega

theorem Sid.three {A V : Finset G} (h : Sid A) {x y z : G} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : ∀ a ∈ A, a + x ∈ V) (hy : ∀ a ∈ A, a + y ∈ V) (hz : ∀ a ∈ A, a + z ∈ V) :
    3 * A.card ≤ V.card + 3 := by
  have h1 := h.pair hxy
  have h1' := h.pair hxz
  have h1'' := h.pair hyz
  have h2 := Finset.card_union_add_card_inter (A.image (· + x)) (A.image (· + y))
  have h4 := Finset.card_union_add_card_inter (A.image (· + x) ∪ A.image (· + y)) (A.image (· + z))
  rw [Finset.union_inter_distrib_right] at h4
  have h5 := Finset.card_union_le (A.image (· + x) ∩ A.image (· + z)) (A.image (· + y) ∩ A.image (· + z))
  rw [card_translate, card_translate] at h2
  rw [card_translate] at h4
  have h3 := Finset.card_le_card (s := A.image (· + x) ∪ A.image (· + y) ∪ A.image (· + z)) (t := V)
    (Finset.union_subset (Finset.union_subset (Finset.image_subset_iff.2 hx)
      (Finset.image_subset_iff.2 hy)) (Finset.image_subset_iff.2 hz))
  omega

/-- **Case `|2T| = 2|T|`.** The atom has two elements or is a coset. -/
theorem Atom.last [IsAddCyclic G] {T A : Finset G} (hA : Atom T T.card A)
    (h2 : (T + T).card = 2 * T.card) (h3 : 3 * T.card ≤ Fintype.card G) (hb : 2 ≤ T.card)
    (hsid : Sid A) : A.card = 2 := by
  by_contra hne
  have ha3 : 3 ≤ A.card := by have := hA.test.1; omega
  have tT : Test T T := ⟨hb, by omega⟩
  have hab := hA.min T tT (by omega)
  have closed : ∀ t, 2 ≤ (T ∩ A.image (· + t)).card → A.image (· + t) ⊆ T := fun t ht =>
    hA.sub tT (by omega) (card_translate A t)
      (by rw [translate_add, card_translate, card_translate, hA.card]) (by omega) ht
  -- `O α` : the points of `T` whose translate of `A` (with `α` at the point) is not inside `T`
  let O : G → Finset G := fun α => T.filter fun p => ¬ A.image (· + (p - α)) ⊆ T
  have hO : ∀ α ∈ A, ∀ β ∈ A, β ≠ α → ∀ p ∈ O α, p + β - α ∉ T := by
    intro α hα β hβ hne p hp h
    rw [Finset.mem_filter] at hp
    refine hp.2 (closed _ ?_)
    have : ({p, p + β - α} : Finset G) ⊆ T ∩ A.image (· + (p - α)) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, Finset.mem_image]
      rcases hz with rfl | rfl
      · exact ⟨hp.1, α, hα, by abel⟩
      · exact ⟨h, β, hβ, by abel⟩
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair (by
      intro e; apply hne
      have : p + β - α - p = 0 := by rw [← e, sub_self]
      rw [← sub_eq_zero]; rw [← this]; abel)] at h2
  have hOV : ∀ α ∈ A, ∀ β ∈ A, β ≠ α → ∀ p ∈ O α, β + p ∈ (A + T) \ T.image (· + α) := by
    intro α hα β hβ hne p hp
    rw [Finset.mem_sdiff, Finset.mem_image]
    refine ⟨Finset.add_mem_add hβ (Finset.mem_filter.1 hp).1, ?_⟩
    rintro ⟨q, hq, e⟩
    refine hO α hα β hβ hne p hp ?_
    have : p + β - α = q := by rw [add_comm p, ← e, add_sub_cancel_right]
    rwa [this]
  have hV : ∀ α ∈ A, ((A + T) \ T.image (· + α)).card = A.card := by
    intro α hα
    rw [Finset.card_sdiff_of_subset, card_translate, hA.card, Nat.add_sub_cancel]
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    have := Finset.add_mem_add hα hp
    rwa [add_comm α p] at this
  have hO3 : ∀ α ∈ A, 3 ≤ (O α).card := by
    intro α hα
    obtain ⟨β, hβ, hne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) α
    have hsub : ({α, β} : Finset G) ⊆ A := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc : ({α, β} : Finset G).card = 2 := Finset.card_pair hne.symm
    have t1 : Test T {α, β} := ⟨by omega, by
      have := Finset.card_le_card (Finset.add_subset_add_right (t := T) hsub)
      have := hA.test.2; omega⟩
    have l1 := hA.low _ t1
    have l2 := hA.min _ t1
    have hsub2 : ({α, β} : Finset G) + T ⊆ T.image (· + α) ∪ (O α).image (· + β) := by
      intro z hz
      obtain ⟨x, hx, p, hp, rfl⟩ := Finset.mem_add.1 hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hx with rfl | rfl
      · left; exact ⟨p, hp, add_comm _ _⟩
      · by_cases hpO : p ∈ O α
        · right; exact ⟨p, hpO, add_comm _ _⟩
        · left
          rw [Finset.mem_filter, not_and, not_not] at hpO
          exact ⟨_, hpO hp (Finset.mem_image_of_mem _ hβ), by abel⟩
    have := (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    rw [card_translate, card_translate] at this
    omega
  have ha : A.card = 3 := by
    obtain ⟨α, hα⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.1 (hO3 α hα)
    have hm : ∀ p ∈ O α, ∀ β ∈ A.erase α, β + p ∈ (A + T) \ T.image (· + α) := fun p hp β hβ =>
      hOV α hα β (Finset.mem_erase.1 hβ).2 (Finset.mem_erase.1 hβ).1 p hp
    have := (hsid.mono (Finset.erase_subset α A)).three hpq hpr hqr (hm p hp) (hm q hq) (hm r hr)
    rw [hV α hα, Finset.card_erase_of_mem hα] at this
    omega
  -- all differences of `A` have order `3`
  have h33 : ∀ α ∈ A, ∀ β ∈ A, ∀ γ ∈ A, β ≠ α → γ ≠ α → 3 • (γ - β) = 0 := by
    intro α hα β hβ γ hγ h1 h2
    have im : ∀ β ∈ A, β ≠ α → (O α).image (· + β) = (A + T) \ T.image (· + α) := by
      intro β hβ h1
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        have := hOV α hα β hβ h1 p hp
        rwa [add_comm β p] at this
      · rw [hV α hα, card_translate, ha]; exact hO3 α hα
    have hw : (O α).card = 3 := by rw [← card_translate (O α) β, im β hβ h1, hV α hα, ha]
    have e := (im β hβ h1).trans (im γ hγ h2).symm
    have e2 := congrArg (fun S : Finset G => ∑ x ∈ S, x) e
    rw [Finset.sum_image (fun a _ b _ h => add_left_injective _ h),
      Finset.sum_image (fun a _ b _ h => add_left_injective _ h), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hw] at e2
    rw [smul_sub, sub_eq_zero]; exact (add_left_cancel e2).symm
  obtain ⟨α, β, γ, hα, hβ, hγ, hαβ, hαγ, hβγ⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < A.card)
  have k1 := h33 γ hγ α hα β hβ hαγ hβγ
  have k2 := h33 β hβ α hα γ hγ hαβ hβγ.symm
  let Z : Finset G := Finset.univ.filter fun x => 3 • x = 0
  have hZ : Z.card ≤ 3 := IsAddCyclic.card_nsmul_eq_zero_le (by norm_num)
  have hs : ({0, β - α, γ - α} : Finset G) ⊆ Z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_filter]
    rcases hz with rfl | rfl | rfl <;> simp_all
  have hc3 : ({0, β - α, γ - α} : Finset G).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, β - α, γ - α, (sub_ne_zero.2 hαβ.symm).symm, (sub_ne_zero.2 hαγ.symm).symm,
      fun h => hβγ (sub_left_injective h), rfl⟩
  have hZe := Finset.eq_of_subset_of_card_le hs (by omega)
  have h4 : (γ - α) - (β - α) ∈ Z := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [smul_sub, k1, k2, sub_zero]⟩
  rw [← hZe] at h4
  simp only [Finset.mem_insert, Finset.mem_singleton] at h4
  have h5 : (γ - α) - (β - α) = β - α := by
    rcases h4 with h | h | h
    · exact absurd (by simpa [sub_eq_zero] using h) hβγ.symm
    · exact h
    · exact absurd (by simpa [sub_eq_zero] using h) hαβ.symm
  have h6 := hsid (β - α) (sub_ne_zero.2 hαβ.symm)
  have : ({β, γ} : Finset G) ⊆ A ∩ A.image (· + (β - α)) := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_inter, Finset.mem_image]
    rcases hz with rfl | rfl
    · exact ⟨hβ, α, hα, by abel⟩
    · exact ⟨hγ, β, hβ, by rw [← h5]; abel⟩
  have h7 := Finset.card_le_card this
  rw [Finset.card_pair hβγ] at h7
  omega
end
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false
section
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The part of `B` in the coset `γ`. -/
noncomputable def Fib (H : AddSubgroup G) (B : Finset G) (γ : G ⧸ H) : Finset G :=
  B.filter fun x => QuotientAddGroup.mk' H x = γ

theorem mem_Fib {H : AddSubgroup G} {B : Finset G} {γ : G ⧸ H} {x : G} :
    x ∈ Fib H B γ ↔ x ∈ B ∧ QuotientAddGroup.mk' H x = γ := Finset.mem_filter

/-- The image of `B` in `G/H`. -/
noncomputable def Im (H : AddSubgroup G) (B : Finset G) : Finset (G ⧸ H) :=
  B.image (QuotientAddGroup.mk' H)

theorem Fib_nonempty {H : AddSubgroup G} {B : Finset G} {γ : G ⧸ H} (h : γ ∈ Im H B) :
    (Fib H B γ).Nonempty := by
  obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
  exact ⟨x, mem_Fib.2 ⟨hx, e⟩⟩

/-- If a sum `0` in `G/H` uses two cosets that `B` fills well enough, then `0 ∈ hB`. -/
theorem noFib {H : AddSubgroup G} {B : Finset G} {k : ℕ} (h0 : (0 : G) ∉ hf B (k + 2))
    {γ γ' : G ⧸ H} (hc : (fs H).card + 1 ≤ (Fib H B γ).card + (Fib H B γ').card) {w : G ⧸ H}
    (hw : w ∈ hf (Im H B) k) (h : w + γ + γ' = 0) : False := by
  obtain ⟨v, hv, rfl⟩ := hf_lift (QuotientAddGroup.mk' H) (fun y hy => Finset.mem_image.1 hy) hw
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk'_surjective H γ
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective H γ'
  obtain ⟨x, hx, y, hy, e⟩ := fill (H := H) (S := Fib H B γ) (T := Fib H B γ') (s := s) (t := t)
    (u := -v) (fun x hx => mk_eq.1 ((mem_Fib.1 hx).2.trans hs.symm))
    (fun x hx => mk_eq.1 ((mem_Fib.1 hx).2.trans ht.symm)) hc
    (by
      rw [sub_sub]
      refine mk_eq.1 ?_
      rw [map_add, hs, ht, map_neg, neg_eq_iff_add_eq_zero, ← add_assoc]; exact h)
  refine h0 (mem_hf_succ.2 ⟨v + x, mem_hf_succ.2 ⟨v, hv, x, (mem_Fib.1 hx).1, rfl⟩, y,
    (mem_Fib.1 hy).1, ?_⟩)
  rw [add_assoc, e, add_neg_cancel]

theorem Good.of_quot {h d : ℕ} (IH : ∀ d' < d, Claim h d') {G : Type} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] (hd : Fintype.card G = d) {H : AddSubgroup G} (hH : 1 < (fs H).card)
    (E : Finset (G ⧸ H)) (hE : (0 : G ⧸ H) ∉ hf E h) {b : ℕ} (hb : b ≤ E.card * (fs H).card) :
    Good h d b := by
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcyc : IsAddCyclic (G ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  have hDf := card_quot H
  have hpos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
  rw [hd] at hDf
  rw [← hDf]
  exact Good.lift hb (IH _ (by rw [← hDf]; nlinarith) (G ⧸ H) E rfl hE)

/-- **Exactly `|H|` holes**, `|H|` odd: drop the smallest fibre and pass to `G/H`. -/
theorem holesF {k d : ℕ} (IH : ∀ d' < d, Claim (k + 2) d') {G : Type} [AddCommGroup G] [Fintype G]
    [IsAddCyclic G] {B : Finset G} (hd : Fintype.card G = d) (h0 : (0 : G) ∉ hf B (k + 2))
    (hB : B.Nonempty) (H : AddSubgroup G) (hH : 1 < (fs H).card) (hodd : Odd (fs H).card)
    (hol : (B + fs H).card = B.card + (fs H).card) : Good (k + 2) d B.card := by
  rw [card_add_fs] at hol
  change (Im H B).card * _ = _ at hol
  have hne : (Im H B).Nonempty := hB.image _
  obtain ⟨γ, hγ, hmin⟩ := Finset.exists_min_image (Im H B) (fun γ => (Fib H B γ).card) hne
  refine Good.of_quot IH hd hH ((Im H B).erase γ) ?_ ?_
  · intro hz
    obtain ⟨u, hu, e', he', h1⟩ := mem_hf_succ.1 hz
    obtain ⟨w, hw, e, he, rfl⟩ := mem_hf_succ.1 hu
    rw [Finset.mem_erase] at he he'
    refine noFib h0 (γ := e) (γ' := e') ?_ (hf_mono (Finset.erase_subset _ _) _ hw) h1
    have key : ∀ e, e ≠ γ → e ∈ Im H B → (fs H).card ≤ (Fib H B e).card + (Fib H B γ).card := by
      intro e hne he
      have h2 : B.card ≤ ((Im H B).card - 2) * (fs H).card + (Fib H B e).card +
        (Fib H B γ).card := fib_two H B hγ he hne
      have h3 : 1 < (Im H B).card := Finset.one_lt_card.2 ⟨γ, hγ, e, he, hne.symm⟩
      obtain ⟨m, hm⟩ : ∃ m, (Im H B).card = m + 2 := ⟨(Im H B).card - 2, by omega⟩
      rw [hm] at h2 hol
      simp only [Nat.add_sub_cancel] at h2
      nlinarith
    have a1 := key e he.1 he.2
    have a2 := key e' he'.1 he'.2
    have a3 := hmin e he.2
    have a4 := hmin e' he'.2
    obtain ⟨m, hm⟩ := hodd
    omega
  · rw [Finset.card_erase_of_mem hγ, Nat.sub_mul, hol]; omega

/-- **The atom for a small `κ`** is a pair or gives a subgroup (after Hamidoune). -/
theorem Atom.first {T A : Finset G} {κ : ℕ} (hA : Atom T κ A) (hκ : κ + 1 ≤ T.card)
    (hb : 2 ≤ T.card) (hsid : Sid A) (ha : 3 ≤ A.card) :
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧ 1 < (fs H).card ∧
      (T + fs H).card + 1 ≤ T.card + (fs H).card := by
  obtain ⟨α, hα⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  let K : AddSubgroup G := AddSubgroup.closure ((fun x => x - α) '' (A : Set G))
  have hAK : ∀ x ∈ A, x - α ∈ K := fun x hx =>
    AddSubgroup.subset_closure ⟨x, hx, rfl⟩
  have hKmin : ∀ (L : AddSubgroup G) (x : G), (∀ a ∈ A, a - x ∈ L) → K ≤ L := by
    intro L x h
    rw [AddSubgroup.closure_le]
    rintro _ ⟨a, ha, rfl⟩
    have := L.sub_mem (h a ha) (h α hα)
    simpa using this
  have hAf : A.card ≤ (fs K).card :=
    Finset.card_le_card_of_injOn (fun x => x - α) (fun x hx => mem_fs.2 (hAK x hx))
      (fun x _ y _ e => sub_left_injective e)
  by_cases hK : K = ⊤
  · -- `A` generates `G`: compare two atoms
    exfalso
    have hKe : ∀ (L : AddSubgroup G) (x : G), (∀ a ∈ A, a - x ∈ L) → L = ⊤ := fun L x h =>
      top_le_iff.1 (hK ▸ hKmin L x h)
    have hAT : (T + A).card = (A + T).card := by rw [add_comm]
    obtain ⟨T', hT', κ', hκ', A', hA'⟩ := exists_atom (S := A) ⟨α, hα⟩ (c := A.card - 1)
      ⟨T, ⟨hb, by rw [hAT]; exact hA.test.2⟩, by rw [hAT, hA.card]; omega⟩
    have hsid' : Sid T' := by
      rcases hT' with rfl | rfl
      · exact hsid
      · exact hsid.neg
    have hTc : T'.card = A.card := by
      rcases hT' with rfl | rfl
      · rfl
      · exact Finset.card_neg _
    have hTe : ∀ (L : AddSubgroup G) (x : G), (∀ a ∈ T', a - x ∈ L) → L = ⊤ := by
      rcases hT' with rfl | rfl
      · exact hKe
      · intro L x h
        refine hKe L (-x) fun a ha => ?_
        have := L.neg_mem (h (-a) (Finset.neg_mem_neg ha))
        convert this using 1; abel
    have h2 := hA'.test.1
    have h2' := hA'.test.2
    have hc' := hA'.card
    rcases hA'.subgroup_or_sid with ⟨H, h3, h4⟩ | hs
    · rw [add_comm, card_add_fs] at h4
      change (Im H T').card * _ = _ at h4
      obtain ⟨x, hx⟩ : T'.Nonempty := Finset.card_pos.1 (by omega)
      have h5 : ∃ y ∈ T', y - x ∉ H := by
        by_contra hcon
        push Not at hcon
        have := hTe H x hcon
        have h6 : fs H = Finset.univ := by ext z; simp [mem_fs, this]
        rw [h6, Finset.card_univ] at h3
        have := hA'.two
        omega
      obtain ⟨y, hy, hyx⟩ := h5
      have hne : QuotientAddGroup.mk' H y ≠ QuotientAddGroup.mk' H x := fun h => hyx (mk_eq.1 h)
      have hxI : QuotientAddGroup.mk' H x ∈ Im H T' := Finset.mem_image_of_mem _ hx
      have hyI : QuotientAddGroup.mk' H y ∈ Im H T' := Finset.mem_image_of_mem _ hy
      have h7 : T'.card ≤ ((Im H T').card - 2) * (fs H).card +
        (Fib H T' (QuotientAddGroup.mk' H y)).card + (Fib H T' (QuotientAddGroup.mk' H x)).card :=
        fib_two H T' hxI hyI hne
      have h8 : 1 < (Im H T').card := Finset.one_lt_card.2 ⟨_, hxI, _, hyI, hne.symm⟩
      obtain ⟨m, hm⟩ : ∃ m, (Im H T').card = m + 2 := ⟨(Im H T').card - 2, by omega⟩
      rw [hm] at h4 h7
      simp only [Nat.add_sub_cancel] at h7
      have h9 : (fs H).card + 1 ≤ (Fib H T' (QuotientAddGroup.mk' H y)).card +
        (Fib H T' (QuotientAddGroup.mk' H x)).card := by
        have : (m + 2) * (fs H).card = m * (fs H).card + 2 * (fs H).card := by ring
        omega
      obtain ⟨t, htH, ht0⟩ : ∃ t ∈ fs H, t ≠ 0 := Finset.exists_mem_ne (by omega) 0
      have h10 := hsid' t ht0
      -- both fibres overlap with their translates
      have ov : ∀ γ, 2 * (Fib H T' γ).card ≤
          (fs H).card + (Fib H T' γ ∩ (Fib H T' γ).image (· + t)).card := by
        intro γ
        have e1 := Finset.card_union_add_card_inter (Fib H T' γ) ((Fib H T' γ).image (· + t))
        rw [card_translate] at e1
        have e2 : ((Fib H T' γ) ∪ ((Fib H T' γ).image (· + t))).card ≤ (fs H).card := by
          refine le_trans (Finset.card_le_card ?_) (card_fib_le H Finset.univ γ)
          intro z hz
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.1 hz with h | h
          · exact (mem_Fib.1 h).2
          · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
            rw [← (mem_Fib.1 hw).2]
            exact mk_eq.2 (by simpa using mem_fs.1 htH)
        omega
      have o1 := ov (QuotientAddGroup.mk' H y)
      have o2 := ov (QuotientAddGroup.mk' H x)
      have hdis : Disjoint (Fib H T' (QuotientAddGroup.mk' H y) ∩
          (Fib H T' (QuotientAddGroup.mk' H y)).image (· + t))
          (Fib H T' (QuotientAddGroup.mk' H x) ∩
          (Fib H T' (QuotientAddGroup.mk' H x)).image (· + t)) := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        exact hne ((mem_Fib.1 (Finset.mem_inter.1 hz).1).2.symm.trans
          (mem_Fib.1 (Finset.mem_inter.1 hz').1).2)
      have hsub : ∀ γ, (Fib H T' γ ∩ (Fib H T' γ).image (· + t)) ⊆ T' ∩ T'.image (· + t) :=
        fun γ => Finset.inter_subset_inter (Finset.filter_subset _ _)
          (Finset.image_subset_image (Finset.filter_subset _ _))
      have := Finset.card_le_card (Finset.union_subset (hsub (QuotientAddGroup.mk' H y))
        (hsub (QuotientAddGroup.mk' H x)))
      rw [Finset.card_union_of_disjoint hdis] at this
      omega
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < A'.card)
      have hm : ∀ x ∈ A', ∀ a ∈ T', a + x ∈ A' + T' := fun x hx a ha => by
        have := Finset.add_mem_add hx ha
        rwa [add_comm x a] at this
      have s2 := hsid'.two hxy (hm x hx) (hm y hy)
      by_cases h3 : 3 ≤ A'.card
      · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < A'.card)
        have s3 := hsid'.three hxy hxz hyz (hm x hx) (hm y hy) (hm z hz)
        obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (by omega : 2 < T'.card)
        have hm' : ∀ x ∈ T', ∀ a ∈ A', a + x ∈ A' + T' := fun x hx a ha => Finset.add_mem_add ha hx
        have s4 := hs.three hxy hxz hyz (hm' x hx) (hm' y hy) (hm' z hz)
        omega
      · omega
  · -- `A` lies in a coset of a proper subgroup `K`
    refine ⟨K, hK, by omega, ?_⟩
    set φ := QuotientAddGroup.mk' K with hφ
    let p : G ⧸ K → ℕ := fun γ => (A + Fib K T γ).card
    have hsum : (A + T).card = ∑ γ ∈ Im K T, p γ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => φ (x - α)) (t := Im K T)]
      · refine Finset.sum_congr rfl fun γ _ => ?_
        congr 1
        ext z
        rw [Finset.mem_filter, Finset.mem_add, Finset.mem_add]
        have e : ∀ a ∈ A, ∀ t, φ (a + t - α) = φ t := fun a ha t => mk_eq.2 (by
          have := hAK a ha
          convert this using 1; abel)
        constructor
        · rintro ⟨⟨a, ha, t, ht, rfl⟩, h⟩
          exact ⟨a, ha, t, mem_Fib.2 ⟨ht, (e a ha t) ▸ h⟩, rfl⟩
        · rintro ⟨a, ha, t, ht, rfl⟩
          exact ⟨⟨a, ha, t, (mem_Fib.1 ht).1, rfl⟩, (e a ha t).trans (mem_Fib.1 ht).2⟩
      · intro z hz
        obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.1 hz
        refine Finset.mem_image.2 ⟨t, ht, (mk_eq.2 ?_).symm⟩
        have := hAK a ha
        convert this using 1; abel
    have hpa : ∀ γ ∈ Im K T, A.card ≤ p γ := fun γ hγ => card_le_add (Fib_nonempty hγ)
    have hpF : ∀ γ, (Fib K T γ).card ≤ p γ := fun γ =>
      Finset.card_le_card_add_left ⟨α, hα⟩
    have hhalf : ∀ γ ∈ Im K T, p γ < (fs K).card → 2 * (Fib K T γ).card + A.card ≤ 2 * p γ := by
      intro γ hγ hlt
      have hneF := Fib_nonempty hγ
      obtain ⟨L, h1, h2⟩ := kneser G A (Fib K T γ) ⟨α, hα⟩ hneF
      have hco : ((fs L : Finset G) : Set G) = (L : Set G) := by ext x; simp [mem_fs]
      rw [← hco, ← Finset.coe_add, ← Finset.coe_add, ← Finset.coe_add, Set.ncard_coe_finset,
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← card_fs, card_add_fs] at h2
      rw [← hco, ← Finset.coe_add, ← Finset.coe_add, Finset.coe_inj] at h1
      have h3 : 2 ≤ (A.image (QuotientAddGroup.mk' L)).card := by
        by_contra hcon
        have h4 : ∀ a ∈ A, a - α ∈ L := fun a ha => mk_eq.1
          (Finset.card_le_one.1 (by omega) _ (Finset.mem_image_of_mem _ ha) _
            (Finset.mem_image_of_mem _ hα))
        have h5 := hKmin L α h4
        obtain ⟨t, ht⟩ := hneF
        refine absurd (card_fs_le K (A + Fib K T γ) ?_ ⟨_, Finset.add_mem_add hα ht⟩) (by
          change ¬ _ ≤ p γ; omega)
        intro x hx k hk
        rw [← h1]
        exact Finset.add_mem_add hx (mem_fs.2 (h5 hk))
      have h6 : A.card ≤ (A.image (QuotientAddGroup.mk' L)).card * (fs L).card := by
        rw [← card_add_fs]
        exact card_le_add ⟨0, mem_fs.2 L.zero_mem⟩
      have h7 : (Fib K T γ).card ≤ (Fib K T γ + fs L).card :=
        card_le_add ⟨0, mem_fs.2 L.zero_mem⟩
      have h8 : 2 * (fs L).card ≤ (A.image (QuotientAddGroup.mk' L)).card * (fs L).card :=
        Nat.mul_le_mul_right _ h3
      change _ ≤ p γ + _ at h2
      omega
    have hTsum : T.card = ∑ γ ∈ Im K T, (Fib K T γ).card := Finset.card_eq_sum_card_image φ T
    have hAc := hA.card
    rw [card_add_fs]
    change (Im K T).card * _ + 1 ≤ _
    by_cases h1 : ∃ γ₁ ∈ Im K T, p γ₁ < (fs K).card
    · obtain ⟨γ₁, hγ₁, hlt₁⟩ := h1
      have r1 : ∑ γ ∈ (Im K T).erase γ₁, p γ + p γ₁ = _ := Finset.sum_erase_add _ p hγ₁
      by_cases h2 : ∃ γ₂ ∈ (Im K T).erase γ₁, p γ₂ < (fs K).card
      · exfalso
        obtain ⟨γ₂, hγ₂, hlt₂⟩ := h2
        have r2 : ∑ γ ∈ ((Im K T).erase γ₁).erase γ₂, p γ + p γ₂ = _ := Finset.sum_erase_add _ p hγ₂
        have q1 := Finset.sum_erase_add _ (fun γ => (Fib K T γ).card) hγ₁
        have q2 := Finset.sum_erase_add _ (fun γ => (Fib K T γ).card) hγ₂
        have q3 : ∑ γ ∈ ((Im K T).erase γ₁).erase γ₂, (Fib K T γ).card ≤
          ∑ γ ∈ ((Im K T).erase γ₁).erase γ₂, p γ := Finset.sum_le_sum fun γ _ => hpF γ
        have q4 := hhalf γ₁ hγ₁ hlt₁
        have q5 := hhalf γ₂ (Finset.mem_erase.1 hγ₂).2 hlt₂
        omega
      · push Not at h2
        have q1 : _ ≤ ∑ γ ∈ (Im K T).erase γ₁, p γ := Finset.card_nsmul_le_sum _ p _ h2
        rw [Finset.card_erase_of_mem hγ₁, smul_eq_mul, Nat.sub_mul] at q1
        have := hpa γ₁ hγ₁
        omega
    · push Not at h1
      have q1 : _ ≤ ∑ γ ∈ Im K T, p γ := Finset.card_nsmul_le_sum _ p _ h1
      rw [smul_eq_mul] at q1
      omega
end
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false
section
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `δ` generates `G`. -/
def Gen (δ : G) : Prop := addOrderOf δ = Fintype.card G

theorem Gen.exists {δ : G} (h : Gen δ) (x : G) : ∃ n : ℕ, x = n • δ := by
  have h1 : AddSubgroup.zmultiples δ = ⊤ := AddSubgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zmultiples, h, Nat.card_eq_fintype_card])
  have h2 : x ∈ AddSubgroup.zmultiples δ := h1 ▸ AddSubgroup.mem_top x
  rw [← mem_multiples_iff_mem_zmultiples] at h2
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_multiples_iff x δ |>.1 h2
  exact ⟨n, hn.symm⟩

theorem Gen.card_smul {δ : G} (h : Gen δ) : Fintype.card G • δ = 0 := by
  rw [← h]; exact addOrderOf_nsmul_eq_zero δ

theorem Gen.of_smul {δ δ' : G} {n : ℕ} (h : Gen δ) (e : n • δ' = δ) : Gen δ' := by
  refine Nat.dvd_antisymm addOrderOf_dvd_card ?_
  rw [← show addOrderOf δ = Fintype.card G from h, ← e]
  exact addOrderOf_smul_dvd n

/-- Counting integers in a window of length `|G|`. -/
theorem Gen.count {δ : G} (h : Gen δ) {S : Finset G} (x : G) (c : ℤ) (N : Finset ℤ)
    (hN : ∀ n ∈ N, c ≤ n ∧ n < c + Fintype.card G) (hS : ∀ n ∈ N, x + n • δ ∈ S) :
    N.card ≤ S.card := by
  refine Finset.card_le_card_of_injOn (fun n => x + n • δ) hS ?_
  intro m hm n hn e
  have h1 : (m - n) • δ = 0 := by
    rw [sub_smul, sub_eq_zero]; exact add_left_cancel e
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero, h] at h1
  have := hN m hm
  have := hN n hn
  have h2 : m - n = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  omega

theorem hf_range {B : Finset G} {a δ : G} {m : ℕ} (hB : ∀ i ≤ m, a + i • δ ∈ B) (k : ℕ) :
    ∀ i ≤ k * m, k • a + i • δ ∈ hf B k := by
  induction k with
  | zero => intro i hi; simp [hf_zero, show i = 0 by omega]
  | succ k ih =>
    intro i hi
    rw [Nat.succ_mul] at hi
    refine mem_hf_succ.2 ⟨_, ih (i - min i m) (by omega), _, hB (min i m) (by omega), ?_⟩
    have : i • δ = (i - min i m) • δ + (min i m) • δ := by rw [← add_nsmul]; congr 1; omega
    rw [this, succ_nsmul]; abel

theorem hf_gap {B : Finset G} {a δ : G} {b t : ℕ} (hb : 3 ≤ b) (ht : 0 < t) (htb : t < b)
    (hB : ∀ i ≤ b, i ≠ t → a + i • δ ∈ B) (k : ℕ) :
    ∀ n ≤ (k + 2) * b, ¬ (t = 1 ∧ n = 1) → ¬ (t = b - 1 ∧ n + 1 = (k + 2) * b) →
      (k + 2) • a + n • δ ∈ hf B (k + 2) := by
  have add : ∀ (j m i : ℕ), j • a + m • δ ∈ hf B j → i ≤ b → i ≠ t →
      (j + 1) • a + (m + i) • δ ∈ hf B (j + 1) := by
    intro j m i h1 h2 h3
    refine mem_hf_succ.2 ⟨_, h1, _, hB i h2 h3, ?_⟩
    rw [succ_nsmul, add_nsmul]; abel
  have one : ∀ i ≤ b, i ≠ t → 1 • a + i • δ ∈ hf B 1 := fun i h1 h2 => by
    rw [one_nsmul]; exact hf_one (hB i h1 h2)
  induction k with
  | zero =>
    intro n hn h1 h2
    rw [Nat.zero_add] at *
    have two : ∀ i j, i ≤ b → i ≠ t → j ≤ b → j ≠ t → i + j = n → 2 • a + n • δ ∈ hf B 2 := by
      rintro i j hi hi' hj hj' rfl
      exact add 1 i j (one i hi hi') hj hj'
    by_cases c1 : n ≤ b
    · by_cases c2 : n = t
      · exact two 1 (t - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact two 0 n (by omega) (by omega) c1 c2 (by omega)
    · by_cases c2 : n - b = t
      · exact two (b - 1) (t + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact two b (n - b) (by omega) (by omega) (by omega) c2 (by omega)
  | succ k ih =>
    intro n hn h1 h2
    have e : (k + 1 + 2) * b = (k + 2) * b + b := by ring
    have e2 : (k + 2) * b = k * b + 2 * b := by ring
    rw [e] at hn h2
    by_cases c1 : n ≤ (k + 2) * b ∧ ¬ (t = b - 1 ∧ n + 1 = (k + 2) * b)
    · have := add (k + 2) n 0 (ih n c1.1 h1 c1.2) (by omega) (by omega)
      rwa [Nat.add_zero] at this
    · have := add (k + 2) (n - b) b (ih (n - b) (by omega) (by omega) (by omega)) le_rfl (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this

/-- `B` contains a progression with difference `δ`, either with `|B|` terms or with `|B|+1` terms
of which one inner term is left out. -/
def APish (B : Finset G) : Prop := ∃ a δ : G, Gen δ ∧ ((∀ i, i + 1 ≤ B.card → a + i • δ ∈ B) ∨
  3 ≤ B.card ∧ ∃ t, 0 < t ∧ t < B.card ∧ ∀ i ≤ B.card, i ≠ t → a + i • δ ∈ B)

/-- Progressions contain `0` in their `h`-fold sum in the critical case. -/
theorem APish.zero {k d : ℕ} {B : Finset G} (hd : Fintype.card G = d) (hb : 1 ≤ B.card)
    (hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d) (h : APish B) :
    (0 : G) ∈ hf B (k + 2) := by
  obtain ⟨a, δ, hδ, h⟩ := h
  obtain ⟨n, hn⟩ := hδ.exists (-a)
  have hdpos : 0 < d := hd ▸ Fintype.card_pos
  have hdδ : d • δ = 0 := hd ▸ hδ.card_smul
  set g := Nat.gcd d (k + 2) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hdpos
  set i := ((k + 2) * n) % d with hi
  have hilt : i < d := Nat.mod_lt _ hdpos
  have hgi : g ∣ i := (Nat.dvd_mod_iff (Nat.gcd_dvd_left d (k + 2))).2
    ((Nat.gcd_dvd_right d (k + 2)).mul_right n)
  have hile : i + g ≤ d := by
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left d (k + 2)
    obtain ⟨r, hr⟩ := hgi
    rw [← hg] at hq
    have : r < q := by
      by_contra hc
      have := Nat.mul_le_mul_left g (Nat.le_of_not_lt hc)
      omega
    have := Nat.mul_le_mul_left g this
    rw [Nat.mul_succ] at this
    omega
  have e1 : i • δ = -((k + 2) • a) := by
    have : ((k + 2) * n) • δ = i • δ := by
      conv_lhs => rw [← Nat.div_add_mod ((k + 2) * n) d, add_nsmul, mul_nsmul, hdδ]
      simp [hi]
    rw [← this, mul_comm, mul_nsmul, ← hn, smul_neg]
  have e2 : (i + d) • δ = -((k + 2) • a) := by rw [add_nsmul, hdδ, add_zero, e1]
  have fin : ∀ m : ℕ, m • δ = -((k + 2) • a) → (k + 2) • a + m • δ ∈ hf B (k + 2) →
      (0 : G) ∈ hf B (k + 2) := by
    intro m h1 h2; rwa [h1, add_neg_cancel] at h2
  rcases h with h | ⟨hb3, t, ht, htb, h⟩
  · exact fin i e1 (hf_range (m := B.card - 1) (fun j hj => h j (by omega)) _ i (by omega))
  · obtain ⟨c, hc⟩ : ∃ c, B.card = c + 1 := ⟨B.card - 1, by omega⟩
    rw [hc] at h hstar htb hb3
    simp only [Nat.add_sub_cancel] at hstar
    have e3 : (k + 2) * (c + 1) = (k + 2) * c + (k + 2) := by ring
    by_cases hbad : t = 1 ∧ i = 1
    · have : g = 1 := by rw [hbad.2] at hgi; exact Nat.dvd_one.1 hgi
      exact fin _ e2 (hf_gap (by omega) ht htb h k (i + d) (by omega) (by omega) (by omega))
    · exact fin _ e1 (hf_gap (by omega) ht htb h k i (by omega) hbad (by omega))

/-- Two arcs, the first one longer, the first gap not longer than the second. -/
theorem two_arcs_core {B : Finset G} {a δ : G} (hδ : Gen δ) (hdo : Odd (Fintype.card G))
    (h3 : 3 * B.card ≤ Fintype.card G) (hb5 : 5 ≤ B.card) (h2 : (B + B).card = 2 * B.card)
    {u v s : ℕ} (hbc : B.card = u + v + 2) (hbo : Odd B.card) (huv : v < u) (hsu : u + 2 ≤ s)
    (hg : 2 * (s - u - 1) + B.card ≤ Fintype.card G)
    (h1 : ∀ i ≤ u, a + i • δ ∈ B) (hs : ∀ j ≤ v, a + (s + j) • δ ∈ B) : APish B := by
  set d := Fintype.card G with hd
  have hdδ : (d : ℤ) • δ = 0 := by rw [natCast_zsmul]; exact hδ.card_smul
  obtain ⟨d', hd'⟩ := hdo
  obtain ⟨b', hb'⟩ := hbo
  have add : ∀ i j : ℕ, a + i • δ ∈ B → a + j • δ ∈ B → ∀ n : ℤ, n = i + j →
      (a + a) + n • δ ∈ B + B := by
    rintro i j hi hj n rfl
    have := Finset.add_mem_add hi hj
    convert this using 1
    rw [add_smul, natCast_zsmul, natCast_zsmul]; abel
  have I0 : ∀ n : ℤ, 0 ≤ n → n ≤ 2 * u → (a + a) + n • δ ∈ B + B := by
    intro n h h'
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact add (min m u) (m - min m u) (h1 _ (by omega)) (h1 _ (by omega)) _ (by omega)
  have I1 : ∀ n : ℤ, s ≤ n → n ≤ s + u + v → (a + a) + n • δ ∈ B + B := by
    intro n h h'
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact add (min (m - s) u) (s + (m - s - min (m - s) u)) (h1 _ (by omega)) (hs _ (by omega)) _
      (by omega)
  have I2 : ∀ n : ℤ, 2 * s ≤ n → n ≤ 2 * s + 2 * v → (a + a) + n • δ ∈ B + B := by
    intro n h h'
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact add (s + min (m - 2 * s) v) (s + (m - 2 * s - min (m - 2 * s) v)) (hs _ (by omega))
      (hs _ (by omega)) _ (by omega)
  have I2' : ∀ n : ℤ, 2 * s - d ≤ n → n ≤ 2 * s + 2 * v - d → (a + a) + n • δ ∈ B + B := by
    intro n h h'
    have := I2 (n + d) (by omega) (by omega)
    rwa [add_smul, hdδ, add_zero] at this
  -- counting tools
  have one : ∀ p q : ℤ, q - p < d → (∀ n, p ≤ n → n ≤ q → (a + a) + n • δ ∈ B + B) →
      q - p + 1 ≤ 2 * B.card := by
    intro p q hpq h
    have := hδ.count (S := B + B) (a + a) p (Finset.Icc p q)
      (fun n hn => by rw [Finset.mem_Icc] at hn; constructor <;> omega)
      (fun n hn => by rw [Finset.mem_Icc] at hn; exact h n hn.1 hn.2)
    rw [Int.card_Icc, h2] at this
    omega
  have two : ∀ p q p' q' : ℤ, p ≤ q → q < p' → p' ≤ q' → q' - p < d →
      (∀ n, p ≤ n → n ≤ q → (a + a) + n • δ ∈ B + B) →
      (∀ n, p' ≤ n → n ≤ q' → (a + a) + n • δ ∈ B + B) →
      q - p + 1 + (q' - p' + 1) ≤ 2 * B.card := by
    intro p q p' q' h3 h4 h5 h6 h h'
    have := hδ.count (S := B + B) (a + a) p (Finset.Icc p q ∪ Finset.Icc p' q')
      (fun n hn => by
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hn; constructor <;> omega)
      (fun n hn => by
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hn
        rcases hn with hn | hn
        · exact h n hn.1 hn.2
        · exact h' n hn.1 hn.2)
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro n h7 h8; rw [Finset.mem_Icc] at h7 h8; omega),
      Int.card_Icc, Int.card_Icc, h2] at this
    omega
  by_cases cA : 2 * s + 2 * v < d
  · by_cases c1 : s ≤ 2 * u + 1
    · by_cases c2 : 2 * s ≤ s + u + v + 1
      · exfalso
        have := one 0 (2 * s + 2 * v) (by omega) (fun n h h' => by
          by_cases h4 : n ≤ 2 * u
          · exact I0 n h h4
          · by_cases h5 : n ≤ s + u + v
            · exact I1 n (by omega) h5
            · exact I2 n (by omega) h')
        omega
      · have := two 0 (s + u + v) (2 * s) (2 * s + 2 * v) (by omega) (by omega) (by omega)
          (by omega) (fun n h h' => by
            by_cases h4 : n ≤ 2 * u
            · exact I0 n h h4
            · exact I1 n (by omega) h') I2
        -- only `gap = 1`, `v = 0`
        have hv : v = 0 := by omega
        have hsu' : s = u + 2 := by omega
        refine ⟨a, δ, hδ, Or.inr ⟨by omega, u + 1, by omega, by omega, fun i hi hne => ?_⟩⟩
        by_cases h4 : i ≤ u
        · exact h1 i h4
        · have := hs 0 (by omega)
          rwa [show s + 0 = i by omega] at this
    · exfalso
      have := hδ.count (S := B + B) (a + a) 0
        (Finset.Icc (0 : ℤ) (2 * u) ∪ Finset.Icc (s : ℤ) (s + u + v) ∪
          Finset.Icc (2 * s : ℤ) (2 * s + 2 * v))
        (fun n hn => by
          simp only [Finset.mem_union, Finset.mem_Icc] at hn; constructor <;> omega)
        (fun n hn => by
          simp only [Finset.mem_union, Finset.mem_Icc] at hn
          rcases hn with (hn | hn) | hn
          · exact I0 n hn.1 hn.2
          · exact I1 n hn.1 hn.2
          · exact I2 n hn.1 hn.2)
      rw [Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro n h7 h8
          simp only [Finset.mem_union, Finset.mem_Icc] at h7 h8; omega),
        Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro n h7 h8
          simp only [Finset.mem_Icc] at h7 h8; omega),
        Int.card_Icc, Int.card_Icc, Int.card_Icc, h2] at this
      omega
  · -- the third block wraps around
    have half : ∃ δ' : G, 2 • δ' = δ ∧ (d' + 1) • δ = δ' := by
      refine ⟨(d' + 1) • δ, ?_, rfl⟩
      rw [← mul_nsmul, show (d' + 1) * 2 = d + 1 by omega, add_nsmul, one_nsmul,
        ← natCast_zsmul δ d, hdδ, zero_add]
    obtain ⟨δ', hδ1, hδ2⟩ := half
    have hdn : d • δ = 0 := by rw [← natCast_zsmul]; exact hdδ
    by_cases c0 : 2 * s < d
    · -- overlaps `0` from the left
      have hL : ∀ n : ℤ, 2 * s - d ≤ n → n ≤ 2 * u → (a + a) + n • δ ∈ B + B := by
        intro n h h'
        by_cases h4 : 0 ≤ n
        · exact I0 n h4 h'
        · exact I2' n h (by omega)
      by_cases c1 : 2 * u < s
      · have := two (2 * s - d) (2 * u) s (s + u + v) (by omega) (by omega) (by omega) (by omega)
          hL I1
        have hu : u = v + 1 := by omega
        have hs2 : 2 * s + 1 = d := by omega
        have hsδ : s • δ + δ' = 0 := by
          rw [← hδ2, ← add_nsmul, show s + (d' + 1) = d by omega, hdn]
        refine ⟨a - δ', δ', hδ.of_smul hδ1, Or.inr ⟨by omega, 2 * u, by omega, by omega,
          fun i hi hne => ?_⟩⟩
        rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
        · have := hs m (by omega)
          convert this using 1
          rw [mul_comm, mul_nsmul', hδ1, add_nsmul, eq_neg_of_add_eq_zero_left hsδ]; abel
        · have := h1 m (by omega)
          convert this using 1
          rw [add_nsmul, mul_comm, mul_nsmul', hδ1, one_nsmul]; abel
      · exfalso
        have := one (2 * s - d) (s + u + v) (by omega) (fun n h h' => by
          by_cases h4 : n ≤ 2 * u
          · exact hL n h h4
          · exact I1 n (by omega) h')
        omega
    · by_cases c1 : 2 * u < s
      · have := two 0 (2 * u) s (s + u + v) (by omega) (by omega) (by omega) (by omega) I0 I1
        have hu : u = v + 1 := by omega
        have hs2 : 2 * s = d + 1 := by omega
        have hsδ : s • δ = δ' := by rw [← hδ2]; congr 1; omega
        refine ⟨a, δ', hδ.of_smul hδ1, Or.inl fun i hi => ?_⟩
        rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
        · have := h1 m (by omega)
          convert this using 1
          rw [mul_comm, mul_nsmul', hδ1]
        · have := hs m (by omega)
          convert this using 1
          rw [add_nsmul, mul_comm, mul_nsmul', hδ1, one_nsmul, add_nsmul, hsδ]; abel
      · exfalso
        have := one 0 (s + u + v) (by omega) (fun n h h' => by
          by_cases h4 : n ≤ 2 * u
          · exact I0 n h h4
          · exact I1 n (by omega) h')
        omega
end
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false
section
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem two_arcs_sorted {B : Finset G} {a δ : G} (hδ : Gen δ) (hdo : Odd (Fintype.card G))
    (h3 : 3 * B.card ≤ Fintype.card G) (hb5 : 5 ≤ B.card) (h2 : (B + B).card = 2 * B.card)
    {u v s : ℕ} (hbc : B.card = u + v + 2) (hbo : Odd B.card) (huv : v < u) (hsu : u + 2 ≤ s)
    (hsv : s + v + 2 ≤ Fintype.card G)
    (h1 : ∀ i ≤ u, a + i • δ ∈ B) (hs : ∀ j ≤ v, a + (s + j) • δ ∈ B) : APish B := by
  by_cases hg : 2 * (s - u - 1) + B.card ≤ Fintype.card G
  · exact two_arcs_core hδ hdo h3 hb5 h2 hbc hbo huv hsu hg h1 hs
  · have hδ' : Gen (-δ) := by rw [Gen, addOrderOf_neg]; exact hδ
    refine two_arcs_core (a := a + u • δ) (δ := -δ) (u := u) (v := v)
      (s := Fintype.card G + u - s - v) hδ' hdo h3 hb5 h2 hbc hbo huv (by omega) (by omega) ?_ ?_
    · intro i hi
      have := h1 (u - i) (by omega)
      convert this using 1
      have e : u • δ = (u - i) • δ + i • δ := by rw [← add_nsmul]; congr 1; omega
      rw [e, smul_neg]; abel
    · intro j hj
      have := hs (v - j) (by omega)
      convert this using 1
      have e : (s + (v - j)) • δ + (Fintype.card G + u - s - v + j) • δ = u • δ := by
        rw [← add_nsmul, show s + (v - j) + (Fintype.card G + u - s - v + j) =
          Fintype.card G + u by omega, add_nsmul, hδ.card_smul, zero_add]
      rw [← e, smul_neg]; abel

theorem two_arcs {B : Finset G} {a δ : G} (hδ : Gen δ) (hdo : Odd (Fintype.card G))
    (h3 : 3 * B.card ≤ Fintype.card G) (hb5 : 5 ≤ B.card) (h2 : (B + B).card = 2 * B.card)
    {u v s : ℕ} (hbc : B.card = u + v + 2) (hbo : Odd B.card) (hsu : u + 2 ≤ s)
    (hsv : s + v + 2 ≤ Fintype.card G)
    (h1 : ∀ i ≤ u, a + i • δ ∈ B) (hs : ∀ j ≤ v, a + (s + j) • δ ∈ B) : APish B := by
  obtain ⟨b', hb'⟩ := hbo
  rcases Nat.lt_trichotomy v u with h | h | h
  · exact two_arcs_sorted hδ hdo h3 hb5 h2 hbc ⟨b', hb'⟩ h hsu hsv h1 hs
  · omega
  · refine two_arcs_sorted (a := a + s • δ) (s := Fintype.card G - s) hδ hdo h3 hb5 h2
      (u := v) (v := u) (by omega) ⟨b', hb'⟩ h (by omega) (by omega) ?_ ?_
    · intro i hi
      have := hs i hi
      rwa [add_nsmul, ← add_assoc] at this
    · intro j hj
      have := h1 j hj
      convert this using 1
      rw [add_assoc, ← add_nsmul, show s + (Fintype.card G - s + j) = Fintype.card G + j by omega,
        add_nsmul, hδ.card_smul, zero_add]

/-- The points where `B` stops in direction `r`. -/
noncomputable def Ex (B : Finset G) (r : G) : Finset G := B.filter fun p => p + r ∉ B

theorem mem_Ex {B : Finset G} {r p : G} : p ∈ Ex B r ↔ p ∈ B ∧ p + r ∉ B := Finset.mem_filter

theorem card_Ex (B : Finset G) (r : G) :
    (({0, r} : Finset G) + B).card = B.card + (Ex B r).card := by
  have : ({0, r} : Finset G) + B = B ∪ (Ex B r).image (· + r) := by
    ext z
    rw [Finset.mem_add, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, b, hb, rfl⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · left; rwa [zero_add]
      · by_cases h : b + x ∈ B
        · left; rwa [add_comm]
        · right; exact ⟨b, mem_Ex.2 ⟨hb, h⟩, add_comm _ _⟩
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact ⟨0, by simp, z, h, zero_add z⟩
      · exact ⟨r, by simp, b, (mem_Ex.1 hb).1, add_comm _ _⟩
  rw [this, Finset.card_union_of_disjoint, card_translate]
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz'
  exact (mem_Ex.1 hb).2 hz

/-- The run of `B` that ends in `p`. -/
theorem run {B : Finset G} {r p : G} (hp : p ∈ Ex B r) :
    ∃ l, 1 ≤ l ∧ (∀ i < l, p - i • r ∈ B) ∧ p - l • r ∉ B := by
  have hex : ∃ i : ℕ, p - i • r ∉ B := by
    refine ⟨addOrderOf r - 1, ?_⟩
    have h1 : 0 < addOrderOf r := addOrderOf_pos r
    have h2 : (addOrderOf r - 1) • r + r = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel h1, addOrderOf_nsmul_eq_zero]
    rw [eq_neg_of_add_eq_zero_left h2, sub_neg_eq_add]
    exact (mem_Ex.1 hp).2
  refine ⟨Nat.find hex, ?_, fun i hi => not_not.1 (Nat.find_min hex hi), Nat.find_spec hex⟩
  rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
  intro h
  have := Nat.find_spec hex
  rw [h, zero_smul, sub_zero] at this
  exact this (mem_Ex.1 hp).1

/-- Every point of `B` in a coset of `⟨r⟩` that `B` does not fill lies on a run. -/
theorem reach {B : Finset G} {r q : G} (hq : q ∈ B) (h : ∃ n : ℕ, q + n • r ∉ B) :
    ∃ p ∈ Ex B r, ∃ i : ℕ, q = p - i • r ∧ ∀ j ≤ i, p - j • r ∈ B := by
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at h1; exact h1 hq
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
  have hin : ∀ j ≤ m, q + j • r ∈ B := fun j hj => not_not.1 (Nat.find_min h (by omega))
  rw [hm, Nat.succ_eq_add_one, add_nsmul, one_nsmul, ← add_assoc] at h1
  refine ⟨q + m • r, mem_Ex.2 ⟨hin m le_rfl, h1⟩, m, by abel, fun j hj => ?_⟩
  have := hin (m - j) (by omega)
  convert this using 1
  have : m • r = (m - j) • r + j • r := by rw [← add_nsmul]; congr 1; omega
  rw [this]; abel

/-- `r` generates: one run. -/
theorem APish.of_one {B : Finset G} {r p : G} (hr : Gen r) (h : Ex B r = {p}) : APish B := by
  have hp : p ∈ Ex B r := by rw [h]; exact Finset.mem_singleton_self p
  obtain ⟨l, -, h1, h2⟩ := run hp
  have hle : B.card ≤ l := by
    have : B ⊆ (Finset.range l).image fun i : ℕ => p - i • r := by
      intro q hq
      obtain ⟨p', hp', i, e, hi⟩ := reach hq (by
        obtain ⟨n, hn⟩ := hr.exists (p + r - q)
        exact ⟨n, by rw [← hn, add_sub_cancel]; exact (mem_Ex.1 hp).2⟩)
      rw [h, Finset.mem_singleton] at hp'
      subst hp'
      refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, e.symm⟩
      by_contra hc
      exact h2 (hi l (by omega))
    simpa using (Finset.card_le_card this).trans Finset.card_image_le
  refine ⟨p - (B.card - 1) • r, r, hr, Or.inl fun i hi => ?_⟩
  have := h1 (B.card - 1 - i) (by omega)
  convert this using 1
  have : (B.card - 1) • r = (B.card - 1 - i) • r + i • r := by rw [← add_nsmul]; congr 1; omega
  rw [this]; abel

/-- `r` generates: two runs. -/
theorem APish.of_two {B : Finset G} {r p₁ p₂ : G} (hr : Gen r) (hne : p₁ ≠ p₂)
    (h : Ex B r = {p₁, p₂}) (hdo : Odd (Fintype.card G)) (h3 : 3 * B.card ≤ Fintype.card G)
    (hb5 : 5 ≤ B.card) (h2 : (B + B).card = 2 * B.card) (hbo : Odd B.card) : APish B := by
  have hp₁ : p₁ ∈ Ex B r := by rw [h]; simp
  have hp₂ : p₂ ∈ Ex B r := by rw [h]; simp
  obtain ⟨l₁, l1, a1, b1⟩ := run hp₁
  obtain ⟨l₂, l2, a2, b2⟩ := run hp₂
  set d := Fintype.card G with hd
  have hdpos : 0 < d := Fintype.card_pos
  have hdr : d • r = 0 := hr.card_smul
  have hle : B.card ≤ l₁ + l₂ := by
    have : B ⊆ ((Finset.range l₁).image fun i : ℕ => p₁ - i • r) ∪
        ((Finset.range l₂).image fun i : ℕ => p₂ - i • r) := by
      intro q hq
      obtain ⟨p', hp', i, e, hi⟩ := reach hq (by
        obtain ⟨n, hn⟩ := hr.exists (p₁ + r - q)
        exact ⟨n, by rw [← hn, add_sub_cancel]; exact (mem_Ex.1 hp₁).2⟩)
      rw [h, Finset.mem_insert, Finset.mem_singleton] at hp'
      rw [Finset.mem_union]
      rcases hp' with rfl | rfl
      · left
        refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, e.symm⟩
        by_contra hc
        exact b1 (hi l₁ (by omega))
      · right
        refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, e.symm⟩
        by_contra hc
        exact b2 (hi l₂ (by omega))
    refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
    exact Nat.add_le_add (by simpa using Finset.card_image_le (s := Finset.range l₁) (f := fun i : ℕ => p₁ - i • r))
      (by simpa using Finset.card_image_le (s := Finset.range l₂) (f := fun i : ℕ => p₂ - i • r))
  obtain ⟨u, rfl⟩ : ∃ u, l₁ = u + 1 := ⟨l₁ - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, l₂ = v + 1 := ⟨l₂ - 1, by omega⟩
  set a := p₁ - u • r with ha
  obtain ⟨n, hn⟩ := hr.exists (p₂ - v • r - a)
  set s := n % d with hs
  have hsr : s • r = n • r := by
    conv_rhs => rw [← Nat.div_add_mod n d, add_nsmul, mul_nsmul, hdr]
    simp [hs]
  have hsd : s < d := Nat.mod_lt _ hdpos
  have e2 : a + s • r = p₂ - v • r := by rw [hsr, ← hn, add_sub_cancel]
  have c1 : ∀ i ≤ u, a + i • r ∈ B := by
    intro i hi
    have := a1 (u - i) (by omega)
    convert this using 1
    have : u • r = (u - i) • r + i • r := by rw [← add_nsmul]; congr 1; omega
    rw [ha, this]; abel
  have c2 : ∀ j ≤ v, a + (s + j) • r ∈ B := by
    intro i hi
    have := a2 (v - i) (by omega)
    convert this using 1
    have : v • r = (v - i) • r + i • r := by rw [← add_nsmul]; congr 1; omega
    rw [add_nsmul, ← add_assoc, e2, this]; abel
  have n1 : a + (u + 1) • r ∉ B := by
    have := (mem_Ex.1 hp₁).2
    convert this using 2
    rw [ha, add_nsmul, one_nsmul]; abel
  have n2 : a + (d - 1) • r ∉ B := by
    convert b1 using 2
    have : (d - 1) • r + r = 0 := by rw [← succ_nsmul, Nat.sub_add_cancel hdpos, hdr]
    rw [eq_neg_of_add_eq_zero_left this, ha, add_nsmul, one_nsmul]; abel
  have n3 : a + (s + v + 1) • r ∉ B := by
    have := (mem_Ex.1 hp₂).2
    convert this using 2
    rw [add_nsmul, add_nsmul, one_nsmul, ← add_assoc, ← add_assoc, e2]; abel
  have hsu : u + 2 ≤ s := by
    by_contra hc
    by_cases h4 : u + 1 ≤ s + v
    · by_cases h5 : s ≤ u + 1
      · have := c2 (u + 1 - s) (by omega)
        rw [show s + (u + 1 - s) = u + 1 by omega] at this
        exact n1 this
      · omega
    · by_cases h5 : s + v = u
      · apply hne
        have h6 : p₂ = a + (s + v) • r := by rw [add_nsmul, ← add_assoc, e2]; abel
        rw [h6, h5, ha]; abel
      · exact n3 (c1 _ (by omega))
  have hsv : s + v + 2 ≤ d := by
    by_contra hc
    have := c2 (d - 1 - s) (by omega)
    rw [show s + (d - 1 - s) = d - 1 by omega] at this
    exact n2 this
  have hge : u + v + 2 ≤ B.card := by
    have := hr.count (S := B) a 0 (Finset.Icc (0 : ℤ) u ∪ Finset.Icc (s : ℤ) (s + v))
      (fun n hn => by
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hn; constructor <;> omega)
      (fun n hn => by
        rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hn
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
        rw [natCast_zsmul]
        rcases hn with hn | hn
        · exact c1 m (by omega)
        · have := c2 (m - s) (by omega)
          rwa [show s + (m - s) = m by omega] at this)
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro n h7 h8; rw [Finset.mem_Icc] at h7 h8; omega),
      Int.card_Icc, Int.card_Icc] at this
    omega
  exact two_arcs hr hdo h3 hb5 h2 (by omega) hbo hsu hsv c1 c2

/-- A coset without a stopping point is full. -/
theorem Fib_full {B : Finset G} {r : G} {γ : G ⧸ AddSubgroup.zmultiples r}
    (hγ : γ ∈ Im (AddSubgroup.zmultiples r) B)
    (h : ∀ p ∈ Ex B r, QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p ≠ γ) :
    (Fib (AddSubgroup.zmultiples r) B γ).card = (fs (AddSubgroup.zmultiples r)).card := by
  refine le_antisymm (card_fib_le _ _ _) ?_
  obtain ⟨q, hq⟩ := Fib_nonempty hγ
  rw [mem_Fib] at hq
  have hall : ∀ n : ℕ, q + n • r ∈ B := by
    intro n
    by_contra hn
    obtain ⟨p, hp, i, e, -⟩ := reach hq.1 ⟨n, hn⟩
    refine h p hp ?_
    rw [← hq.2, mk_eq, e, sub_sub_cancel]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples r) i
  refine Finset.card_le_card_of_injOn (fun x => q + x) ?_ (fun x _ y _ e => add_right_injective q e)
  intro x hx
  have hx := mem_fs.1 hx
  rw [← mem_multiples_iff_mem_zmultiples] at hx
  obtain ⟨n, rfl⟩ := (AddSubmonoid.mem_multiples_iff x r).1 hx
  exact mem_Fib.2 ⟨hall n, by rw [← hq.2, mk_eq]; simp⟩

/-- A coset with one stopping point `p` is a run ending in `p`. -/
theorem Fib_run {B : Finset G} {r p : G} (hp : p ∈ Ex B r)
    (h : ∀ p' ∈ Ex B r, QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p' =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p → p' = p) :
    ∀ i < (Fib (AddSubgroup.zmultiples r) B
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p)).card, p - i • r ∈ B := by
  obtain ⟨l, -, h1, h2⟩ := run hp
  intro i hi
  refine h1 i (hi.trans_le ?_)
  have : Fib (AddSubgroup.zmultiples r) B (QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p) ⊆
      (Finset.range l).image fun i : ℕ => p - i • r := by
    intro q hq
    rw [mem_Fib] at hq
    have hx := mk_eq.1 hq.2.symm
    have hx2 := AddSubgroup.add_mem _ hx (AddSubgroup.mem_zmultiples r)
    rw [← mem_multiples_iff_mem_zmultiples] at hx2
    obtain ⟨n, hn⟩ := (AddSubmonoid.mem_multiples_iff _ r).1 hx2
    obtain ⟨p', hp', i, e, hi'⟩ := reach hq.1 ⟨n, by
      rw [hn, show q + (p - q + r) = p + r by abel]; exact (mem_Ex.1 hp).2⟩
    have := h p' hp' (by
      rw [← hq.2, mk_eq, e, sub_sub_cancel]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples r) i)
    subst this
    refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, e.symm⟩
    by_contra hc
    exact h2 (hi' l (by omega))
  simpa using (Finset.card_le_card this).trans Finset.card_image_le
end
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false

theorem card_fs_zmultiples {G : Type*} [AddCommGroup G] [Fintype G] (r : G) :
    (fs (AddSubgroup.zmultiples r)).card = addOrderOf r := by
  rw [card_fs, Nat.card_zmultiples]

theorem one_lt_zmultiples {G : Type*} [AddCommGroup G] [Fintype G] {r : G} (hr : r ≠ 0) :
    1 < (fs (AddSubgroup.zmultiples r)).card := by
  rw [card_fs_zmultiples]
  have h1 := addOrderOf_pos r
  have h2 : addOrderOf r ≠ 1 := fun h => hr (AddMonoid.addOrderOf_eq_one_iff.1 h)
  omega

theorem gen_of_top {G : Type*} [AddCommGroup G] [Fintype G] {r : G}
    (h : AddSubgroup.zmultiples r = ⊤) : Gen r := by
  have := card_fs_zmultiples r
  rw [h, card_fs, AddSubgroup.card_top, Nat.card_eq_fintype_card] at this
  exact this.symm

section
variable {k d : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [IsAddCyclic G] {B : Finset G}

/-- All stopping points lie in one coset of `⟨r⟩`. -/
theorem pair_one_coset (IH : ∀ d' < d, Claim (k + 2) d') (hd : Fintype.card G = d)
    (h0 : (0 : G) ∉ hf B (k + 2)) (hap : Aper (hf B (k + 2))) (hb : 1 ≤ B.card)
    (hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d) {r p : G} (hr : r ≠ 0)
    (hp : p ∈ Ex B r) (htop : AddSubgroup.zmultiples r ≠ ⊤)
    (h : ∀ p' ∈ Ex B r, QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p' =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p) : Good (k + 2) d B.card := by
  refine holes IH hd h0 hap hb hstar (AddSubgroup.zmultiples r)
    (fun h => hr (AddSubgroup.zmultiples_eq_bot.1 h)) htop ?_
  set R := AddSubgroup.zmultiples r with hR
  rw [card_add_fs]
  change (Im R B).card * _ + 1 ≤ _
  have hγ : QuotientAddGroup.mk' R p ∈ Im R B := Finset.mem_image_of_mem _ (mem_Ex.1 hp).1
  have hsum : B.card = ∑ γ ∈ Im R B, (Fib R B γ).card :=
    Finset.card_eq_sum_card_image (QuotientAddGroup.mk' R) B
  have q1 := Finset.sum_erase_add _ (fun γ => (Fib R B γ).card) hγ
  have q2 := Finset.card_nsmul_le_sum ((Im R B).erase (QuotientAddGroup.mk' R p))
    (fun γ => (Fib R B γ).card) (fs R).card (fun γ hγ' => by
      rw [Finset.mem_erase] at hγ'
      exact (Fib_full hγ'.2 fun p' hp' e => hγ'.1 (by rw [← e, h p' hp'])).ge)
  rw [Finset.card_erase_of_mem hγ, smul_eq_mul, Nat.sub_mul] at q2
  have q3 := (Fib_nonempty hγ).card_pos
  omega

theorem pair_one (IH : ∀ d' < d, Claim (k + 2) d') (hd : Fintype.card G = d)
    (h0 : (0 : G) ∉ hf B (k + 2)) (hap : Aper (hf B (k + 2))) (hb : 1 ≤ B.card)
    (hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d) {r p : G} (hr : r ≠ 0)
    (hp : Ex B r = {p}) : Good (k + 2) d B.card := by
  by_cases htop : AddSubgroup.zmultiples r = ⊤
  · exact absurd ((APish.of_one (gen_of_top htop) hp).zero hd hb hstar) h0
  · refine pair_one_coset IH hd h0 hap hb hstar hr (p := p) (by rw [hp]; simp) htop ?_
    intro p' hp'
    rw [hp, Finset.mem_singleton] at hp'
    rw [hp']

theorem odd_nsmul_two {G : Type*} [AddCommGroup G] [Fintype G] (hdo : Odd (Fintype.card G)) {x : G}
    (h : 2 • x = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hdo
  have h1 : Fintype.card G • x = 0 := card_nsmul_eq_zero
  rw [hm, add_nsmul, mul_nsmul, h, smul_zero, zero_add, one_nsmul] at h1
  exact h1

/-- Two stopping points, in the last case `d = h|B|`. -/
theorem pair_two (IH : ∀ d' < d, Claim (k + 2) d') (hd : Fintype.card G = d)
    (h0 : (0 : G) ∉ hf B (k + 2)) (hap : Aper (hf B (k + 2))) (hb5 : 5 ≤ B.card)
    (hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d) (hk : 1 ≤ k)
    (hdb : d = (k + 2) * B.card) (hdo : Odd d) (h2 : (B + B).card = 2 * B.card)
    {r p₁ p₂ : G} (hr : r ≠ 0) (hne : p₁ ≠ p₂)
    (hp : Ex B r = {p₁, p₂}) : Good (k + 2) d B.card := by
  have hko : Odd (k + 2) := (Nat.odd_mul.1 (hdb ▸ hdo)).1
  have hbo : Odd B.card := (Nat.odd_mul.1 (hdb ▸ hdo)).2
  by_cases htop : AddSubgroup.zmultiples r = ⊤
  · refine absurd ((APish.of_two (gen_of_top htop) hne hp (hd ▸ hdo) ?_ hb5 h2 hbo).zero hd
      (by omega) hstar) h0
    rw [hd, hdb]; exact Nat.mul_le_mul_right _ (by omega)
  have hp₁ : p₁ ∈ Ex B r := by rw [hp]; simp
  have hp₂ : p₂ ∈ Ex B r := by rw [hp]; simp
  by_cases hsame : QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p₂ =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p₁
  · refine pair_one_coset IH hd h0 hap (by omega) hstar hr hp₁ htop ?_
    intro p' hp'
    rw [hp, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · rfl
    · exact hsame
  have run1 := Fib_run hp₁ (by
    intro p' hp' e
    rw [hp, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · rfl
    · exact absurd e hsame)
  have run2 := Fib_run hp₂ (by
    intro p' hp' e
    rw [hp, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · exact absurd e.symm hsame
    · rfl)
  have hm1 := one_lt_zmultiples hr
  have hfull : ∀ γ ∈ Im (AddSubgroup.zmultiples r) B,
      γ ≠ QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p₁ →
      γ ≠ QuotientAddGroup.mk' (AddSubgroup.zmultiples r) p₂ →
      (Fib (AddSubgroup.zmultiples r) B γ).card = (fs (AddSubgroup.zmultiples r)).card := by
    intro γ hγ h1 h2
    refine Fib_full hγ fun p' hp' e => ?_
    rw [hp, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · exact h1 e.symm
    · exact h2 e.symm
  have hrR : r ∈ AddSubgroup.zmultiples r := AddSubgroup.mem_zmultiples r
  have hRmul : ∀ x ∈ AddSubgroup.zmultiples r, ∃ i < (fs (AddSubgroup.zmultiples r)).card,
      x + i • r = 0 := by
    intro x hx
    have hx := AddSubgroup.neg_mem _ hx
    rw [← mem_multiples_iff_mem_zmultiples] at hx
    obtain ⟨n, hn⟩ := (AddSubmonoid.mem_multiples_iff _ r).1 hx
    rw [card_fs_zmultiples]
    refine ⟨n % addOrderOf r, Nat.mod_lt _ (addOrderOf_pos r), ?_⟩
    rw [mod_addOrderOf_nsmul, hn, add_neg_cancel]
  have hDf : Nat.card (G ⧸ AddSubgroup.zmultiples r) * (fs (AddSubgroup.zmultiples r)).card =
      Fintype.card G := by
    rw [card_fs, ← Nat.card_eq_fintype_card]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm
  have hmr : ∀ x ∈ AddSubgroup.zmultiples r, (fs (AddSubgroup.zmultiples r)).card • x = 0 := by
    intro x hx
    rw [card_fs_zmultiples]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_of_mem_zmultiples hx)
  generalize AddSubgroup.zmultiples r = R at *
  have : Fintype (G ⧸ R) := Fintype.ofFinite _
  set γ₁ := QuotientAddGroup.mk' R p₁ with hγ₁
  set γ₂ := QuotientAddGroup.mk' R p₂ with hγ₂
  set m := (fs R).card with hm
  set s₁ := (Fib R B γ₁).card with hs₁
  set s₂ := (Fib R B γ₂).card with hs₂
  have i1 : γ₁ ∈ Im R B := Finset.mem_image_of_mem _ (mem_Ex.1 hp₁).1
  have i2 : γ₂ ∈ Im R B := Finset.mem_image_of_mem _ (mem_Ex.1 hp₂).1
  have i2' : γ₂ ∈ (Im R B).erase γ₁ := Finset.mem_erase.2 ⟨hsame, i2⟩
  have hsum : B.card = ∑ γ ∈ Im R B, (Fib R B γ).card :=
    Finset.card_eq_sum_card_image (QuotientAddGroup.mk' R) B
  obtain ⟨n, hn⟩ : ∃ n, (Im R B).card = n + 2 := by
    have : 1 < (Im R B).card := Finset.one_lt_card.2 ⟨_, i1, _, i2, Ne.symm hsame⟩
    exact ⟨(Im R B).card - 2, by omega⟩
  have hbs : B.card = n * m + s₁ + s₂ := by
    have q1 := Finset.sum_erase_add _ (fun γ => (Fib R B γ).card) i1
    have q2 := Finset.sum_erase_add _ (fun γ => (Fib R B γ).card) i2'
    have q3 : ∑ γ ∈ ((Im R B).erase γ₁).erase γ₂, (Fib R B γ).card = n * m := by
      rw [Finset.sum_congr rfl (fun γ hγ => hfull γ
        (Finset.mem_erase.1 (Finset.mem_erase.1 hγ).2).2
        (Finset.mem_erase.1 (Finset.mem_erase.1 hγ).2).1 (Finset.mem_erase.1 hγ).1),
        Finset.sum_const, Finset.card_erase_of_mem i2', Finset.card_erase_of_mem i1, hn,
        smul_eq_mul]
      rfl
    omega
  have hs1p : 1 ≤ s₁ := (Fib_nonempty i1).card_pos
  have hs2p : 1 ≤ s₂ := (Fib_nonempty i2).card_pos
  have hnm : (n + 2) * m = n * m + 2 * m := by ring
  have hol : (B + fs R).card = n * m + 2 * m := by
    rw [card_add_fs, ← hnm, ← hn]; rfl
  have hDd : Fintype.card (G ⧸ R) * m = d := by rw [← hd, ← hDf, Nat.card_eq_fintype_card]
  have hmo : Odd m := (Nat.odd_mul.1 (hDd ▸ hdo)).2
  have hDo : Odd (Fintype.card (G ⧸ R)) := (Nat.odd_mul.1 (hDd ▸ hdo)).1
  rcases Nat.lt_trichotomy (s₁ + s₂) m with hlt | heq | hgt
  rotate_left
  · exact holesF IH hd h0 ⟨p₁, (mem_Ex.1 hp₁).1⟩ R hm1 hmo (by omega)
  · refine holes IH hd h0 hap (by omega) hstar R ?_ htop (by omega)
    rintro rfl
    rw [hm, card_fs, AddSubgroup.card_bot] at hm1
    omega
  -- now `s₁ + s₂ < m`
  have h1m : (n + 1) * m = n * m + m := by ring
  by_cases z1 : (0 : G ⧸ R) ∉ hf ((Im R B).erase γ₁) (k + 2)
  · refine Good.of_quot IH hd hm1 _ z1 ?_
    rw [Finset.card_erase_of_mem i1, hn, show n + 2 - 1 = n + 1 by omega]; change _ ≤ (n + 1) * m; omega
  by_cases z2 : (0 : G ⧸ R) ∉ hf ((Im R B).erase γ₂) (k + 2)
  · refine Good.of_quot IH hd hm1 _ z2 ?_
    rw [Finset.card_erase_of_mem i2, hn, show n + 2 - 1 = n + 1 by omega]; change _ ≤ (n + 1) * m; omega
  exfalso
  push Not at z1 z2
  have const : ∀ γ γ', (∀ e ∈ (Im R B).erase γ, e ≠ γ' → (Fib R B e).card = m) →
      (0 : G ⧸ R) ∈ hf ((Im R B).erase γ) (k + 2) → (k + 2) • γ' = 0 := by
    intro γ γ' hf' h
    rcases hf_split {γ'} h with h | ⟨j, hj, u, hu, e, he, hne, h⟩
    · exact (hf_singleton h).symm
    · exfalso
      obtain rfl : j = k + 1 := by omega
      obtain ⟨w, hw, q, hq, rfl⟩ := mem_hf_succ.1 hu
      rw [Finset.mem_singleton] at hne
      refine noFib h0 (γ := q) (γ' := e) ?_ (hf_mono (Finset.erase_subset _ _) _ hw) h
      have := (Fib_nonempty (Finset.mem_erase.1 hq).2).card_pos
      rw [hf' e he hne]; omega
  have t1 : (k + 2) • γ₁ = 0 := const γ₂ γ₁ (fun e he hne =>
    hfull e (Finset.mem_erase.1 he).2 hne (Finset.mem_erase.1 he).1) z2
  have t2 : (k + 2) • γ₂ = 0 := const γ₁ γ₂ (fun e he hne =>
    hfull e (Finset.mem_erase.1 he).2 (Finset.mem_erase.1 he).1 hne) z1
  -- runs are short
  have short : ∀ (p : G) (s : ℕ), 1 ≤ s → (k + 2) • QuotientAddGroup.mk' R p = 0 →
      (∀ i < s, p - i • r ∈ B) → (k + 2) * (s - 1) + 2 ≤ m := by
    intro p s hs hp hi
    by_contra hc
    have hR : (k + 2) • (p - (s - 1) • r) ∈ R := by
      rw [smul_sub]
      refine R.sub_mem ?_ (R.nsmul_mem (R.nsmul_mem hrR _) _)
      rw [← map_nsmul, ← map_zero (QuotientAddGroup.mk' R), mk_eq, sub_zero] at hp
      exact hp
    obtain ⟨i, him, hi0⟩ := hRmul _ hR
    refine h0 ?_
    rw [← hi0]
    refine hf_range (m := s - 1) (fun j hj => ?_) _ i (by omega)
    have := hi (s - 1 - j) (by omega)
    convert this using 1
    have : (s - 1) • r = (s - 1 - j) • r + j • r := by rw [← add_nsmul]; congr 1; omega
    rw [this]; abel
  have u1 := short p₁ s₁ hs1p t1 run1
  have u2 := short p₂ s₂ hs2p t2 run2
  -- `D = h n + t` with `t m = h (s₁ + s₂)`
  set D := Fintype.card (G ⧸ R) with hD
  have hDm : D * m = (k + 2) * n * m + (k + 2) * (s₁ + s₂) := by
    rw [hDd, hdb, hbs]; ring
  have hDn : (k + 2) * n < D := by
    by_contra hc
    have h3 := Nat.mul_le_mul_right m (Nat.le_of_not_lt hc)
    have : 0 < (k + 2) * (s₁ + s₂) := by positivity
    omega
  obtain ⟨t, ht⟩ : ∃ t, D = (k + 2) * n + t := ⟨D - (k + 2) * n, by omega⟩
  have htm : t * m = (k + 2) * (s₁ + s₂) := by
    rw [ht, Nat.add_mul] at hDm; omega
  have tkill : ∀ γ : G ⧸ R, (k + 2) • γ = 0 → t • γ = 0 := by
    intro γ h
    have h1 : D • γ = 0 := card_nsmul_eq_zero
    rwa [ht, add_nsmul, mul_nsmul, h, smul_zero, zero_add] at h1
  have ht3 : 3 ≤ t := by
    have hη : t • (γ₁ - γ₂) = 0 := by rw [smul_sub, tkill _ t1, tkill _ t2, sub_zero]
    have h4 := addOrderOf_dvd_iff_nsmul_eq_zero.2 hη
    have h5 : Odd (addOrderOf (γ₁ - γ₂)) := hDo.of_dvd_nat addOrderOf_dvd_card
    have h6 : addOrderOf (γ₁ - γ₂) ≠ 1 := fun h =>
      hsame (sub_eq_zero.1 (AddMonoid.addOrderOf_eq_one_iff.1 h)).symm
    have h7 := Nat.le_of_dvd (by omega) h4
    obtain ⟨j, hj⟩ := h5
    omega
  have e1 : (k + 2) * s₁ = (k + 2) * (s₁ - 1) + (k + 2) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e2 : (k + 2) * s₂ = (k + 2) * (s₂ - 1) + (k + 2) := by
    rw [← Nat.mul_succ]; congr 1; omega
  have e3 : 3 * m ≤ t * m := Nat.mul_le_mul_right _ ht3
  have e4 : (k + 2) * (s₁ + s₂) = (k + 2) * s₁ + (k + 2) * s₂ := by ring
  have bd : ∀ s, 1 ≤ s → (k + 2) * (s - 1) + 2 ≤ m → s ≤ 2 := by
    intro s hs h
    by_contra hc
    have := Nat.mul_le_mul_left (k + 2) (by omega : 2 ≤ s - 1)
    omega
  have b1 := bd s₁ hs1p u1
  have b2 := bd s₂ hs2p u2
  by_cases hbig : s₁ = 1 ∧ s₂ = 1
  · -- `h p₁ = 0`
    have h3 := tkill _ t1
    rw [hγ₁, ← map_nsmul, ← map_zero (QuotientAddGroup.mk' R), mk_eq, sub_zero] at h3
    have h4 := hmr _ h3
    rw [← mul_nsmul, htm, hbig.1, hbig.2, show 1 + 1 = 2 by rfl, mul_nsmul] at h4
    have h5 := odd_nsmul_two (hd ▸ hdo) h4
    exact h0 (h5 ▸ hf_const (mem_Ex.1 hp₁).1 (k + 2))
  · have hkm : k + 4 ≤ m := by
      by_cases h5 : s₁ = 1
      · have : s₂ = 2 := by omega
        rw [this] at u2; omega
      · have : s₁ = 2 := by omega
        rw [this] at u1; omega
    obtain ⟨m', hm'⟩ := hmo
    have h6 : (k + 2) * (s₁ + s₂) ≤ (k + 2) * 4 := Nat.mul_le_mul_left _ (by omega)
    have h7 : t = 3 := by
      by_contra hc
      have := Nat.mul_le_mul_right m (by omega : 4 ≤ t)
      omega
    rw [h7] at htm
    have h8 : s₁ + s₂ = 3 ∨ s₁ + s₂ = 4 := by omega
    rcases h8 with h8 | h8 <;> rw [h8] at htm <;> omega
end
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false

/-- A short relation between `p` and `q` in a group of odd order. -/
theorem rel3 {G : Type*} [AddCommGroup G] {p q : G} (h2 : ∀ x : G, 2 • x = 0 → x = 0)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) {a b : ℤ} (ha : |a| ≤ 3) (hb : |b| ≤ 3)
    (hab : |a + b| ≤ 3) (hne : ¬ (a = 0 ∧ b = 0)) (h : a • p + b • q = 0) :
    q = 2 • p ∨ p = 2 • q ∨ p + q = 0 ∨ 3 • p = 0 ∨ 3 • q = 0 ∨ 3 • (p - q) = 0 ∨
    q = 3 • p ∨ p = 3 • q ∨ 3 • p = 2 • q ∨ 3 • q = 2 • p ∨ q = -(2 • p) ∨ p = -(2 • q) := by
  have hp2 : 2 • p ≠ 0 := fun h => hp (h2 _ h)
  have hq2 : 2 • q ≠ 0 := fun h => hq (h2 _ h)
  have hpq2 : 2 • (p - q) ≠ 0 := fun h => hpq (sub_eq_zero.1 (h2 _ h))
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hcon
  rw [abs_le] at ha hb hab
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨c1, c2⟩ := hab
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | exact absurd ⟨rfl, rfl⟩ hne
    | exact hp (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact hp (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact hq (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact hq (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact hpq (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact hpq (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact hp2 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact hp2 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact hq2 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact hq2 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact hpq2 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact hpq2 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n1 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n1 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n2 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n2 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n3 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n3 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n4 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n4 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n5 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n5 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n6 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n6 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n7 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n7 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n8 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n8 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n9 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n9 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n10 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n10 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n11 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n11 (by linear_combination (norm := module) (-1 : ℤ) • h)
    | exact n12 (by linear_combination (norm := module) (1 : ℤ) • h)
    | exact n12 (by linear_combination (norm := module) (-1 : ℤ) • h)

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem gen_of_coset {B : Finset G} (hgen : ∀ (L : AddSubgroup G) (c : G), (∀ x ∈ B, x - c ∈ L) → L = ⊤)
    {a δ : G} (h : ∀ x ∈ B, ∃ n : ℕ, x = a + n • δ) : Gen δ := by
  refine gen_of_top (hgen _ a fun x hx => ?_)
  obtain ⟨n, rfl⟩ := h x hx
  rw [add_sub_cancel_left]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples δ) n

/-- Three elements with a relation. -/
theorem three_order {B : Finset G} (hd9 : 9 ≤ Fintype.card G)
    (hgen : ∀ (L : AddSubgroup G) (c : G), (∀ x ∈ B, x - c ∈ L) → L = ⊤) {u v w : G}
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) (hall : ∀ t ∈ B, t = u ∨ t = v ∨ t = w)
    (huv : u ≠ v) (h : 3 • (u - v) = 0) :
    ∃ H : AddSubgroup G, (fs H).card = 3 ∧ (B + fs H).card = 6 := by
  have h3 : (fs (AddSubgroup.zmultiples (u - v))).card = 3 := by
    rw [card_fs_zmultiples]
    have h1 := addOrderOf_dvd_iff_nsmul_eq_zero.2 h
    rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h2 | h2
    · exact absurd (sub_eq_zero.1 (AddMonoid.addOrderOf_eq_one_iff.1 h2)) huv
    · exact h2
  have hmem : u - v ∈ AddSubgroup.zmultiples (u - v) := AddSubgroup.mem_zmultiples _
  refine ⟨AddSubgroup.zmultiples (u - v), h3, ?_⟩
  generalize AddSubgroup.zmultiples (u - v) = H at *
  have hle : (Im H B).card ≤ 2 := by
    have : Im H B ⊆ {QuotientAddGroup.mk' H v, QuotientAddGroup.mk' H w} := by
      intro γ hγ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hγ
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hall t ht with rfl | rfl | rfl
      · left; exact mk_eq.2 hmem
      · left; rfl
      · right; rfl
    exact (Finset.card_le_card this).trans Finset.card_le_two
  have hge : 2 ≤ (Im H B).card := by
    by_contra hc
    have := hgen H v fun x hx => mk_eq.1 (Finset.card_le_one.1 (show (Im H B).card ≤ 1 by omega) _
      (Finset.mem_image_of_mem (QuotientAddGroup.mk' H) hx) _
      (Finset.mem_image_of_mem (QuotientAddGroup.mk' H) hv))
    rw [this, card_fs, AddSubgroup.card_top, Nat.card_eq_fintype_card] at h3
    omega
  rw [card_add_fs, h3]
  change (Im H B).card * 3 = 6
  omega

theorem three_ap {B : Finset G} (hB : B.card = 3)
    (hgen : ∀ (L : AddSubgroup G) (c : G), (∀ x ∈ B, x - c ∈ L) → L = ⊤) {u v w δ : G}
    (hu : u ∈ B) (hv : v ∈ B) (hw : w ∈ B) (hall : ∀ t ∈ B, t = u ∨ t = v ∨ t = w)
    (h : (v = u + 1 • δ ∧ w = u + 2 • δ) ∨ (v = u + 1 • δ ∧ w = u + 3 • δ) ∨
      (v = u + 2 • δ ∧ w = u + 3 • δ)) : APish B := by
  have hu0 : u = u + 0 • δ := by simp
  have hG : Gen δ := by
    refine gen_of_coset hgen (a := u) fun t ht => ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hall t ht with e | e | e <;> rw [e]
    all_goals first
      | exact ⟨0, hu0⟩
      | exact ⟨_, h1⟩
      | exact ⟨_, h2⟩
  rw [hu0] at hu
  refine ⟨u, δ, hG, ?_⟩
  rw [hB]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at hv <;> rw [h2] at hw
  · left
    intro i hi
    have : i ≤ 2 := by omega
    interval_cases i <;> assumption
  · right
    refine ⟨le_rfl, 2, by norm_num, by norm_num, fun i hi hne => ?_⟩
    interval_cases i <;> first | assumption | exact absurd rfl hne
  · right
    refine ⟨le_rfl, 1, by norm_num, by norm_num, fun i hi hne => ?_⟩
    interval_cases i <;> first | assumption | exact absurd rfl hne

set_option maxHeartbeats 2000000 in
theorem three {B : Finset G} (hdo : Odd (Fintype.card G)) (hd9 : 9 ≤ Fintype.card G)
    (hB : B.card = 3) (h9 : (hf B 3).card ≤ 9)
    (hgen : ∀ (L : AddSubgroup G) (c : G), (∀ x ∈ B, x - c ∈ L) → L = ⊤) :
    APish B ∨ ∃ H : AddSubgroup G, (fs H).card = 3 ∧ (B + fs H).card = 6 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hBe⟩ := Finset.card_eq_three.1 hB
  have hx : x ∈ B := by rw [hBe]; simp
  have hy : y ∈ B := by rw [hBe]; simp
  have hz : z ∈ B := by rw [hBe]; simp
  have hall : ∀ t ∈ B, t = x ∨ t = y ∨ t = z := by intro t ht; rw [hBe] at ht; simpa using ht
  let I : Finset (ℕ × ℕ) := (Finset.range 4 ×ˢ Finset.range 4).filter fun p => p.1 + p.2 ≤ 3
  have hI : I.card = 10 := by rfl
  obtain ⟨⟨i, j⟩, hij, ⟨i', j'⟩, hij', hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := I) (t := hf B 3) (by omega) (f := fun p => p.1 • x + p.2 • y + (3 - p.1 - p.2) • z) (by
      rintro ⟨i, j⟩ hij
      have hij : i + j ≤ 3 := (Finset.mem_filter.1 hij).2
      have := hf_add (hf_add (hf_const hx i) (hf_const hy j)) (hf_const hz (3 - i - j))
      rwa [show i + j + (3 - i - j) = 3 by omega] at this)
  have hij : i + j ≤ 3 := (Finset.mem_filter.1 hij).2
  have hij' : i' + j' ≤ 3 := (Finset.mem_filter.1 hij').2
  simp only at e
  have ex : ∀ i j : ℕ, i + j ≤ 3 → i • x + j • y + (3 - i - j) • z =
      3 • z + (i : ℤ) • (x - z) + (j : ℤ) • (y - z) := by
    intro i j h
    have h1 : 3 • z = i • z + j • z + (3 - i - j) • z := by
      rw [← add_nsmul, ← add_nsmul]; congr 1; omega
    rw [h1, natCast_zsmul, natCast_zsmul, smul_sub, smul_sub]; abel
  rw [ex i j hij, ex i' j' hij'] at e
  have rel : ((i : ℤ) - i') • (x - z) + ((j : ℤ) - j') • (y - z) = 0 := by
    linear_combination (norm := module) (1 : ℤ) • e
  have hc := rel3 (p := x - z) (q := y - z) (fun x h => odd_nsmul_two hdo h) (sub_ne_zero.2 hxz)
    (sub_ne_zero.2 hyz) (fun h => hxy (sub_left_injective h)) (a := (i : ℤ) - i') (b := (j : ℤ) - j')
    (by rw [abs_le]; constructor <;> omega) (by rw [abs_le]; constructor <;> omega)
    (by rw [abs_le]; constructor <;> omega)
    (fun h => hne (by rw [Prod.mk.injEq]; constructor <;> omega)) rel
  have hzxy : ∀ t ∈ B, t = z ∨ t = x ∨ t = y := fun t ht => by have := hall t ht; tauto
  have hzyx : ∀ t ∈ B, t = z ∨ t = y ∨ t = x := fun t ht => by have := hall t ht; tauto
  have hxzy : ∀ t ∈ B, t = x ∨ t = z ∨ t = y := fun t ht => by have := hall t ht; tauto
  have hyzx : ∀ t ∈ B, t = y ∨ t = z ∨ t = x := fun t ht => by have := hall t ht; tauto
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
  · left; exact three_ap hB hgen (δ := x - z) hz hx hy hzxy (Or.inl
      ⟨by module, by linear_combination (norm := module) (1 : ℤ) • h⟩)
  · left; exact three_ap hB hgen (δ := y - z) hz hy hx hzyx (Or.inl
      ⟨by module, by linear_combination (norm := module) (1 : ℤ) • h⟩)
  · left; exact three_ap hB hgen (δ := y - z) hx hz hy hxzy (Or.inl
      ⟨by linear_combination (norm := module) (-1 : ℤ) • h, by linear_combination (norm := module) (-1 : ℤ) • h⟩)
  · right; exact three_order hd9 hgen hx hz hy hxzy hxz h
  · right; exact three_order hd9 hgen hy hz hx hyzx hyz h
  · right
    refine three_order hd9 hgen hx hy hz hall hxy ?_
    rwa [sub_sub_sub_cancel_right] at h
  · left; exact three_ap hB hgen (δ := x - z) hz hx hy hzxy (Or.inr (Or.inl
      ⟨by module, by linear_combination (norm := module) (1 : ℤ) • h⟩))
  · left; exact three_ap hB hgen (δ := y - z) hz hy hx hzyx (Or.inr (Or.inl
      ⟨by module, by linear_combination (norm := module) (1 : ℤ) • h⟩))
  · left; exact three_ap hB hgen (δ := y - x) hz hx hy hzxy (Or.inr (Or.inr
      ⟨by linear_combination (norm := module) (1 : ℤ) • h, by linear_combination (norm := module) (1 : ℤ) • h⟩))
  · left; exact three_ap hB hgen (δ := x - y) hz hy hx hzyx (Or.inr (Or.inr
      ⟨by linear_combination (norm := module) (1 : ℤ) • h, by linear_combination (norm := module) (1 : ℤ) • h⟩))
  · left; exact three_ap hB hgen (δ := x - z) hy hz hx hyzx (Or.inr (Or.inr
      ⟨by linear_combination (norm := module) (-1 : ℤ) • h, by linear_combination (norm := module) (-1 : ℤ) • h⟩))
  · left; exact three_ap hB hgen (δ := y - z) hx hz hy hxzy (Or.inr (Or.inr
      ⟨by linear_combination (norm := module) (-1 : ℤ) • h, by linear_combination (norm := module) (-1 : ℤ) • h⟩))
end
end F5
end

section
open Finset
open scoped Pointwise Classical
namespace F5
set_option linter.unusedSectionVars false
section
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem card_add_neg (X S : Finset G) : (X + -S).card = (-X + S).card := by
  rw [← Finset.card_neg (X + -S), neg_add, neg_neg]

theorem fs_neg (H : AddSubgroup G) : -(fs H) = fs H := by
  ext x; rw [Finset.mem_neg', mem_fs, mem_fs, neg_mem_iff]

theorem sub_tr {B T : Finset G} (hT : T = B ∨ T = -B) (H : AddSubgroup G) :
    (fs H + T).card = (B + fs H).card := by
  rcases hT with rfl | rfl
  · rw [add_comm]
  · rw [card_add_neg, fs_neg, add_comm]

theorem pair_tr0 (B : Finset G) {x y : G} (hxy : x ≠ y) :
    ∃ r, r ≠ 0 ∧ (({x, y} : Finset G) + B).card = (({0, r} : Finset G) + B).card := by
  refine ⟨y - x, sub_ne_zero.2 hxy.symm, ?_⟩
  have : ({x, y} : Finset G) = ({0, y - x} : Finset G).image (· + x) := by
    rw [Finset.image_insert, Finset.image_singleton, zero_add, sub_add_cancel]
  rw [this, translate_add, card_translate]

theorem pair_tr {B T : Finset G} (hT : T = B ∨ T = -B) {A : Finset G} (hA : A.card = 2) :
    ∃ r, r ≠ 0 ∧ (A + T).card = (({0, r} : Finset G) + B).card := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hA
  rcases hT with rfl | rfl
  · exact pair_tr0 _ hxy
  · obtain ⟨r, h1, h2⟩ := pair_tr0 B (fun h => hxy (neg_injective h) : -x ≠ -y)
    refine ⟨r, h1, ?_⟩
    rw [card_add_neg, ← h2]
    congr 2
    ext z
    simp only [Finset.mem_neg', Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg]

theorem hf_two (B : Finset G) : hf B 2 = B + B := by
  ext z
  rw [mem_hf_succ, Finset.mem_add]
  constructor
  · rintro ⟨u, hu, b, hb, e⟩
    obtain ⟨w, hw, c, hc, rfl⟩ := mem_hf_succ.1 hu
    rw [hf_zero, Finset.mem_singleton] at hw
    exact ⟨c, hc, b, hb, by rw [← e, hw, zero_add]⟩
  · rintro ⟨u, hu, b, hb, e⟩; exact ⟨u, hf_one hu, b, hb, e⟩

/-- `iB` and `-(jB)` are disjoint if `0 ∉ (i+j)B`. -/
theorem disj {B : Finset G} {i j : ℕ} (h0 : (0 : G) ∉ hf B (i + j)) :
    (hf B i).card + (hf B j).card ≤ Fintype.card G := by
  rw [← Finset.card_neg (hf B j), ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_univ _
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact h0 (by simpa using hf_add hx (Finset.mem_neg'.1 hx'))
end

section
variable {k d : ℕ} {G : Type} [AddCommGroup G] [Fintype G] [IsAddCyclic G] {B : Finset G}

theorem critical (IH : ∀ d' < d, Claim (k + 2) d') (hd : Fintype.card G = d)
    (h0 : (0 : G) ∉ hf B (k + 2)) (hap : Aper (hf B (k + 2))) (hb : 2 ≤ B.card)
    (hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d)
    (hgen : ∀ (L : AddSubgroup G) (c : G), (∀ x ∈ B, x - c ∈ L) → L = ⊤) :
    Good (k + 2) d B.card := by
  have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
  have hb1 : 1 ≤ B.card := by omega
  have proper : ∀ {T : Finset G} (H : AddSubgroup G), T.Nonempty →
      (fs H + T).card + 2 ≤ Fintype.card G → H ≠ ⊤ := by
    rintro T H hT h rfl
    have h1 : (fs (⊤ : AddSubgroup G)).card = Fintype.card G := by
      rw [card_fs, AddSubgroup.card_top, Nat.card_eq_fintype_card]
    have := card_le_add (X := fs (⊤ : AddSubgroup G)) hT
    omega
  by_cases hX : ∃ X, Test B X ∧ (X + B).card ≤ X.card + (B.card - 1)
  · -- a step without increment
    obtain ⟨T, hT, κ, hκ, A, hA⟩ := exists_atom hBne hX
    have hTne : T.Nonempty := by
      rcases hT with rfl | rfl
      · exact hBne
      · exact hBne.neg
    have hTc : T.card = B.card := by
      rcases hT with rfl | rfl
      · rfl
      · exact Finset.card_neg _
    rcases hA.subgroup_or_sid with ⟨H, h1, h2⟩ | hs
    · have h3 := hA.test.1
      have h4 := hA.test.2
      have h5 := hA.card
      have ht := proper H hTne (by omega)
      rw [sub_tr hT] at h2
      refine holes IH hd h0 hap hb1 hstar H ?_ ht (by omega)
      rintro rfl
      rw [card_fs, AddSubgroup.card_bot] at h1
      omega
    · by_cases ha : A.card = 2
      · obtain ⟨r, hr, h1⟩ := pair_tr hT ha
        rw [hA.card, ha, card_Ex] at h1
        rcases Nat.lt_or_ge 0 (Ex B r).card with h2 | h2
        · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (by omega : (Ex B r).card = 1)
          exact pair_one IH hd h0 hap hb1 hstar hr hp
        · -- `B + r = B`
          exfalso
          have h3 : Ex B r = ∅ := Finset.card_eq_zero.1 (by omega)
          refine hr (hap r fun s hs => ?_)
          obtain ⟨u, hu, b, hb, rfl⟩ := mem_hf_succ.1 hs
          refine mem_hf_succ.2 ⟨u, hu, b + r, ?_, (add_assoc _ _ _).symm⟩
          by_contra h4
          have : b ∈ Ex B r := mem_Ex.2 ⟨hb, h4⟩
          rw [h3] at this
          exact absurd this (Finset.notMem_empty b)
      · obtain ⟨H, h1, h2, h3⟩ := hA.first (by omega) (by omega) hs (by
          have := hA.test.1; omega)
        refine holes IH hd h0 hap hb1 hstar H ?_ h1 ?_
        · rintro rfl
          rw [card_fs, AddSubgroup.card_bot] at h2
          omega
        · rwa [add_comm T, sub_tr hT, hTc] at h3
  · -- every step has an increment
    push Not at hX
    have hle : ∀ j, 1 ≤ j → j ≤ k + 1 → (hf B j).card + B.card ≤ d := by
      intro j h1 h2
      have h3 := disj (B := B) (i := k + 1) (j := 1) h0
      have h4 : ∀ m, (hf B j).card ≤ (hf B (j + m)).card := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ih => exact ih.trans (card_le_add hBne)
      have h5 := h4 (k + 1 - j)
      rw [show j + (k + 1 - j) = k + 1 by omega] at h5
      have h6 : B.card ≤ (hf B 1).card := Finset.card_le_card fun x hx => hf_one hx
      omega
    have hge : ∀ j, 1 ≤ j → j ≤ k + 1 → j * B.card ≤ (hf B j).card := by
      intro j h1
      induction j, h1 using Nat.le_induction with
      | base => intro _; rw [one_mul]; exact Finset.card_le_card fun x hx => hf_one hx
      | succ j h1 ih =>
        intro h2
        have h3 := ih (by omega)
        have h4 := hle (j + 1) (by omega) h2
        have h5 : (hf B (j + 1)).card = (hf B j + B).card := rfl
        have h6 : B.card ≤ j * B.card := Nat.le_mul_of_pos_left _ h1
        have h7 := hX (hf B j) ⟨by omega, by omega⟩
        rw [Nat.succ_mul]; omega
    have hgle : Nat.gcd d (k + 2) ≤ k + 2 := Nat.gcd_le_right _ (by omega)
    have hdb : d = (k + 2) * B.card := by
      have h1 := hge (k + 1) (by omega) le_rfl
      have h2 := hle (k + 1) (by omega) le_rfl
      have h3 : (k + 2) * B.card = (k + 1) * B.card + B.card := by ring
      have h4 : (k + 2) * B.card = (k + 2) * (B.card - 1) + (k + 2) := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    -- `h` is odd
    have hko : Odd (k + 2) := by
      by_contra hc
      rw [Nat.not_odd_iff_even] at hc
      obtain ⟨m, hm⟩ := hc
      have h1 := hge m (by omega) (by omega)
      have h2 : Disjoint (insert 0 (hf B m)) (-(hf B m)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [Finset.mem_neg'] at hx'
        rw [hm] at h0
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [neg_zero] at hx'
          exact h0 (by simpa using hf_add hx' hx')
        · exact h0 (by simpa using hf_add hx hx')
      have h3 : (0 : G) ∉ hf B m := fun h => h0 (by rw [hm]; simpa using hf_add h h)
      have h4 := Finset.card_le_univ (insert 0 (hf B m) ∪ -(hf B m))
      rw [Finset.card_union_of_disjoint h2, Finset.card_insert_of_notMem h3, Finset.card_neg,
        hd, hdb, hm, Nat.add_mul] at h4
      omega
    obtain ⟨m, hm⟩ := hko
    have hk1 : 1 ≤ k := by omega
    rcases Nat.even_or_odd d with hde | hdo
    · refine ⟨2, hde.two_dvd, ?_⟩
      have h1 : Nat.gcd 2 (k + 2) = 1 := by
        rw [hm]; simp
      have h2 : Q (k + 2) 2 = 1 := by
        rw [Q, h1, show 2 + (k + 2) - 1 - 1 = k + 2 by omega, Nat.div_self (by omega)]
      rw [h2, one_mul, hdb, mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    have hbo : Odd B.card := (Nat.odd_mul.1 (hdb ▸ hdo)).2
    have hdG : Odd (Fintype.card G) := hd ▸ hdo
    have h3b : 3 * B.card ≤ d := by rw [hdb]; exact Nat.mul_le_mul_right _ (by omega)
    have h2B : (B + B).card = 2 * B.card := by
      have h1 := hge 2 (by omega) (by omega)
      have h2 := hge k hk1 (by omega)
      have h3 := disj (B := B) (i := k) (j := 2) h0
      rw [hd, hdb, Nat.add_mul] at h3
      rw [← hf_two]; omega
    have hodd : ∀ H : AddSubgroup G, Odd (fs H).card := by
      intro H
      rw [card_fs]
      exact hdG.of_dvd_nat (by rw [← Nat.card_eq_fintype_card]; exact H.card_addSubgroup_dvd_card)
    obtain ⟨b', hb'⟩ := hbo
    by_cases hb3 : B.card = 3
    · -- three elements
      have h9 : (hf B 3).card ≤ 9 := by
        rcases Nat.lt_or_ge k 2 with h | h
        · obtain rfl : k = 1 := by omega
          have := Finset.card_lt_univ_of_notMem h0
          rw [hd, hdb, hb3] at this
          change _ < 9 at this
          exact this.le
        · have h1 := hge (k - 1) (by omega) (by omega)
          have h2 := disj (B := B) (i := k - 1) (j := 3) (by
            rwa [show k - 1 + 3 = k + 2 by omega])
          rw [hd, hdb, hb3] at h2
          rw [hb3] at h1
          omega
      rcases three hdG (by omega) hb3 h9 hgen with h | ⟨H, h1, h2⟩
      · exact absurd (h.zero hd hb1 hstar) h0
      · exact holesF IH hd h0 hBne H (by omega) (hodd H) (by omega)
    have h2b : (B + B).card + 2 ≤ Fintype.card G := by omega
    obtain ⟨T, hT, κ, hκ, A, hA⟩ := exists_atom hBne (c := B.card) ⟨B, ⟨hb, h2b⟩, by omega⟩
    have hTc : T.card = B.card := by
      rcases hT with rfl | rfl
      · rfl
      · exact Finset.card_neg _
    have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
    have hκ' : κ = T.card := by
      have h1 := hA.test
      have h2 := hA.card
      rcases hT with rfl | rfl
      · have := hX A h1; omega
      · have h3 := h1.2
        have h4 := h1.1
        rw [card_add_neg] at h2 h3
        have := hX (-A) ⟨by rwa [Finset.card_neg], h3⟩
        rw [Finset.card_neg] at this
        omega
    subst hκ'
    have h2T : (T + T).card = 2 * T.card := by
      rcases hT with rfl | rfl
      · exact h2B
      · rw [card_add_neg, neg_neg, Finset.card_neg]; exact h2B
    rcases hA.subgroup_or_sid with ⟨H, h1, h2⟩ | hs
    · have h3 := hA.test.1
      rw [sub_tr hT] at h2
      exact holesF IH hd h0 hBne H (by omega) (hodd H) (by omega)
    · have ha := hA.last h2T (by omega) (by omega) hs
      obtain ⟨r, hr, h1⟩ := pair_tr hT ha
      rw [hA.card, ha, card_Ex] at h1
      obtain ⟨p₁, p₂, hne, hp⟩ := Finset.card_eq_two.1 (by omega : (Ex B r).card = 2)
      exact pair_two IH hd h0 hap (by omega) hstar hk1 hdb hdo h2B hr hne hp
end

/-- The upper bound for `h ≥ 2`. -/
theorem claim (k d : ℕ) : Claim (k + 2) d := by
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro G _ _ _ B hd h0
  have hdpos : 0 < d := hd ▸ Fintype.card_pos
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · exact ⟨1, one_dvd _, by simp⟩
  by_cases hap : Aper (hf B (k + 2))
  swap
  · -- periodic
    unfold Aper at hap
    push Not at hap
    obtain ⟨x, hx, hx0⟩ := hap
    have hH := one_lt_zmultiples hx0
    refine Good.of_quot IH hd hH (Im (AddSubgroup.zmultiples x) B) ?_ ?_
    · intro h
      obtain ⟨v, hv, e⟩ := hf_lift (B := B) (C := Im (AddSubgroup.zmultiples x) B)
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples x)) (fun y hy => Finset.mem_image.1 hy) h
      rw [← map_zero (QuotientAddGroup.mk' _), mk_eq, sub_zero] at e
      have e := AddSubgroup.neg_mem _ e
      rw [← mem_multiples_iff_mem_zmultiples] at e
      obtain ⟨n, hn⟩ := (AddSubmonoid.mem_multiples_iff _ x).1 e
      have : ∀ n : ℕ, v + n • x ∈ hf B (k + 2) := by
        intro n
        induction n with
        | zero => simpa using hv
        | succ n ih => rw [succ_nsmul, ← add_assoc]; exact hx _ ih
      have := this n
      rw [hn, add_neg_cancel] at this
      exact h0 this
    · change _ ≤ (B.image _).card * _
      rw [← card_add_fs]
      exact card_le_add ⟨0, mem_fs.2 (AddSubgroup.zero_mem _)⟩
  have hb1 : 1 ≤ B.card := hBne.card_pos
  have h1 := aper_card hBne _ hap
  have h2 := Finset.card_lt_univ_of_notMem h0
  rw [hd] at h2
  have hgpos : 0 < Nat.gcd d (k + 2) := Nat.gcd_pos_of_pos_left _ hdpos
  have hsucc : B.card * (k + 2) = (k + 2) * (B.card - 1) + (k + 2) := by
    rw [mul_comm, ← Nat.mul_succ]; congr 1; omega
  by_cases hsmall : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) + 1 ≤ d
  · refine ⟨d, dvd_rfl, Nat.mul_le_mul_right _ ?_⟩
    rw [Q, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hstar : (k + 2) * (B.card - 1) + Nat.gcd d (k + 2) = d := by
    obtain ⟨M, hM⟩ : Nat.gcd d (k + 2) ∣ (k + 2) * (B.card - 1) :=
      (Nat.gcd_dvd_right d (k + 2)).mul_right _
    obtain ⟨N, hN⟩ := Nat.gcd_dvd_left d (k + 2)
    generalize Nat.gcd d (k + 2) = g at *
    rw [hM] at hsmall h1 ⊢
    have h3 : M < N := by
      by_contra hc
      have := Nat.mul_le_mul_left g (Nat.le_of_not_lt hc)
      omega
    have h4 : g * (M + 1) ≤ g * N := Nat.mul_le_mul_left g h3
    rw [Nat.mul_succ] at h4
    omega
  have hb2 : 2 ≤ B.card := by
    by_contra hc
    have hb : B.card = 1 := by omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hb
    rw [hb, Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hstar
    have h3 : d ∣ k + 2 := hstar ▸ Nat.gcd_dvd_right d (k + 2)
    have h4 : (k + 2) • x = 0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (hd ▸ addOrderOf_dvd_card).trans h3
    exact h0 (h4 ▸ hf_const (Finset.mem_singleton_self x) (k + 2))
  by_cases hgen : ∀ (L : AddSubgroup G) (c : G), (∀ x ∈ B, x - c ∈ L) → L = ⊤
  · exact critical IH hd h0 hap hb2 hstar hgen
  -- `B` lies in a coset of a proper subgroup
  push Not at hgen
  obtain ⟨L, c, hL, hLt⟩ := hgen
  have : Fintype (G ⧸ L) := Fintype.ofFinite _
  have hDf := card_quot L
  rw [hd] at hDf
  have hfpos : 0 < (fs L).card := Finset.card_pos.2 ⟨0, mem_fs.2 L.zero_mem⟩
  have hD2 : 2 ≤ Fintype.card (G ⧸ L) := by
    by_contra hc
    have : 0 < Fintype.card (G ⧸ L) := Fintype.card_pos
    have h3 : Fintype.card (G ⧸ L) = 1 := by omega
    refine hLt (AddSubgroup.eq_top_of_card_eq L ?_)
    rw [← card_fs, Nat.card_eq_fintype_card, hd, ← hDf, h3, one_mul]
  have hbf : B.card ≤ (fs L).card :=
    Finset.card_le_card_of_injOn (fun x => x - c) (fun x hx => mem_fs.2 (hL x hx))
      (fun x _ y _ e => sub_left_injective e)
  have hmap : ∀ x ∈ hf B (k + 2), x - (k + 2) • c ∈ L := by
    intro x hx
    have h3 := hf_map (C := {QuotientAddGroup.mk' L c}) (QuotientAddGroup.mk' L)
      (fun x hx => Finset.mem_singleton.2 (mk_eq.2 (hL x hx))) hx
    have h4 := hf_singleton h3
    rwa [← map_nsmul, mk_eq] at h4
  by_cases hc : (k + 2) • c ∈ L
  · exfalso
    have h3 : (hf B (k + 2)).card + 1 ≤ (fs L).card := by
      have : hf B (k + 2) ⊆ (fs L).erase 0 := fun y hy =>
        Finset.mem_erase.2 ⟨fun h => h0 (h ▸ hy), mem_fs.2 (by
          have := L.add_mem (hmap y hy) hc
          rwa [sub_add_cancel] at this)⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (mem_fs.2 L.zero_mem)] at this
      omega
    have h4 := Nat.mul_le_mul_right (fs L).card hD2
    rw [hDf] at h4
    obtain ⟨N, hN⟩ := Nat.gcd_dvd_left d (k + 2)
    have h5 : k + 2 ≤ (k + 2) * (B.card - 1) := Nat.le_mul_of_pos_right _ (by omega)
    generalize Nat.gcd d (k + 2) = g at *
    have h6 : N < 2 := by
      by_contra hc
      have := Nat.mul_le_mul_left g (Nat.le_of_not_lt hc)
      omega
    interval_cases N <;> omega
  · refine ⟨Fintype.card (G ⧸ L), ⟨_, hDf.symm⟩, ?_⟩
    have hnd : ¬ Fintype.card (G ⧸ L) ∣ k + 2 := by
      intro h
      have h3 : (k + 2) • QuotientAddGroup.mk' L c = 0 := by
        rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
        exact addOrderOf_dvd_card.trans h
      rw [← map_nsmul, ← map_zero (QuotientAddGroup.mk' L), mk_eq, sub_zero] at h3
      exact hc h3
    have hgl : Nat.gcd (Fintype.card (G ⧸ L)) (k + 2) < Fintype.card (G ⧸ L) := by
      refine lt_of_le_of_ne (Nat.gcd_le_left _ (by omega)) fun h => hnd ?_
      rw [← h]; exact Nat.gcd_dvd_right _ _
    have hQ : 1 ≤ Q (k + 2) (Fintype.card (G ⧸ L)) := by
      rw [Q, Nat.le_div_iff_mul_le (by omega)]; omega
    calc B.card * Fintype.card (G ⧸ L) ≤ (fs L).card * Fintype.card (G ⧸ L) :=
          Nat.mul_le_mul_right _ hbf
      _ = d := by rw [mul_comm, hDf]
      _ ≤ _ := Nat.le_mul_of_pos_left _ hQ
end F5
end

section
open Finset
open scoped Pointwise
namespace F5

/-- `hA`: the set of all sums of `h` elements of `A`, repetitions allowed. -/
def hSum {G : Type*} [AddCommMonoid G] (h : ℕ) (A : Finset G) : Set G :=
  {x | ∃ f : Fin h → G, (∀ i, f i ∈ A) ∧ x = ∑ i, f i}

/-- The largest size of a set `A ⊆ Z_n` with `0 ∉ hA`. -/
noncomputable def tau (n h : ℕ) : ℕ :=
  sSup {c | ∃ A : Finset (ZMod n), (0 : ZMod n) ∉ hSum h A ∧ c = A.card}

theorem mem_hSum {G : Type*} [AddCommMonoid G] {h : ℕ} {A : Finset G} {x : G} :
    x ∈ hSum h A ↔ x ∈ hf A h := by
  induction h generalizing x with
  | zero => simp [hSum, hf_zero]
  | succ h ih =>
    rw [mem_hf_succ]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨∑ i : Fin h, f i.castSucc, ih.1 ⟨fun i => f i.castSucc, fun i => hf _, rfl⟩,
        f (Fin.last h), hf _, (Fin.sum_univ_castSucc f).symm⟩
    · rintro ⟨u, hu, b, hb, rfl⟩
      obtain ⟨f, hf, rfl⟩ := ih.2 hu
      refine ⟨Fin.snoc f b, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hb
        · simpa using hf i
      · rw [Fin.sum_univ_castSucc]; simp

theorem Q_cast {h c : ℕ} (hh : 0 < h) (hc : 0 < c) :
    ((Q h c : ℕ) : ℤ) = ((c : ℤ) - 1 - (Nat.gcd c h : ℕ)) / (h : ℤ) + 1 := by
  have h1 := Nat.gcd_le_left h hc
  have h2 : ((c + h - 1 - Nat.gcd c h : ℕ) : ℤ) = ((c : ℤ) - 1 - (Nat.gcd c h : ℕ)) + 1 * h := by
    omega
  rw [Q, Int.natCast_ediv, h2, Int.add_mul_ediv_right _ _ (by exact_mod_cast hh.ne')]

/-- The upper bound for every `h ≥ 1`. -/
theorem claim_all {h : ℕ} (hh : 0 < h) (d : ℕ) : Claim h d := by
  obtain _ | _ | k := h
  · omega
  · classical
    intro G _ _ _ B hd h0
    have h1 : (0 : G) ∉ B := fun h => h0 (hf_one h)
    have h2 := Finset.card_lt_univ_of_notMem h1
    refine ⟨d, dvd_rfl, Nat.mul_le_mul_right _ ?_⟩
    rw [Q, Nat.gcd_one_right, Nat.div_one]; omega
  · exact claim k d

theorem upper_set {n h : ℕ} (hn : 0 < n) (hh : 0 < h) (A : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ hSum h A) : A.card ≤ vg h n h := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, hc, h1⟩ := claim_all hh n (ZMod n) A (ZMod.card n) (fun h => h0 (mem_hSum.2 h))
  have hcpos := Nat.pos_of_dvd_of_pos hc hn
  refine le_vg hn hc ?_
  rw [vterm, ← Q_cast hh hcpos]
  obtain ⟨e, rfl⟩ := hc
  rw [Nat.mul_div_cancel_left _ hcpos]
  have : A.card * c ≤ Q h c * e * c := by rw [mul_assoc, mul_comm e]; exact h1
  exact_mod_cast Nat.le_of_mul_le_mul_right this hcpos

/-- The construction (Theorem F.6 of the book): a block of residues modulo `d`. -/
theorem lower_set {n h d : ℕ} [NeZero n] (hh : 0 < h) (hd : d ∣ n) :
    ∃ A : Finset (ZMod n), (0 : ZMod n) ∉ hSum h A ∧ Q h d * (n / d) ≤ A.card := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hgle := Nat.gcd_le_left h hdpos
  have hgpos : 0 < Nat.gcd d h := Nat.gcd_pos_of_pos_left _ hdpos
  have hQle : h * Q h d ≤ d + h - 1 - Nat.gcd d h := Nat.mul_div_le _ _
  rcases Nat.eq_zero_or_pos (Q h d) with hq | hq
  · refine ⟨∅, ?_, by rw [hq]; simp⟩
    rintro ⟨f, hf, -⟩
    exact absurd (hf ⟨0, hh⟩) (Finset.notMem_empty _)
  obtain ⟨q, hq'⟩ : ∃ q, Q h d = q + 1 := ⟨Q h d - 1, by omega⟩
  rw [hq', Nat.mul_succ] at hQle
  have hqh : q ≤ h * q := Nat.le_mul_of_pos_left _ hh
  obtain ⟨l, hl⟩ := Nat.exists_mul_mod_eq_gcd (n := h) (k := d) (by rw [Nat.gcd_comm]; omega)
  replace hl := hl.2
  rw [Nat.gcd_comm] at hl
  refine ⟨(pull n d 0 (Q h d)).image (· + (l : ZMod n)), ?_, ?_⟩
  · rintro ⟨f, hf, h0⟩
    have hx : ∀ i, ∃ x : ZMod n, x.val % d ≤ q ∧ x + (l : ZMod n) = f i := by
      intro i
      obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (hf i)
      rw [pull, Finset.mem_filter] at hx
      exact ⟨x, by omega, e⟩
    choose x hx1 hx2 using hx
    have h1 : ((∑ i, (x i).val + h * l : ℕ) : ZMod n) = 0 := by
      rw [h0]; push_cast
      simp only [← hx2, ZMod.natCast_zmod_val, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : (∑ i, (x i).val % d + Nat.gcd d h) % d = 0 := by
      have h3 := Nat.mod_eq_zero_of_dvd (hd.trans h1)
      rw [Nat.add_mod, Finset.sum_nat_mod, hl] at h3
      rw [Nat.add_mod, Nat.add_mod] at h3
      rw [Nat.add_mod]
      simpa using h3
    have h4 : ∑ i, (x i).val % d ≤ h * q := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => (x i).val % d) q (fun i _ => hx1 i)
      simpa using this
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    omega
  · rw [Finset.card_image_of_injective _ (add_left_injective _)]
    exact card_pull n d 0 (Q h d) hd (by omega)

/-- **Conjecture F.5** of Bajnok's book: for all `n, h ≥ 1` the largest `A ⊆ Z_n` with `0 ∉ hA` has
size `v_h(n,h)`. -/
theorem conjecture_F5 (n h : ℕ) (hn : 0 < n) (hh : 0 < h) : tau n h = vg h n h := by
  have : NeZero n := ⟨hn.ne'⟩
  have hbdd : BddAbove {c | ∃ A : Finset (ZMod n), (0 : ZMod n) ∉ hSum h A ∧ c = A.card} :=
    ⟨vg h n h, by rintro c ⟨A, hA, rfl⟩; exact upper_set hn hh A hA⟩
  refine le_antisymm (csSup_le' ?_) (Finset.sup_le fun d hd => ?_)
  · rintro c ⟨A, hA, rfl⟩; exact upper_set hn hh A hA
  · have hdn := Nat.dvd_of_mem_divisors hd
    obtain ⟨A, hA, h1⟩ := lower_set hh hdn
    refine le_trans ?_ (h1.trans (le_csSup hbdd ⟨A, hA, rfl⟩))
    rw [Int.toNat_le, vterm, ← Q_cast hh (Nat.pos_of_dvd_of_pos hdn hn)]
    push_cast; exact le_rfl

/-- The same statement without `sSup`: `v_h(n,h)` is the greatest element of the set of sizes. -/
theorem conjecture_F5_isGreatest (n h : ℕ) (hn : 0 < n) (hh : 0 < h) :
    IsGreatest {c | ∃ A : Finset (ZMod n), (0 : ZMod n) ∉ hSum h A ∧ c = A.card} (vg h n h) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hub : vg h n h ∈ upperBounds
      {c | ∃ A : Finset (ZMod n), (0 : ZMod n) ∉ hSum h A ∧ c = A.card} := by
    rintro c ⟨A, hA, rfl⟩; exact upper_set hn hh A hA
  refine ⟨?_, hub⟩
  rw [← conjecture_F5 n h hn hh]
  refine Nat.sSup_mem ⟨0, ∅, ?_, by simp⟩ ⟨_, hub⟩
  rintro ⟨f, hf, -⟩
  exact absurd (hf ⟨0, hh⟩) (Finset.notMem_empty _)
end F5
end

#print axioms F5.conjecture_F5
#print axioms F5.conjecture_F5_isGreatest
