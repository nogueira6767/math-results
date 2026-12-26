import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Conjecture F.22 of Bajnok's book holds

Source: B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, arXiv:1705.07444v2,
Section F.2.1 (printed page 274), Conjecture F.22:
"For all positive integers n, we have `τ±(Z_n, 3) = v_3(n, 3)`."
Here `τ±(G,h) = max { |A| : A ⊆ G, 0 ∉ h± A }` (p. 273), `h± A = { Σ λ_i a_i : Σ |λ_i| = h }`, and
`v_g(n,h) = max { (⌊(d-1-gcd(d,g))/h⌋+1)·n/d : d ∣ n }` (p. 84).

COVERS: `conjecture_F22`, the full conjecture for every `n ≥ 1`, both bounds, with no hypothesis.
The upper bound applies Kneser's theorem to `S + S`, `S = A ∪ -A`, instead of quoting the bound
`v_1` of Theorem F.6; the lower bound (Proposition F.21) is reproved with the middle-third set.

DOES NOT COVER: Conjecture F.5, the closed form of `v_3(n,3)`, or non-cyclic groups.

KNESER'S THEOREM. Mathlib v4.37.1 does not contain it (`grep -ri kneser` finds only a blog link in
`Mathlib/Combinatorics/Additive/VerySmallDoubling.lean`). It is NOT assumed here: `theorem kneser`
below proves it for every finite abelian group. The same proof is in `Kneser.lean`.
-/

open Finset
open scoped Pointwise

namespace F22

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

/-- `h± A = { Σ_{a ∈ A} λ_a a : λ_a ∈ ℤ, Σ |λ_a| = h }` (book, Notations). -/
def signedSum {G : Type*} [AddCommGroup G] (h : ℕ) (A : Finset G) : Set G :=
  {x | ∃ l : G → ℤ, ∑ a ∈ A, |l a| = (h : ℤ) ∧ x = ∑ a ∈ A, l a • a}

/-- `τ±(G,h) = max { |A| : A ⊆ G, 0 ∉ h± A }` (book, F.2.1, p. 273). -/
noncomputable def tauSigned (G : Type*) [AddCommGroup G] (h : ℕ) : ℕ :=
  sSup {c | ∃ A : Finset G, (0 : G) ∉ signedSum h A ∧ c = A.card}

/-- If `0 ∉ 3± A`, then `0 ∉ A` and no three elements of `A ∪ -A` sum to `0`. -/
theorem no_three {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (h : (0 : G) ∉ signedSum 3 A) :
    (0 : G) ∉ A ∧ ∀ x ∈ A ∪ -A, ∀ y ∈ A ∪ -A, ∀ z ∈ A ∪ -A, x + y + z ≠ 0 := by
  have h0 : (0 : G) ∉ A := by
    intro h0
    refine h ⟨fun a => if a = 0 then 3 else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single_of_mem 0 h0 (by intro b _ hb; simp [hb])]; simp
    · symm; refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a = 0 <;> simp [ha]
  refine ⟨h0, ?_⟩
  have hx0 : ∀ x ∈ A ∪ -A, x ≠ 0 := by
    rintro x hx rfl
    simp only [Finset.mem_union, Finset.mem_neg', neg_zero, or_self] at hx
    exact h0 hx
  have rep : ∀ x ∈ A ∪ -A, ∃ a ∈ A, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ x = e • a := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_neg'] at hx
    rcases hx with hx | hx
    · exact ⟨x, hx, 1, Or.inl rfl, by simp⟩
    · exact ⟨-x, hx, -1, Or.inr rfl, by simp⟩
  intro x hx y hy z hz hsum
  have hxy : x + y ≠ 0 := fun h' => hx0 z hz (by rw [h', zero_add] at hsum; exact hsum)
  have hyz : y + z ≠ 0 := fun h' => hx0 x hx (by rw [add_assoc, h', add_zero] at hsum; exact hsum)
  have hxz : x + z ≠ 0 := fun h' => hx0 y hy (by
    rw [add_right_comm, h', zero_add] at hsum; exact hsum)
  obtain ⟨a, ha, e, he, rfl⟩ := rep x hx
  obtain ⟨b, hb, f, hf, rfl⟩ := rep y hy
  obtain ⟨c, hc, g, hg, rfl⟩ := rep z hz
  have key : ∀ (a b : G) (e f : ℤ), (e = 1 ∨ e = -1) → (f = 1 ∨ f = -1) →
      e • a + f • b ≠ 0 → a = b → e = f := by
    rintro a b e f (rfl | rfl) (rfl | rfl) hne rfl <;> simp at hne ⊢
  have k1 := key a b e f he hf hxy
  have k2 := key b c f g hf hg hyz
  have k3 := key a c e g he hg hxz
  have single : ∀ a ∈ A, ∑ t ∈ A, (if t = a then (1 : ℤ) else 0) = 1 := by
    intro a ha; simp [ha]
  have singlez : ∀ a ∈ A, ∀ e : ℤ, ∑ t ∈ A, (if t = a then e else 0) • t = e • a := by
    intro a ha e
    rw [Finset.sum_eq_single_of_mem a ha (by intro b _ hb; simp [hb])]; simp
  refine h ⟨fun t => (if t = a then e else 0) + (if t = b then f else 0) +
    (if t = c then g else 0), ?_, ?_⟩
  · have : ∀ t ∈ A, |(if t = a then e else 0) + (if t = b then f else 0) +
        (if t = c then g else 0)| = (if t = a then (1 : ℤ) else 0) + (if t = b then 1 else 0) +
        (if t = c then 1 else 0) := by
      intro t _
      by_cases h1 : t = a <;> by_cases h2 : t = b <;> by_cases h3 : t = c
      · have e1 := k1 (h1.symm.trans h2); have e2 := k2 (h2.symm.trans h3)
        subst e1; subst e2
        rcases he with rfl | rfl <;> simp [h1] <;> simp_all
      · have e1 := k1 (h1.symm.trans h2)
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ← e1]
        rcases he with rfl | rfl <;> norm_num
      · have e1 := k3 (h1.symm.trans h3)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, ← e1]
        rcases he with rfl | rfl <;> norm_num
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
        rcases he with rfl | rfl <;> norm_num
      · have e1 := k2 (h2.symm.trans h3)
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ← e1]
        rcases hf with rfl | rfl <;> norm_num
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
        rcases hf with rfl | rfl <;> norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rcases hg with rfl | rfl <;> norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
      single a ha, single b hb, single c hc]
    norm_num
  · simp only [add_smul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, singlez a ha, singlez b hb, singlez c hc]
    exact hsum.symm

theorem gcd3 (d : ℕ) : (3 ∣ d ∧ Nat.gcd d 3 = 3) ∨ (¬ 3 ∣ d ∧ Nat.gcd d 3 = 1) := by
  by_cases h : 3 ∣ d
  · exact Or.inl ⟨h, Nat.gcd_eq_right h⟩
  · exact Or.inr ⟨h, ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).symm⟩

/-- Lower bound (Proposition F.21 of the book), no hypothesis needed: the elements of `Z_n` whose
residue modulo `d` lies strictly between `d/3` and `2d/3`. -/
theorem lower (n : ℕ) [NeZero n] : vg 3 n 3 ≤ tauSigned (ZMod n) 3 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine Finset.sup_le fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hfree : (0 : ZMod n) ∉ signedSum 3 (pull n d (d / 3 + 1) ((2 * d + 2) / 3)) := by
    rintro ⟨l, hl, h0⟩
    set P := pull n d (d / 3 + 1) ((2 * d + 2) / 3) with hP
    -- the relation lifts to the residues modulo `d`
    have h1 : ((∑ a ∈ P, l a * (a.val : ℤ) : ℤ) : ZMod n) = 0 := by
      rw [h0]; push_cast
      exact Finset.sum_congr rfl fun a _ => by rw [ZMod.natCast_zmod_val, zsmul_eq_mul]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : (d : ℤ) ∣ ∑ a ∈ P, l a * ((a.val % d : ℕ) : ℤ) := by
      have h3 : (d : ℤ) ∣ ∑ a ∈ P, l a * (a.val : ℤ) := (Int.natCast_dvd_natCast.2 hdn).trans h1
      have h4 : (d : ℤ) ∣ ∑ a ∈ P, l a * (a.val : ℤ) - ∑ a ∈ P, l a * ((a.val % d : ℕ) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a _ => ?_
        rw [← mul_sub]
        refine Dvd.dvd.mul_left ?_ _
        push_cast
        exact Int.dvd_self_sub_emod
      have := dvd_sub h3 h4
      rwa [sub_sub_cancel] at this
    obtain ⟨q, hq⟩ := h2
    -- parity
    have hpar : ∃ m : ℤ, ∑ a ∈ P, l a = 2 * m + 1 := by
      have h5 : (2 : ℤ) ∣ ∑ a ∈ P, |l a| - ∑ a ∈ P, l a := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a _ => ?_
        rcases abs_cases (l a) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
      rw [hl] at h5
      push_cast at h5
      exact ⟨(∑ a ∈ P, l a - 1) / 2, by omega⟩
    obtain ⟨m, hm⟩ := hpar
    -- estimate
    have hest : |∑ a ∈ P, l a * (6 * ((a.val % d : ℕ) : ℤ) - 3 * d)| < 3 * d := by
      have hb : ∀ a ∈ P, |6 * ((a.val % d : ℕ) : ℤ) - 3 * d| ≤ d - 1 := by
        intro a ha
        rw [hP, pull, Finset.mem_filter] at ha
        obtain ⟨-, h6, h7⟩ := ha
        rw [abs_le]; constructor <;> omega
      calc |∑ a ∈ P, l a * (6 * ((a.val % d : ℕ) : ℤ) - 3 * d)|
          ≤ ∑ a ∈ P, |l a * (6 * ((a.val % d : ℕ) : ℤ) - 3 * d)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ P, |l a| * (d - 1) := Finset.sum_le_sum fun a ha => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb a ha) (abs_nonneg _)
        _ = 3 * (d - 1) := by rw [← Finset.sum_mul, hl]; norm_num
        _ < 3 * d := by linarith
    have heq : ∑ a ∈ P, l a * (6 * ((a.val % d : ℕ) : ℤ) - 3 * d) =
        3 * d * (2 * q - 2 * m - 1) := by
      have : ∀ a ∈ P, l a * (6 * ((a.val % d : ℕ) : ℤ) - 3 * d) =
          6 * (l a * ((a.val % d : ℕ) : ℤ)) - 3 * d * l a := fun a _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hq, hm]
      ring
    have h8 : ∑ a ∈ P, l a * (6 * ((a.val % d : ℕ) : ℤ) - 3 * d) = 0 :=
      Int.eq_zero_of_abs_lt_dvd ⟨_, heq⟩ hest
    rw [heq] at h8
    have : (3 * (d : ℤ)) ≠ 0 := by positivity
    have := (mul_eq_zero.1 h8).resolve_left this
    omega
  have hcard := card_pull n d (d / 3 + 1) ((2 * d + 2) / 3) hdn (by omega)
  have hle : (pull n d (d / 3 + 1) ((2 * d + 2) / 3)).card ≤ tauSigned (ZMod n) 3 :=
    le_csSup ⟨n, by rintro c ⟨A, -, rfl⟩; simpa [ZMod.card] using Finset.card_le_univ A⟩
      ⟨_, hfree, rfl⟩
  refine le_trans ?_ (hcard.trans hle)
  rw [Int.toNat_le, vterm, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h3 : d = 3 * (d / 3) + d % 3 := (Nat.div_add_mod d 3).symm
  have hr : d % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize d / 3 = k at h3 ⊢
  generalize d % 3 = r at h3 hr
  subst h3
  rcases gcd3 (3 * k + r) with ⟨h, hg⟩ | ⟨h, hg⟩ <;> rw [hg] <;> interval_cases r <;> omega

theorem upper_set (n : ℕ) [NeZero n] (K : Kneser (ZMod n)) (A : Finset (ZMod n))
    (hA : (0 : ZMod n) ∉ signedSum 3 A) : A.card ≤ vg 3 n 3 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨h0, h3⟩ := no_three A hA
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  let S : Finset (ZMod n) := A ∪ -A
  have hAS : A.card ≤ S.card := Finset.card_le_card Finset.subset_union_left
  have hSne : S.Nonempty := hne.mono Finset.subset_union_left
  have hsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, Finset.mem_union, Finset.mem_neg', neg_neg] at hx ⊢
    exact hx.symm
  have h0S : (0 : ZMod n) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_neg', neg_zero, or_self]; exact h0
  obtain ⟨H, hH, hcard⟩ := K S S hSne hSne
  obtain ⟨t, ht⟩ := ncard_add_subgroup (S : Set (ZMod n)) H
  have hHpos : 0 < Nat.card H := Nat.card_pos
  -- `S + S` misses `S + H`
  have hdisj : Disjoint ((S : Set (ZMod n)) + (S : Set (ZMod n)))
      ((S : Set (ZMod n)) + (H : Set (ZMod n))) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨s, hs, k, hk, rfl⟩
    have hs' : s ∈ (S : Set (ZMod n)) + (S : Set (ZMod n)) := by
      rw [← hH]
      exact ⟨_, hx, -k, H.neg_mem hk, by simp⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hs'
    exact h3 a ha b hb _ (hsymm _ hs) (by simp)
  have hdn : Nat.card H ∣ n := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at this
  obtain ⟨d, hd⟩ := hdn
  have htot : ((S : Set (ZMod n)) + (S : Set (ZMod n))).ncard + t * Nat.card H ≤
      d * Nat.card H := by
    rw [← ht, ← Set.ncard_union_eq hdisj, mul_comm d, ← hd]
    have := Set.ncard_le_ncard (Set.subset_univ
      ((S : Set (ZMod n)) + (S : Set (ZMod n)) ∪ (S + (H : Set (ZMod n)))))
    rwa [Set.ncard_univ, Nat.card_zmod] at this
  rw [ht] at hcard
  have h1 : 3 * t ≤ d + 1 := Nat.le_of_mul_le_mul_right (by linarith) hHpos
  have hSle : S.card ≤ t * Nat.card H := by
    rw [← ht, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun x hx => ⟨x, hx, 0, H.zero_mem, add_zero x⟩
  rcases gcd3 d with ⟨h, hg⟩ | ⟨h, hg⟩
  · -- `3 ∣ d`: then `3|S| ≤ n`
    have h3S : 3 * S.card ≤ n := by
      have : 3 * t ≤ d := by omega
      have := Nat.mul_le_mul_right (Nat.card H) this
      linarith
    have h3n : 3 ∣ n := h.trans ⟨Nat.card H, hd.trans (mul_comm _ _)⟩
    rcases Nat.even_or_odd n with he | ho
    · refine le_vg hn he.two_dvd ?_
      rw [vterm, show Nat.gcd 2 3 = 1 by norm_num]
      push_cast; omega
    · obtain ⟨r, hr⟩ := even_card_of_symm ho S h0S hsymm
      have := Nat.odd_iff.1 ho
      refine le_vg hn (dvd_refl n) ?_
      rw [vterm, Nat.gcd_eq_right h3n, Nat.div_self hn]
      push_cast; omega
  · have hdpos : 0 < d := Nat.pos_of_ne_zero fun h' => h (h' ▸ dvd_zero 3)
    refine le_vg hn (d := d) ⟨Nat.card H, hd.trans (mul_comm _ _)⟩ ?_
    have hnd : n / d = Nat.card H := Nat.div_eq_of_eq_mul_left hdpos hd
    rw [vterm, hnd, hg]
    have hAt : (A.card : ℤ) ≤ (t : ℤ) * (Nat.card H : ℤ) := by exact_mod_cast hAS.trans hSle
    refine hAt.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    push_cast; omega

/-- Conjecture F.22, conditional on Kneser's theorem for `Z_n`. -/
theorem F22_of_kneser (n : ℕ) (hn : 0 < n) (K : Kneser (ZMod n)) :
    tauSigned (ZMod n) 3 = vg 3 n 3 := by
  have : NeZero n := ⟨hn.ne'⟩
  apply le_antisymm _ (lower n)
  refine csSup_le ⟨0, ∅, ?_, by simp⟩ ?_
  · rintro ⟨l, hl, -⟩; simp at hl
  · rintro c ⟨A, hA, rfl⟩
    exact upper_set n K A hA

/-- **Conjecture F.22** (p. 274): `τ±(Z_n,3) = v_3(n,3)` for every positive integer `n`. -/
theorem conjecture_F22 (n : ℕ) (hn : 0 < n) : tauSigned (ZMod n) 3 = vg 3 n 3 := by
  have : NeZero n := ⟨hn.ne'⟩
  exact F22_of_kneser n hn (kneser _)

end F22

#print axioms F22.kneser
#print axioms F22.conjecture_F22
