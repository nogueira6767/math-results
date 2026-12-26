import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The corrected formula for Conjecture D.38 (Matzke)

Source: B. Bajnok, *Additive Combinatorics: A Menu of Research Problems*, arXiv:1705.07444v2,
Section D.2.2 (printed page 189), Conjecture D.38. The conjecture is false (`D38.lean`); this file
proves the corrected formula, the second part of the theorem labelled `D38` in
`papers/sumsets/paper.tex`, following the proof given there.

Here `ρ±(Z_n,m,[0,s]) = min { |[0,s]± A| : A ⊆ Z_n, |A| = m }`, `v` is the 2-adic valuation, and
`cdiv m d = ⌈m/d⌉` (`cdiv_eq`). `signedSums`, `rho`, `v`, `cdiv` are the same as in `D38.lean`.

COVERS (no extra hypotheses):
* `rho_formula`: for all `n ≥ 1`, `s ≥ 2`, `1 ≤ m ≤ n`, `ρ±(Z_n,m,[0,s])` is the minimum over `d ∣ n`
  of `c_d`, where with `σ = ⌈m/d⌉` and `N = n/d`
  `c_d = (sσ-s+1)d` if `v(σ) ≤ v(N)`; `(sσ+1)d` if `v(σ) > v(N)`, `N` odd; `sσd` if `v(σ) > v(N)`,
  `N` even. Both bounds are proved. (`sσ-s` is subtraction in `ℕ`; `σ ≥ 1`, so nothing is lost.)
* `rho_two_mul_prime`: `ρ±(Z_{2p},4,[0,s]) = 4s` for every prime `p > 4s`, `s ≥ 2`.

DOES NOT COVER: Matzke's function `u±` and the refutation of the conjecture (see `D38.lean`),
the minimality of `n = 22`, non-cyclic groups, or the sets that attain the minimum.

KNESER'S THEOREM is not in Mathlib v4.37.1. It is NOT assumed: it is proved below (`kneser`, same
proof as in `Kneser.lean`). The lower bound uses its core `W_add`, through `kneser_aper`.
-/

open Finset
open scoped Pointwise

namespace D38

/-- `[0,s]± A = { Σ_{a ∈ A} λ_a a : λ_a ∈ ℤ, Σ |λ_a| ≤ s }` (book, Notations). -/
def signedSums {G : Type*} [AddCommGroup G] (s : ℕ) (A : Finset G) : Set G :=
  {x | ∃ l : G → ℤ, ∑ a ∈ A, |l a| ≤ (s : ℤ) ∧ x = ∑ a ∈ A, l a • a}

/-- `ρ±(Z_n, m, [0,s]) = min { |[0,s]± A| : A ⊆ Z_n, |A| = m }`. -/
noncomputable def rho (n m s : ℕ) : ℕ :=
  sInf {c | ∃ A : Finset (ZMod n), A.card = m ∧ c = (signedSums s A).ncard}

/-- `v(k)`: the exponent of the highest power of 2 dividing `k`. -/
noncomputable def v (k : ℕ) : ℕ := multiplicity 2 k

/-- `cdiv m d = ⌈m/d⌉` (see `cdiv_eq`). -/
def cdiv (m d : ℕ) : ℕ := (m + d - 1) / d

/-- `cdiv` is the ceiling of the rational quotient. -/
theorem cdiv_eq (m d : ℕ) (hd : 0 < d) : cdiv m d = ⌈(m / d : ℚ)⌉₊ := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  apply eq_of_forall_ge_iff
  intro c
  rw [Nat.ceil_le, div_le_iff₀ hd', cdiv, Nat.div_le_iff_le_mul_add_pred hd]
  constructor
  · intro h; have : m ≤ c * d := by rw [mul_comm]; omega
    exact_mod_cast this
  · intro h; have : m ≤ c * d := by exact_mod_cast h
    rw [mul_comm] at this; omega

/-- `[0,s]± A` is the `s`-fold sumset of `A ∪ -A ∪ {0}`. -/
theorem signedSums_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (s : ℕ) :
    signedSums s A = ((s • (A ∪ -A ∪ {0}) : Finset G) : Set G) := by
  induction s with
  | zero =>
    ext x
    simp only [signedSums, Set.mem_ofPred_eq, zero_nsmul, Finset.mem_coe, Finset.mem_zero]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine Finset.sum_eq_zero fun a ha => ?_
      have h1 : |l a| ≤ ∑ a ∈ A, |l a| :=
        Finset.single_le_sum (f := fun a => |l a|) (fun i _ => abs_nonneg _) ha
      have : l a = 0 := abs_eq_zero.1 (le_antisymm (by push_cast at hl; linarith) (abs_nonneg _))
      simp [this]
    · rintro rfl
      exact ⟨0, by simp⟩
  | succ s ih =>
    ext x
    rw [succ_nsmul, Finset.mem_coe, Finset.mem_add]
    -- adding `e` times the basis vector at `a`
    have key : ∀ (l : G → ℤ) (e : ℤ), ∀ a ∈ A,
        (∑ b ∈ A, (l b + if b = a then e else 0) • b = ∑ b ∈ A, l b • b + e • a) ∧
        (∑ b ∈ A, |l b + if b = a then e else 0| = ∑ b ∈ A, |l b| + (|l a + e| - |l a|)) := by
      intro l e a ha
      constructor
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
        simp [ha]
      · rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase A (fun b => |l b|) ha]
        have : ∑ b ∈ A.erase a, |l b + if b = a then e else 0| = ∑ b ∈ A.erase a, |l b| :=
          Finset.sum_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
        rw [this]; simp; ring
    constructor
    · rintro ⟨l, hl, rfl⟩
      by_cases h0 : ∀ a ∈ A, l a = 0
      · refine ⟨0, ?_, 0, by simp, ?_⟩
        · rw [← Finset.mem_coe, ← ih]; exact ⟨0, by simp⟩
        · rw [Finset.sum_eq_zero fun a ha => by simp [h0 a ha]]; simp
      · push Not at h0
        obtain ⟨a, ha, hne⟩ := h0
        push_cast at hl
        rcases lt_or_gt_of_ne hne with h | h
        · obtain ⟨k1, k2⟩ := key l 1 a ha
          refine ⟨∑ b ∈ A, (l b + if b = a then 1 else 0) • b, ?_, -a, by simp [ha], ?_⟩
          · rw [← Finset.mem_coe, ← ih]
            refine ⟨_, ?_, rfl⟩
            rw [k2, abs_of_neg h, abs_of_nonpos (by omega : l a + 1 ≤ 0)]; linarith
          · rw [k1]; simp
        · obtain ⟨k1, k2⟩ := key l (-1) a ha
          refine ⟨∑ b ∈ A, (l b + if b = a then -1 else 0) • b, ?_, a, by simp [ha], ?_⟩
          · rw [← Finset.mem_coe, ← ih]
            refine ⟨_, ?_, rfl⟩
            rw [k2, abs_of_pos h, abs_of_nonneg (by omega : 0 ≤ l a + -1)]; linarith
          · rw [k1]; simp
    · rintro ⟨y, hy, z, hz, rfl⟩
      rw [← Finset.mem_coe, ← ih] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      simp only [Finset.mem_union, Finset.mem_neg', Finset.mem_singleton] at hz
      rcases hz with (hz | hz) | hz
      · obtain ⟨k1, k2⟩ := key l 1 z hz
        refine ⟨_, ?_, by rw [k1]; simp⟩
        rw [k2]; push_cast
        have := abs_add_le (l z) 1
        rw [abs_one] at this; linarith
      · obtain ⟨k1, k2⟩ := key l (-1) (-z) hz
        refine ⟨_, ?_, by rw [k1]; simp⟩
        rw [k2]; push_cast
        have := abs_add_le (l (-z)) (-1)
        rw [abs_neg, abs_one] at this; linarith
      · exact ⟨l, by push_cast; linarith, by simp [hz]⟩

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

/-! ### Aperiodic sets and the lower bound in a cyclic group -/
section Lower
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `C` has trivial stabilizer. -/
def Aper {G : Type*} [AddCommGroup G] (C : Finset G) : Prop :=
  ∀ g, (∀ x, x + g ∈ C ↔ x ∈ C) → g = 0

omit [Fintype G] in
theorem Aper.left {A B : Finset G} (h : Aper (A + B)) : Aper A := by
  intro g hg
  apply h
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_add.1 hx
    have : x = (a - g) + b := by rw [sub_add_eq_add_sub, e, add_sub_cancel_right]
    rw [this]
    refine Finset.add_mem_add ((hg _).1 ?_) hb
    rwa [sub_add_cancel]
  · intro hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    rw [add_right_comm]
    exact Finset.add_mem_add ((hg a).2 ha) hb

/-- Kneser's theorem for an aperiodic sumset. -/
theorem kneser_aper {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (h : Aper (A + B)) :
    A.card + B.card ≤ (A + B).card + 1 := by
  obtain ⟨H, hper, hN⟩ := W_add A B hA hB
  have : fs H ⊆ {0} := by
    intro g hg
    rw [Finset.mem_singleton]
    refine h g fun x => ⟨fun hx => ?_, fun hx => hper x hx g (mem_fs.1 hg)⟩
    have := hper _ hx (-g) (H.neg_mem (mem_fs.1 hg))
    rwa [add_neg_cancel_right] at this
  have := Finset.card_le_card this
  rw [Finset.card_singleton] at this
  omega

/-- The elements with `x + x = 0`. -/
def two (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : Finset G :=
  Finset.univ.filter fun x => x + x = 0

/-- A symmetric set has the parity of its set of elements with `x = -x`. -/
theorem parity {S : Finset G} (hS : ∀ x ∈ S, -x ∈ S) : (S.card : ZMod 2) = (S ∩ two G).card := by
  have h : ∑ _x ∈ S \ two G, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun x _ => -x) (fun _ _ => by decide) ?_ ?_
      (fun x _ => neg_neg x)
    · intro x hx _ h
      rw [Finset.mem_sdiff, two, Finset.mem_filter] at hx
      exact hx.2 ⟨Finset.mem_univ _, by nth_rewrite 1 [← h]; exact neg_add_cancel x⟩
    · intro x hx
      rw [Finset.mem_sdiff, two, Finset.mem_filter] at hx ⊢
      refine ⟨hS x hx.1, fun h' => hx.2 ⟨Finset.mem_univ _, ?_⟩⟩
      have := h'.2
      rw [← neg_add, neg_eq_zero] at this
      exact this
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have := Finset.card_sdiff_add_card_inter S (two G)
  rw [← this, Nat.cast_add, h, zero_add]

theorem card_two_le [IsAddCyclic G] : (two G).card ≤ 2 := by
  have := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := 2) (by norm_num)
  simpa [two, two_nsmul] using this

theorem zero_mem_two : (0 : G) ∈ two G := by simp [two]

/-- In a group of odd order a symmetric set containing `0` has odd size. -/
theorem odd_card (hG : Odd (Fintype.card G)) {S : Finset G} (hS : ∀ x ∈ S, -x ∈ S)
    (h0 : (0 : G) ∈ S) : Odd S.card := by
  have h2 : S ∩ two G = {0} := by
    ext x
    rw [Finset.mem_inter, two, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, -, h⟩
      have h1 : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, h])
      have h3 : addOrderOf x ∣ Fintype.card G := addOrderOf_dvd_card
      rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h | h
      · exact AddMonoid.addOrderOf_eq_one_iff.1 h
      · rw [h] at h3
        exact absurd (even_iff_two_dvd.2 h3) (Nat.not_even_iff_odd.2 hG)
    · rintro rfl; simp [h0]
  have := parity hS
  rw [h2, Finset.card_singleton] at this
  exact (ZMod.natCast_eq_one_iff_odd).1 (by simpa using this)

/-- In a cyclic group, a symmetric set containing `0` has even size iff it contains every element
with `x + x = 0` and there are two of them. -/
theorem even_iff [IsAddCyclic G] {S : Finset G} (hS : ∀ x ∈ S, -x ∈ S) (h0 : (0 : G) ∈ S) :
    Even S.card ↔ (two G ⊆ S ∧ (two G).card = 2) := by
  have h1 := parity hS
  have h2 := card_two_le (G := G)
  have h3 : 0 < (S ∩ two G).card := Finset.card_pos.2 ⟨0, Finset.mem_inter.2 ⟨h0, zero_mem_two⟩⟩
  have h4 : (S ∩ two G).card ≤ (two G).card := Finset.card_le_card Finset.inter_subset_right
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, h1, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h5 := Nat.le_of_dvd h3 h
    exact ⟨Finset.inter_eq_right.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by omega)), by omega⟩
  · rintro ⟨h, h'⟩
    rw [Finset.inter_eq_right.2 h, h']

omit [Fintype G] in
theorem symm_nsmul {T : Finset G} (hT : ∀ x ∈ T, -x ∈ T) (j : ℕ) : ∀ x ∈ j • T, -x ∈ j • T := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih =>
    intro x hx
    rw [succ_nsmul] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    rw [neg_add]
    exact Finset.add_mem_add (ih a ha) (hT b hb)

omit [Fintype G] in
theorem zero_mem_nsmul' {T : Finset G} (h0 : (0 : G) ∈ T) (j : ℕ) : (0 : G) ∈ j • T := by
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul]; simpa using Finset.add_mem_add ih h0

/-- Kneser's bound for an aperiodic `s`-fold sumset. -/
theorem lower_kneser {T : Finset G} (h0 : (0 : G) ∈ T) (s : ℕ) (hs : 1 ≤ s) (h : Aper (s • T)) :
    s * T.card + 1 ≤ (s • T).card + s := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    rw [succ_nsmul] at h ⊢
    have h1 := ih h.left
    have h2 := kneser_aper ⟨0, zero_mem_nsmul' h0 s⟩ ⟨0, h0⟩ h
    rw [add_mul]; omega

/-- Lemma `sym` of the paper. -/
theorem lower_even [IsAddCyclic G] {T : Finset G} (hT : ∀ x ∈ T, -x ∈ T) (h0 : (0 : G) ∈ T)
    (he : Even T.card) (s : ℕ) (hs : 1 ≤ s) (h : Aper (s • T)) : s * T.card ≤ (s • T).card := by
  have hall : ∀ j, 1 ≤ j → Even (j • T).card := by
    intro j hj
    rw [even_iff (symm_nsmul hT j) (zero_mem_nsmul' h0 j)]
    obtain ⟨h1, h2⟩ := (even_iff hT h0).1 he
    refine ⟨h1.trans ?_, h2⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    intro x hx
    rw [succ_nsmul]
    simpa using Finset.add_mem_add (zero_mem_nsmul' h0 i) hx
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have h3 := hall (s + 1) (by omega)
    have h4 := hall s hs
    rw [succ_nsmul] at h h3 ⊢
    have h1 := ih h.left
    have h2 := kneser_aper ⟨0, zero_mem_nsmul' h0 s⟩ ⟨0, h0⟩ h
    rw [add_mul]
    obtain ⟨a, ha⟩ := h3; obtain ⟨b, hb⟩ := h4; obtain ⟨c, hc⟩ := he
    omega
end Lower

/-! ### Preimages under a surjective homomorphism -/
section Pull
variable {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup H] [Fintype H] [DecidableEq H]

def pull (f : G →+ H) (T : Finset H) : Finset G := Finset.univ.filter fun x => f x ∈ T

omit [DecidableEq G] [Fintype H] in
theorem mem_pull {f : G →+ H} {T : Finset H} {x : G} : x ∈ pull f T ↔ f x ∈ T := by simp [pull]

omit [DecidableEq G] in
theorem card_pull (f : G →+ H) (hf : Function.Surjective f) (T : Finset H) :
    (pull f T).card * Fintype.card H = Fintype.card G * T.card := by
  have key : ∀ T : Finset H, (pull f T).card =
      T.card * (Finset.univ.filter fun x => f x = 0).card := by
    intro T
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T) (fun x hx => mem_pull.1 hx),
      Finset.sum_const_nat]
    intro y hy
    obtain ⟨z, rfl⟩ := hf y
    symm
    refine Finset.card_bij (fun x _ => x + z) ?_ (fun a _ b _ h => add_right_cancel h) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      simp [mem_pull, hx.2, hy]
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨x - z, by simp [hx.2], by simp⟩
  have h1 := key Finset.univ
  have h2 : pull f Finset.univ = Finset.univ := by ext; simp [mem_pull]
  rw [h2, Finset.card_univ, Finset.card_univ] at h1
  rw [key T, h1]; ring

omit [Fintype G] [Fintype H] in
theorem image_nsmul' (f : G →+ H) (S : Finset G) (s : ℕ) : (s • S).image f = s • S.image f := by
  induction s with
  | zero => ext; simp
  | succ s ih => rw [succ_nsmul, succ_nsmul, Finset.image_add, ih]
end Pull

/-! ### The formula -/

/-- The term `c_d` of the corrected formula, with `σ = ⌈m/d⌉` and `N = n/d`. -/
noncomputable def c (n m s d : ℕ) : ℕ :=
  if v (cdiv m d) ≤ v (n / d) then (s * cdiv m d - s + 1) * d
  else if Odd (n / d) then (s * cdiv m d + 1) * d
  else s * cdiv m d * d

theorem cdiv_le_iff {m d t : ℕ} (hd : 0 < d) : cdiv m d ≤ t ↔ m ≤ d * t := by
  rw [cdiv, Nat.div_le_iff_le_mul_add_pred hd]; omega

theorem cdiv_pos {m d : ℕ} (hd : 0 < d) (hm : 0 < m) : 0 < cdiv m d := by
  by_contra h
  have := (cdiv_le_iff (m := m) (t := 0) hd).1 (by omega)
  omega

theorem pow_v_dvd {k e : ℕ} (h : e ≤ v k) : 2 ^ e ∣ k := pow_dvd_of_le_multiplicity h

theorem exists_odd {k : ℕ} (hk : 0 < k) : ∃ j, k = 2 ^ v k * (2 * j + 1) := by
  have hf : FiniteMultiplicity 2 k := Nat.finiteMultiplicity_iff.2 ⟨by norm_num, hk⟩
  obtain ⟨q, hq, h2⟩ := hf.exists_eq_pow_mul_and_not_dvd
  obtain ⟨j, hj⟩ := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h2)
  exact ⟨j, by rw [← hj]; exact hq⟩

theorem one_le_v {k : ℕ} (hk : 0 < k) (h : 2 ∣ k) : 1 ≤ v k := by
  have hf : FiniteMultiplicity 2 k := Nat.finiteMultiplicity_iff.2 ⟨by norm_num, hk⟩
  exact hf.le_multiplicity_of_pow_dvd (by simpa using h)

theorem subset_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    (h0 : (0 : G) ∈ S) : ∀ s, 1 ≤ s → S ⊆ s • S := by
  intro s hs x hx
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [succ_nsmul]
  simpa using Finset.add_mem_add (zero_mem_nsmul' h0 i) hx

/-- Lower bound: some `c_d` is at most `|[0,s]± A|`. -/
theorem lower_bound (n m s : ℕ) [NeZero n] (hm : 0 < m) (hs : 1 ≤ s) (S : Finset (ZMod n))
    (hS : ∀ x ∈ S, -x ∈ S) (h0 : (0 : ZMod n) ∈ S) (hc : m ≤ S.card) :
    ∃ d ∈ n.divisors, c n m s d ≤ (s • S).card := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let K : AddSubgroup (ZMod n) :=
    { carrier := {g | ∀ x, x + g ∈ s • S ↔ x ∈ s • S}
      zero_mem' := fun x => by rw [add_zero]
      add_mem' := fun {g h} hg hh x => by rw [← add_assoc, hh, hg]
      neg_mem' := fun {g} hg x => by rw [← hg (x + -g), neg_add_cancel_right] }
  have hK : ∀ g ∈ K, ∀ x, x + g ∈ s • S ↔ x ∈ s • S := fun g hg => hg
  have hK' : ∀ g, (∀ x, x + g ∈ s • S ↔ x ∈ s • S) → g ∈ K := fun g hg => hg
  clear_value K
  let _ : Fintype (ZMod n ⧸ K) := Fintype.ofFinite _
  let f : ZMod n →+ ZMod n ⧸ K := QuotientAddGroup.mk' K
  have hf : Function.Surjective f := QuotientAddGroup.mk'_surjective K
  have hcyc : IsAddCyclic (ZMod n ⧸ K) := isAddCyclic_of_surjective f hf
  have hfe : ∀ x y, f x = f y → (x ∈ s • S ↔ y ∈ s • S) := by
    intro x y h
    have : -x + y ∈ K := QuotientAddGroup.eq.1 h
    have := hK _ this x
    rw [add_neg_cancel_left] at this
    exact this.symm
  let T := S.image f
  have hTs : s • T = (s • S).image f := (image_nsmul' f S s).symm
  have hpull : pull f (s • T) = s • S := by
    ext x
    rw [mem_pull, hTs, Finset.mem_image]
    exact ⟨fun ⟨y, hy, e⟩ => (hfe y x e).1 hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hT : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨-y, hS y hy, map_neg f y⟩
  have hT0 : (0 : ZMod n ⧸ K) ∈ T := Finset.mem_image.2 ⟨0, h0, map_zero f⟩
  have hap : Aper (s • T) := by
    intro g hg
    obtain ⟨g, rfl⟩ := hf g
    refine (QuotientAddGroup.eq_zero_iff g).2 (hK' g fun x => ?_)
    have := hg (f x)
    rwa [← map_add, ← mem_pull, ← mem_pull, hpull] at this
  have hSc : S.card ≤ (pull f T).card :=
    Finset.card_le_card fun x hx => mem_pull.2 (Finset.mem_image_of_mem f hx)
  have e1 := card_pull f hf T
  have e2 := card_pull f hf (s • T)
  rw [hpull] at e2
  have hNpos : 0 < Fintype.card (ZMod n ⧸ K) := Fintype.card_pos
  have hNd : Fintype.card (ZMod n ⧸ K) ∣ n := by
    have := AddSubgroup.card_quotient_dvd_card K
    rwa [Nat.card_zmod, Nat.card_eq_fintype_card] at this
  have hodd := fun h => odd_card (G := ZMod n ⧸ K) h hT hT0
  rw [ZMod.card] at e1 e2
  have k1 := lower_kneser hT0 s hs hap
  have k2 := fun h => lower_even hT hT0 h s hs hap
  generalize Fintype.card (ZMod n ⧸ K) = N at *
  obtain ⟨d, rfl⟩ := hNd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hn
  have e1' : (pull f T).card = d * T.card := by
    apply Nat.eq_of_mul_eq_mul_right hNpos; rw [e1]; ring
  have e2' : (s • S).card = (s • T).card * d := by
    apply Nat.eq_of_mul_eq_mul_right hNpos; rw [e2]; ring
  refine ⟨d, Nat.mem_divisors.2 ⟨Dvd.intro_left N rfl, hn.ne'⟩, ?_⟩
  have ht : cdiv m d ≤ T.card := (cdiv_le_iff hd).2 (by omega)
  have hσ := cdiv_pos hd hm
  rw [e2', c, Nat.mul_div_cancel _ hd]
  generalize cdiv m d = σ at *
  have hst : s * σ ≤ s * T.card := Nat.mul_le_mul_left s ht
  have hsσ : s ≤ s * σ := Nat.le_mul_of_pos_right s hσ
  have hlt : σ < T.card → s * σ + s ≤ s * T.card := fun h => by
    have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rwa [Nat.mul_succ] at this
  split_ifs with h1 h2 <;> refine Nat.mul_le_mul_right d ?_
  · omega
  · have hσ2 : 2 ∣ σ := by simpa using pow_v_dvd (k := σ) (e := 1) (by omega)
    have := hlt (lt_of_le_of_ne ht fun h => by
      obtain ⟨a, ha⟩ := hodd h2; omega)
    omega
  · have hσ2 : 2 ∣ σ := by simpa using pow_v_dvd (k := σ) (e := 1) (by omega)
    rcases ht.eq_or_lt with h | h
    · rw [h]; exact k2 (even_iff_two_dvd.2 (h ▸ hσ2))
    · have := hlt h; omega

/-! #### Upper bound -/

/-- A symmetric set in a quotient `Z_M` of `Z_n` bounds `ρ±(Z_n,m,[0,s])`. -/
theorem rho_le (n m s M q : ℕ) [NeZero n] [NeZero M] (hn : n = M * q)
    (T : Finset (ZMod M)) (hT : ∀ x ∈ T, -x ∈ T) (h0 : (0 : ZMod M) ∈ T) (hc : m ≤ q * T.card) :
    rho n m s ≤ (s • T).card * q := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let f : ZMod n →+ ZMod M := (ZMod.castHom (Dvd.intro q hn.symm) (ZMod M)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective (Dvd.intro q hn.symm)
  have e : ∀ U : Finset (ZMod M), (pull f U).card = U.card * q := by
    intro U
    have := card_pull f hf U
    rw [ZMod.card, ZMod.card] at this
    apply Nat.eq_of_mul_eq_mul_right hM
    rw [this]; conv_lhs => rw [hn]
    ring
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := pull f T) (n := m)
    (by rw [e, mul_comm]; exact hc)
  have hrho : rho n m s ≤ (signedSums s A).ncard := Nat.sInf_le ⟨A, hAc, rfl⟩
  refine hrho.trans ?_
  rw [signedSums_eq, Set.ncard_coe_finset, ← e]
  have hsub : A ∪ -A ∪ {0} ⊆ pull f T := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_neg', Finset.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · exact hA hx
    · have := hT _ (mem_pull.1 (hA hx))
      rw [map_neg, neg_neg] at this
      exact mem_pull.2 this
    · exact mem_pull.2 (by rw [map_zero]; exact h0)
  refine Finset.card_le_card fun x hx => mem_pull.2 ?_
  have h1 : f x ∈ (s • (A ∪ -A ∪ {0})).image f := Finset.mem_image_of_mem f hx
  rw [image_nsmul'] at h1
  refine Finset.nsmul_subset_nsmul_left (fun y hy => ?_) h1
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  exact mem_pull.1 (hsub hz)

/-- Residues modulo `M` of the integers in `[-a,a] ∪ [h-b,h+b]`. -/
def J (M : ℕ) (h a b : ℤ) : Finset (ZMod M) :=
  (Finset.Icc (-a) a ∪ Finset.Icc (h - b) (h + b)).image fun j : ℤ => (j : ZMod M)

theorem mem_J {M : ℕ} {h a b : ℤ} {x : ZMod M} : x ∈ J M h a b ↔
    ∃ j : ℤ, (-a ≤ j ∧ j ≤ a ∨ h - b ≤ j ∧ j ≤ h + b) ∧ (j : ZMod M) = x := by
  simp [J]

theorem card_J_le (M : ℕ) (h a b : ℤ) :
    (J M h a b).card ≤ (2 * a + 1).toNat + (2 * b + 1).toNat := by
  refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Icc, Int.card_Icc]
  apply le_of_eq; congr 2 <;> ring

theorem card_J (M : ℕ) (h a b : ℤ) (h1 : a < h - b) (_hb : -1 ≤ b) (h2 : h + b < M - a)
    (h3 : 2 * a < M) (h4 : 2 * b < M) :
    (J M h a b).card = (2 * a + 1).toNat + (2 * b + 1).toNat := by
  rw [J, Finset.card_image_of_injOn, Finset.card_union_of_disjoint, Int.card_Icc, Int.card_Icc]
  · congr 2 <;> ring
  · rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_Icc] at hx hy
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_union, Finset.coe_Icc, Set.mem_union, Set.mem_Icc] at hx hy
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub x y M).1 hxy
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> omega)
    omega

theorem J_symm {M : ℕ} {h a b : ℤ} (hM : (M : ℤ) = 2 * h ∨ b < 0) :
    ∀ x ∈ J M h a b, -x ∈ J M h a b := by
  intro x hx
  rw [mem_J] at hx ⊢
  obtain ⟨j, hj | hj, rfl⟩ := hx
  · exact ⟨-j, Or.inl (by omega), by push_cast; rfl⟩
  · rcases hM with hM | hM
    · refine ⟨M - j, Or.inr (by omega), by simp⟩
    · omega

/-- One interval: `|[0,s]±| ≤ (2sj+1) q`. -/
theorem upper_one (n m s M q j : ℕ) [NeZero n] [NeZero M] (hn : n = M * q)
    (hj : 2 * j + 1 ≤ M) (hc : m ≤ q * (2 * j + 1)) : rho n m s ≤ (2 * (s * j) + 1) * q := by
  have h1 : (J M (j : ℤ) j (-1)).card = 2 * j + 1 := by
    have h := card_J M (j : ℤ) j (-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h]; omega
  refine (rho_le n m s M q hn (J M (j : ℤ) j (-1)) (J_symm (Or.inr (by norm_num)))
    (mem_J.2 ⟨0, Or.inl (by omega), by simp⟩) (by rw [h1]; exact hc)).trans ?_
  refine Nat.mul_le_mul_right q ?_
  have h2 : ∀ s : ℕ, s • J M (j : ℤ) j (-1) ⊆ J M (j : ℤ) (s * j) (-1) := by
    intro s
    induction s with
    | zero =>
      intro x hx
      rw [zero_nsmul, Finset.mem_zero] at hx
      exact mem_J.2 ⟨0, Or.inl (by simp), by simp [hx]⟩
    | succ s ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 hx
      obtain ⟨a, ha, rfl⟩ := mem_J.1 (ih hy)
      obtain ⟨b, hb, rfl⟩ := mem_J.1 hz
      refine mem_J.2 ⟨a + b, Or.inl ?_, by push_cast; rfl⟩
      push_cast
      rw [add_mul]; omega
  refine (Finset.card_le_card (h2 s)).trans ((card_J_le _ _ _ _).trans ?_)
  have : ((s : ℤ) * j) = ((s * j : ℕ) : ℤ) := by push_cast; rfl
  rw [this]; omega

/-- Two intervals, centred at `0` and `M/2`: `|[0,s]±| ≤ 4sc q`. -/
theorem upper_two (n m s h q k : ℕ) [NeZero n] [NeZero (2 * h)] (hn : n = 2 * h * q)
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hh : 2 * k ≤ h) (hc : m ≤ q * (4 * k)) :
    rho n m s ≤ s * (4 * k) * q := by
  have h1 : (J (2 * h) h k (k - 1)).card = 4 * k := by
    have h := card_J (2 * h) h k (k - 1) (by omega) (by omega) (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega)
    rw [h]; omega
  refine (rho_le n m s (2 * h) q hn (J (2 * h) h k (k - 1)) (J_symm (Or.inl (by push_cast; rfl)))
    (mem_J.2 ⟨0, Or.inl (by omega), by simp⟩) (by rw [h1]; exact hc)).trans ?_
  refine Nat.mul_le_mul_right q ?_
  have h2 : ∀ s : ℕ, s • J (2 * h) h k (k - 1) ⊆ J (2 * h) h (s * k) (s * k - 1) := by
    intro s
    induction s with
    | zero =>
      intro x hx
      rw [zero_nsmul, Finset.mem_zero] at hx
      exact mem_J.2 ⟨0, Or.inl (by simp), by simp [hx]⟩
    | succ s ih =>
      intro x hx
      rw [succ_nsmul] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 hx
      obtain ⟨a, ha, rfl⟩ := mem_J.1 (ih hy)
      obtain ⟨b, hb, rfl⟩ := mem_J.1 hz
      have hp : (((s + 1 : ℕ) : ℤ)) * k = s * k + k := by push_cast; ring
      rw [mem_J, hp]
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ⟨a + b, Or.inl (by omega), by push_cast; rfl⟩
      · exact ⟨a + b, Or.inr (by omega), by push_cast; rfl⟩
      · exact ⟨a + b, Or.inr (by omega), by push_cast; rfl⟩
      · refine ⟨a + b - (2 * h : ℕ), Or.inl (by push_cast; omega), ?_⟩
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, Int.cast_add]
  refine (Finset.card_le_card (h2 s)).trans ((card_J_le _ _ _ _).trans ?_)
  have h3 : ((s : ℤ) * k) = ((s * k : ℕ) : ℤ) := by push_cast; rfl
  have h4 : 1 ≤ s * k := Nat.mul_pos hs hk
  have h5 : s * (4 * k) = 4 * (s * k) := by ring
  rw [h3, h5]; omega

/-- Upper bound: `ρ± ≤ c_d` for every `d ∣ n`. -/
theorem upper_bound (n m s d : ℕ) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hs : 1 ≤ s)
    (hd : d ∣ n) : rho n m s ≤ c n m s d := by
  have : NeZero n := ⟨hn.ne'⟩
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨N, hN⟩ := hd
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hσ := cdiv_pos hdpos hm
  have hσN : cdiv m d ≤ N := (cdiv_le_iff hdpos).2 (hN ▸ hmn)
  have hσm : m ≤ d * cdiv m d := (cdiv_le_iff hdpos).1 le_rfl
  rw [c, show n / d = N by rw [hN, Nat.mul_div_cancel_left _ hdpos]]
  generalize cdiv m d = σ at *
  split_ifs with h1 h2
  · obtain ⟨j, hj⟩ := exists_odd hσ
    obtain ⟨M, hM⟩ := pow_v_dvd h1
    have he : 0 < 2 ^ v σ := by positivity
    generalize 2 ^ v σ = e at *
    have hMpos : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have : NeZero M := ⟨hMpos.ne'⟩
    refine (upper_one n m s M (d * e) j (by rw [hN, hM]; ring) ?_ ?_).trans ?_
    · exact Nat.le_of_mul_le_mul_left (by rw [← hj, ← hM]; exact hσN) he
    · rw [mul_assoc, ← hj]; exact hσm
    · rw [show (2 * (s * j) + 1) * (d * e) = ((2 * (s * j) + 1) * e) * d by ring]
      refine Nat.mul_le_mul_right d ?_
      have h3 : s * σ = 2 * (s * j) * e + s * e := by rw [hj]; ring
      have h4 : s + e ≤ s * e + 1 := by nlinarith
      rw [h3, add_mul]; omega
  · have hσ2 : 2 ∣ σ := by simpa using pow_v_dvd (k := σ) (e := 1) (by omega)
    obtain ⟨j, rfl⟩ := hσ2
    obtain ⟨a, ha⟩ := h2
    have : NeZero N := ⟨hNpos.ne'⟩
    refine (upper_one n m s N d j (by rw [hN, mul_comm]) (by omega) ?_).trans (le_of_eq ?_)
    · exact hσm.trans (Nat.mul_le_mul_left d (by omega))
    · ring
  · obtain ⟨h, hh⟩ := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 h2)
    have := one_le_v hNpos ⟨h, hh⟩
    have hσ4 : 4 ∣ σ := by simpa using pow_v_dvd (k := σ) (e := 2) (by omega)
    obtain ⟨k, rfl⟩ := hσ4
    subst hh
    have : NeZero (2 * h) := ⟨hNpos.ne'⟩
    exact upper_two n m s h d k (by rw [hN, mul_comm]) hs (by omega) (by omega) hσm

/-- **Corrected formula for Conjecture D.38.** For `n ≥ 1`, `s ≥ 2`, `1 ≤ m ≤ n`,
`ρ±(Z_n, m, [0,s])` is the minimum of `c_d` over the divisors `d` of `n`. -/
theorem rho_formula (n m s : ℕ) (hn : 1 ≤ n) (hs : 2 ≤ s) (hm : 1 ≤ m) (hmn : m ≤ n) :
    rho n m s = n.divisors.inf' (Nat.nonempty_divisors.2 (by omega)) (fun d =>
      if v (cdiv m d) ≤ v (n / d) then (s * cdiv m d - s + 1) * d
      else if Odd (n / d) then (s * cdiv m d + 1) * d
      else s * cdiv m d * d) := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro d hd
    exact upper_bound n m s d hn hm hmn (by omega) (Nat.dvd_of_mem_divisors hd)
  · obtain ⟨A0, -, hA0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod n)))
      (n := m) (by simpa [ZMod.card] using hmn)
    refine le_csInf ⟨_, A0, hA0, rfl⟩ ?_
    rintro b ⟨A, hA, rfl⟩
    rw [signedSums_eq, Set.ncard_coe_finset]
    obtain ⟨d, hd, hle⟩ := lower_bound n m s hm (by omega) (A ∪ -A ∪ {0}) (by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_neg', Finset.mem_singleton, neg_neg,
        neg_eq_zero] at hx ⊢
      tauto) (by simp) (hA ▸ Finset.card_le_card (fun x hx => by simp [hx]))
    exact (Finset.inf'_le _ hd).trans hle

/-- `ρ±(Z_{2p}, 4, [0,s]) = 4s` for every prime `p > 4s`, `s ≥ 2`. -/
theorem rho_two_mul_prime (p s : ℕ) (hp : p.Prime) (hs : 2 ≤ s) (h : 4 * s < p) :
    rho (2 * p) 4 s = 4 * s := by
  have hp0 : 0 < p := hp.pos
  have hodd : ¬ 2 ∣ p := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2; omega
  have hv4 : v 4 = 2 := multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  have hv2 : v 2 = 1 := multiplicity_eq_of_dvd_of_not_dvd (by norm_num) (by norm_num)
  have hvp : v p = 0 := multiplicity_eq_of_dvd_of_not_dvd (by simp) (by simpa using hodd)
  have hv2p : v (2 * p) = 1 := multiplicity_eq_of_dvd_of_not_dvd (by simp) (by
    rintro ⟨c, hc⟩; exact hodd ⟨c, by omega⟩)
  have c1 : cdiv 4 1 = 4 := by decide
  have c2 : cdiv 4 2 = 2 := by decide
  have t1 : c (2 * p) 4 s 1 = 4 * s := by
    rw [c, c1, Nat.div_one, hv4, hv2p, ite_eq_right (by omega), ite_eq_right (by simp)]; ring
  apply le_antisymm
  · rw [← t1]
    exact upper_bound (2 * p) 4 s 1 (by omega) (by omega) (by omega) (by omega) (one_dvd _)
  · rw [rho_formula (2 * p) 4 s (by omega) hs (by omega) (by omega), Finset.le_inf'_iff]
    intro d hd
    change 4 * s ≤ c (2 * p) 4 s d
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    rcases (Nat.dvd_prime hp).1 hb with rfl | rfl
    · rcases (Nat.dvd_prime Nat.prime_two).1 ha with rfl | rfl
      · exact t1.ge
      · rw [mul_one, c, c2, Nat.mul_div_cancel_left _ (by norm_num), hv2, hvp,
          ite_eq_right (by omega), ite_eq_left (Nat.not_even_iff_odd.1 fun h => hodd h.two_dvd)]
        omega
    · -- every term is at least `d ≥ p`
      have hσ : 0 < cdiv 4 (a * b) := cdiv_pos (Nat.pos_of_mem_divisors hd) (by norm_num)
      have h1 : b ≤ a * b := Nat.le_mul_of_pos_left b (Nat.pos_of_dvd_of_pos ha (by norm_num))
      have h2 : 0 < s * cdiv 4 (a * b) := Nat.mul_pos (by omega) hσ
      have h3 : ∀ x, 0 < x → 4 * s ≤ x * (a * b) := fun x hx =>
        (h.le.trans h1).trans (Nat.le_mul_of_pos_left _ hx)
      rw [c]
      split_ifs
      · exact h3 _ (by omega)
      · exact h3 _ (by omega)
      · exact h3 _ h2

end D38

#print axioms D38.kneser
#print axioms D38.rho_formula
#print axioms D38.rho_two_mul_prime
