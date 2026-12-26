import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic

namespace IX

/-!
# Theorem A: for odd composite `n` the commuting graph of `I_n` has diameter 5

Source: `paper.tex`, Theorem A (label `A`), which answers the Question at the end of Section 6 of
J. Araujo, W. Bentz, J. Konieczny, "The commuting graph of the symmetric inverse semigroup",
arXiv 1205.1664v1.

COVERS (all odd composite `n`, prime powers included; nothing is quoted from the source)
* `exists_dist_five`: there are `n`-cycles at distance exactly 5.
* `ediam_eq_five`, `diam_eq_five`: the diameter is 5.
* `explicit_eq`: an explicit pair. With `d = (n-1)/2`, take `α = (0 1 2 ... n-1)` and
  `β = (1 2 ... d 0 d+1 ... n-1)`: the entry `0` of the cycle `α` is moved half way round.
  (`β = φ α φ⁻¹`, `φ = (0 1 ... d)`; `move_bet` with `Q = 1` lists the values of `β`.)
* `edist_le_five_all`: any two vertices are at distance at most 5, for every finite `X` with `|X|`
  composite (Proposition 6.13 of the source, upper bound).
* `criterion`, `nonCentral_iff`: Step 1 of the paper; the center of `I(X)` is `{0, 1}`.
PROOF for the explicit pair. By Step 1 it is enough that, for primes `p, q ∣ n`, only `0` and `1`
commute with `x ↦ x + M` (`M = n/p`) and `h = β^Q` (`Q = n/q`). A reflection exchanges `p` and `q`,
so let `Q ≤ M`. The map `h` is `x ↦ x + Q` outside `[-Q, 0]` and `[d-Q+1, d]`, and it is `x + Q + 1`
on `[-Q, -1]` (structure `Move`).
1. (`Move.const`) The two maps generate a transitive group.
2. (`Move.good5`, `good3`, `good35`) A permutation `D` commuting with both commutes with `x ↦ x + Q`.
3. (`Move.fix_zero`) Then `D` keeps the set `{x : h x ≠ x + Q}`, which forces `D 0 = 0`; so `D = 1`.

`I(X)` is modelled by the structure `PInj X` below (partial injections `X → Option X`), and the
commuting graph by `commutingGraph X`: vertices the non-central elements, edges the pairs of distinct
commuting elements.
-/

section StepOne

/-- A partial injective map of `X`: `f x = none` means that `f` is undefined at `x`. -/
structure PInj (X : Type*) where
  /-- the underlying partial map -/
  toFun : X → Option X
  inj' : ∀ x y z, toFun x = some z → toFun y = some z → x = y

namespace PInj
variable {X : Type*}

instance : FunLike (PInj X) X (Option X) where
  coe := toFun
  coe_injective := by rintro ⟨f, _⟩ ⟨g, _⟩ h; congr

lemma ext {f g : PInj X} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

lemma inj (f : PInj X) {x y z : X} (h : f x = some z) (h' : f y = some z) : x = y :=
  f.inj' x y z h h'

/-- Product in `I(X)`: first `f`, then `g`, defined where both steps are. -/
def trans (f g : PInj X) : PInj X where
  toFun x := (f x).bind g
  inj' x y z h h' := by
    obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 h'
    obtain rfl := g.inj ha' hb'
    exact f.inj ha hb

lemma trans_assoc (f g h : PInj X) : (f.trans g).trans h = f.trans (g.trans h) :=
  ext fun x => Option.bind_assoc (f x) g h

/-- The identity `1`. -/
def refl (X : Type*) : PInj X := ⟨some, by rintro x y z ⟨⟩ ⟨⟩; rfl⟩

lemma refl_apply (x : X) : refl X x = some x := rfl

/-- The zero `0`: the empty map. -/
instance : Bot (PInj X) := ⟨⟨fun _ => none, by intro _ _ _ h; cases h⟩⟩

@[simp] lemma bot_apply (x : X) : (⊥ : PInj X) x = none := rfl

/-- The map with domain `{a}` sending `a` to `b`. -/
def single [DecidableEq X] (a b : X) : PInj X where
  toFun x := if x = a then some b else none
  inj' x y z h h' := by
    split_ifs at h h' with h1 h2
    rw [h1, h2]

lemma single_apply [DecidableEq X] (a b : X) : single a b a = some b := ite_eq_left rfl

lemma single_apply_of_ne [DecidableEq X] {a x : X} (h : a ≠ x) (b : X) : single a b x = none :=
  ite_eq_right (Ne.symm h)

end PInj

/-- A permutation as an element of `I(X)`. -/
def _root_.Equiv.toPInj {X : Type*} (σ : Equiv.Perm X) : PInj X :=
  ⟨fun x => some (σ x), by
    intro x y z h h'; exact σ.injective (Option.some.inj (h.trans h'.symm))⟩

lemma toPInj_apply {X : Type*} (σ : Equiv.Perm X) (x : X) : σ.toPInj x = some (σ x) := rfl

variable {X : Type*}

/-! ### The commuting graph of the symmetric inverse semigroup `I(X) = PInj X` -/

/-- Commutation in `I(X)`; `f.trans g` is "first `f`, then `g`". -/
def Comm (f g : PInj X) : Prop := f.trans g = g.trans f

lemma Comm.symm {f g : PInj X} (h : Comm f g) : Comm g f := Eq.symm h

/-- `f` is not in the center of `I(X)`. -/
def NonCentral (f : PInj X) : Prop := ∃ g, ¬ Comm f g

/-- Vertices: non-central elements of `I(X)`. Edges: distinct commuting elements. -/
def commutingGraph (X : Type*) : SimpleGraph {f : PInj X // NonCentral f} where
  Adj f g := f ≠ g ∧ Comm f.1 g.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma comm_iff {f g : PInj X} : Comm f g ↔ ∀ x, (f x).bind g = (g x).bind f := by
  unfold Comm
  constructor
  · intro h x; exact DFunLike.congr_fun h x
  · intro h; exact PInj.ext h

lemma comm_perm {σ : Equiv.Perm X} {c : PInj X} :
    Comm σ.toPInj c ↔ ∀ x, c (σ x) = (c x).map σ := by
  rw [comm_iff]
  refine forall_congr' fun x => ?_
  have : (c x).bind σ.toPInj = (c x).map σ := by cases c x <;> simp [toPInj_apply]
  rw [this, toPInj_apply]; rfl

lemma ne_bot {f : PInj X} (h : NonCentral f) : f ≠ ⊥ := by
  rintro rfl
  obtain ⟨g, hg⟩ := h
  apply hg
  rw [comm_iff]; intro x; cases h : g x <;> simp

lemma ne_refl {f : PInj X} (h : NonCentral f) : f ≠ PInj.refl X := by
  rintro rfl
  obtain ⟨g, hg⟩ := h
  apply hg
  rw [comm_iff]; intro x
  simp only [PInj.refl_apply, Option.bind_some]
  cases h : g x <;> simp [PInj.refl_apply]

/-- The center of `I(X)` is `{0, 1}`, as in the source. -/
theorem nonCentral_iff [DecidableEq X] {f : PInj X} :
    NonCentral f ↔ f ≠ ⊥ ∧ f ≠ PInj.refl X := by
  refine ⟨fun h => ⟨ne_bot h, ne_refl h⟩, fun ⟨h0, h1⟩ => ?_⟩
  by_contra hc
  have hc : ∀ g, Comm f g := by simpa [NonCentral] using hc
  have key : ∀ x y, f x = some y → ∀ z, f z = some z := by
    intro x y hxy z
    have h := comm_iff.1 (hc (PInj.single x z)) x
    have h2 := comm_iff.1 (hc (PInj.single x x)) x
    rw [hxy, PInj.single_apply] at h h2
    simp only [Option.bind_some, hxy] at h h2
    have hy : y = x := by
      by_contra hne
      rw [PInj.single_apply_of_ne (Ne.symm hne)] at h2
      simp at h2
    subst hy
    rw [PInj.single_apply] at h
    exact h.symm
  by_cases h : ∃ x y, f x = some y
  · obtain ⟨x, y, h⟩ := h
    exact h1 (PInj.ext fun z => key x y h z)
  · push Not at h
    refine h0 (PInj.ext fun x => ?_)
    rw [PInj.bot_apply]
    exact Option.eq_none_iff_forall_ne_some.2 (h x)

/-- The permutations commuting with a fixed `c ∈ I(X)` form a subgroup. -/
def K (c : PInj X) : Subgroup (Equiv.Perm X) where
  carrier := {σ | Comm σ.toPInj c}
  one_mem' := by
    show Comm _ c
    rw [comm_perm]; intro x; cases h : c x <;> simp [h]
  mul_mem' := by
    intro a b ha hb
    have ha := comm_perm.1 ha
    have hb := comm_perm.1 hb
    show Comm _ c
    rw [comm_perm]; intro x
    rw [Equiv.Perm.mul_apply, ha, hb]; cases c x <;> simp
  inv_mem' := by
    intro a ha
    have ha := comm_perm.1 ha
    show Comm _ c
    rw [comm_perm]; intro x
    have := ha (a⁻¹ x)
    rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this
    rw [this]; cases c (a⁻¹ x) <;> simp

lemma mem_K {c : PInj X} {σ : Equiv.Perm X} : σ ∈ K c ↔ Comm σ.toPInj c := Iff.rfl

variable [Fintype X] [DecidableEq X]

/-- An `n`-cycle on `X`, `n = |X|`: a cycle moving every point. -/
def IsFullCycle (σ : Equiv.Perm X) : Prop := σ.IsCycle ∧ σ.supportFinset = Finset.univ

lemma IsFullCycle.orderOf {σ : Equiv.Perm X} (h : IsFullCycle σ) :
    orderOf σ = Fintype.card X := by rw [h.1.orderOf, h.2, Finset.card_univ]

lemma IsFullCycle.exists_pow {σ : Equiv.Perm X} (h : IsFullCycle σ) (x y : X) :
    ∃ i : ℕ, (σ ^ i) x = y := by
  have : ∀ z, σ z ≠ z := fun z => by
    rw [← Equiv.Perm.mem_supportFinset_iff, h.2]; exact Finset.mem_univ _
  exact h.1.exists_pow_eq (this x) (this y)

/-- An element of `I(X)` other than `0` commuting with an `n`-cycle is a power of it
(Lemma 6.4 of the source). -/
lemma eq_pow_of_comm {σ : Equiv.Perm X} (h : IsFullCycle σ) {c : PInj X}
    (hc : Comm σ.toPInj c) (h0 : c ≠ ⊥) : ∃ i : ℕ, c = (σ ^ i).toPInj := by
  have hp : ∀ i : ℕ, ∀ x, c ((σ ^ i) x) = (c x).map (σ ^ i) :=
    fun i => comm_perm.1 (mem_K.1 (pow_mem (mem_K.2 hc) i))
  obtain ⟨x, hx⟩ : ∃ x, c x ≠ none := by
    by_contra hcon
    push Not at hcon
    exact h0 (PInj.ext fun x => by rw [hcon x]; rfl)
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx
  obtain ⟨i, hi⟩ := h.exists_pow x y
  refine ⟨i, PInj.ext fun z => ?_⟩
  obtain ⟨m, rfl⟩ := h.exists_pow x z
  rw [hp, hy, ← hi, toPInj_apply, Option.map_some, ← Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]

omit [Fintype X] [DecidableEq X] in
/-- A subgroup containing a nontrivial power of `σ` contains `σ^(n/p)` for a prime `p ∣ n`. -/
lemma prime_pow_mem {σ : Equiv.Perm X} {n i : ℕ} (ho : orderOf σ = n)
    (hi : σ ^ i ≠ 1) (H : Subgroup (Equiv.Perm X)) (hH : σ ^ i ∈ H) :
    ∃ p, p.Prime ∧ p ∣ n ∧ σ ^ (n / p) ∈ H := by
  have hd : σ ^ (Nat.gcd i n) ∈ H := by
    have e : σ ^ (Nat.gcd i n) = (σ ^ i) ^ (Nat.gcdA i n) := by
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast,
        zpow_natCast, ← ho, pow_orderOf_eq_one, one_zpow, mul_one]
    rw [e]; exact zpow_mem hH _
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right i n
  have hm1 : m ≠ 1 := by
    rintro rfl
    apply hi
    rw [← orderOf_dvd_iff_pow_eq_one, ho, ← Nat.gcd_eq_right_iff_dvd]
    omega
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd hm1
  have hnp : n = p * (Nat.gcd i n * k) := by nth_rw 1 [hm]; rw [hk]; ring
  refine ⟨p, hp, ⟨_, hnp⟩, ?_⟩
  have : n / p = Nat.gcd i n * k := by
    nth_rw 1 [hnp]; exact Nat.mul_div_cancel_left _ hp.pos
  rw [this, pow_mul]; exact pow_mem hd k

/-- **Step 1, reduction to prime order.** Let `α`, `β` be `n`-cycles. If for all primes
`p, q ∣ n` only `0` and `1` commute with both `α^(n/p)` and `β^(n/q)`, then `d(α, β) ≥ 5`. -/
theorem five_le_edist {α β : Equiv.Perm X} (ha : IsFullCycle α) (hb : IsFullCycle β)
    (hcrit : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ Fintype.card X → q ∣ Fintype.card X →
      ∀ c : PInj X, Comm (α ^ (Fintype.card X / p)).toPInj c →
        Comm (β ^ (Fintype.card X / q)).toPInj c → c = ⊥ ∨ c = PInj.refl X)
    (hα : NonCentral α.toPInj) (hβ : NonCentral β.toPInj) :
    5 ≤ (commutingGraph X).edist ⟨α.toPInj, hα⟩ ⟨β.toPInj, hβ⟩ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
  have hl : w.length ≤ 4 := by
    rw [← hw] at hlt
    have : w.length < 5 := by exact_mod_cast hlt
    omega
  have hs : ∀ i, Comm (w.getVert i).1 (w.getVert (i+1)).1 := by
    intro i
    by_cases h : i < w.length
    · exact (w.adj_getVert_succ h).2
    · rw [w.getVert_of_length_le (by omega), w.getVert_of_length_le (by omega)]; exact rfl
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := (hs 3).symm
  rw [w.getVert_zero] at h0
  rw [w.getVert_of_length_le (i := 3 + 1) (by omega)] at h3
  have go : ∀ {σ : Equiv.Perm X}, IsFullCycle σ → ∀ {a c : PInj X}, NonCentral a →
      Comm σ.toPInj a → Comm a c →
      ∃ p, p.Prime ∧ p ∣ Fintype.card X ∧ Comm (σ ^ (Fintype.card X / p)).toPInj c := by
    intro σ hσ a c na h1 h2
    obtain ⟨i, rfl⟩ := eq_pow_of_comm hσ h1 (ne_bot na)
    refine prime_pow_mem hσ.orderOf ?_ (K c) h2
    intro h
    exact ne_refl na (by rw [h]; rfl)
  obtain ⟨p, p1, p2, p3⟩ := go ha (w.getVert 1).2 h0 h1
  obtain ⟨q, q1, q2, q3⟩ := go hb (w.getVert 3).2 h3 h2.symm
  rcases hcrit p q p1 q1 p2 q2 _ p3 q3 with h | h
  · exact ne_bot (w.getVert 2).2 h
  · exact ne_refl (w.getVert 2).2 h

/-- **Step 1, the criterion as stated in the paper.** `H = ⟨α^(n/p), β^(n/q)⟩` is transitive and
centralised by no permutation consisting of `n/r` cycles of length `r`, `r ∣ n` prime,
for all primes `p, q ∣ n`. Then `d(α, β) ≥ 5`. -/
theorem criterion {α β : Equiv.Perm X} (ha : IsFullCycle α) (hb : IsFullCycle β)
    (htrans : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ Fintype.card X → q ∣ Fintype.card X →
      ∀ x y : X, ∃ h ∈ Subgroup.closure
        {α ^ (Fintype.card X / p), β ^ (Fintype.card X / q)}, h x = y)
    (hcent : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ Fintype.card X → q ∣ Fintype.card X →
      ∀ r : ℕ, r.Prime → r ∣ Fintype.card X → ∀ c : Equiv.Perm X,
        c.cycleType = Multiset.replicate (Fintype.card X / r) r →
        ¬ (Commute (α ^ (Fintype.card X / p)) c ∧ Commute (β ^ (Fintype.card X / q)) c))
    (hα : NonCentral α.toPInj) (hβ : NonCentral β.toPInj) :
    5 ≤ (commutingGraph X).edist ⟨α.toPInj, hα⟩ ⟨β.toPInj, hβ⟩ := by
  refine five_le_edist ha hb ?_ hα hβ
  intro p q hp hq hpn hqn c h1 h2
  have T := htrans p q hp hq hpn hqn
  have C := hcent p q hp hq hpn hqn
  set g := α ^ (Fintype.card X / p)
  set h := β ^ (Fintype.card X / q)
  have hle : Subgroup.closure {g, h} ≤ K c := by
    rw [Subgroup.closure_le]
    rintro s (rfl | rfl)
    · exact h1
    · exact h2
  by_cases hc0 : ∃ x, c x = none
  · left
    obtain ⟨x, hx⟩ := hc0
    refine PInj.ext fun y => ?_
    obtain ⟨s, hs, rfl⟩ := T x y
    rw [comm_perm.1 (hle hs), hx]; rfl
  right
  push Not at hc0
  -- `c` is a permutation `d`
  have ht : ∀ x, ∃ y, c x = some y := fun x => Option.ne_none_iff_exists'.1 (hc0 x)
  choose d hd using ht
  have dinj : Function.Injective d := by
    intro x y hxy
    exact c.inj (hd x) (by rw [hxy]; exact hd y)
  let D : Equiv.Perm X := Equiv.ofBijective d (Finite.injective_iff_bijective.1 dinj)
  have hD : ∀ x, D x = d x := fun _ => rfl
  have hcom : ∀ s ∈ Subgroup.closure {g, h}, Commute s D := by
    intro s hs
    refine Equiv.ext fun x => ?_
    have := comm_perm.1 (hle hs) x
    rw [hd, hd, Option.map_some] at this
    exact (Option.some.inj this).symm
  by_cases h1D : D = 1
  · refine PInj.ext fun x => ?_
    rw [hd, ← hD, h1D]; rfl
  exfalso
  have ho : orderOf D ≠ 1 := fun h => h1D (orderOf_eq_one_iff.1 h)
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd ho
  have horder : orderOf (D ^ (orderOf D / r)) = r :=
    orderOf_pow_orderOf_div (orderOf_pos D).ne' hrd
  set E := D ^ (orderOf D / r) with hE
  have hcomE : ∀ s ∈ Subgroup.closure {g, h}, Commute s E := fun s hs => (hcom s hs).pow_right _
  have hfix : E.supportFinset = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun x => ?_
    rw [Equiv.Perm.mem_supportFinset_iff]
    intro hx
    have : E = 1 := by
      refine Equiv.ext fun y => ?_
      obtain ⟨s, hs, rfl⟩ := T x y
      have := DFunLike.congr_fun (hcomE s hs) x
      simp only [Equiv.Perm.mul_apply, hx] at this
      simpa using this.symm
    rw [this, orderOf_one] at horder
    exact hr.one_lt.ne horder
  have hprime : (orderOf E).Prime := by rw [horder]; exact hr
  obtain ⟨m, hm⟩ := Equiv.Perm.cycleType_prime_order hprime
  have hsum := E.sum_cycleType
  rw [hm, hfix, Finset.card_univ, Multiset.sum_replicate, horder, smul_eq_mul] at hsum
  refine C r hr ⟨m + 1, by rw [← hsum, mul_comm]⟩ E ?_
    ⟨hcomE _ (Subgroup.subset_closure (by simp)), hcomE _ (Subgroup.subset_closure (by simp))⟩
  rw [hm, horder, ← hsum, Nat.mul_div_cancel _ hr.pos]

/-! ### Finite certificates -/

/-- Apply a word in the two maps `g` (`true`) and `h` (`false`), leftmost letter last. -/
def act {n : ℕ} (g h : Fin n → Fin n) : List Bool → Fin n → Fin n
  | [], x => x
  | true :: w, x => g (act g h w x)
  | false :: w, x => h (act g h w x)

/-- Only the empty map and the identity commute with `g` and `h`. -/
def Rigid {n : ℕ} (g h : Fin n → Fin n) : Prop :=
  ∀ c : Fin n → Option (Fin n), (∀ x, c (g x) = (c x).map g) → (∀ x, c (h x) = (c x).map h) →
    (∀ x, c x = none) ∨ ∀ x, c x = some x

/-- Certificate: `W x` is a word taking `0` to `x`; and `0 ↦ j` extends consistently only for
`j = 0`. -/
lemma rigid_of_words {n : ℕ} [NeZero n] (g h : Fin n → Fin n) (W : Fin n → List Bool)
    (hW : ∀ x, act g h (W x) 0 = x)
    (hc : ∀ j, (∀ x, g (act g h (W x) j) = act g h (W (g x)) j ∧
      h (act g h (W x) j) = act g h (W (h x)) j) → j = 0) : Rigid g h := by
  intro c hg hh
  have hact : ∀ w x, c (act g h w x) = (c x).map (act g h w) := by
    intro w x
    induction w with
    | nil => cases h : c x <;> simp [act, h]
    | cons b w ih =>
      cases b
      · simp only [act]; rw [hh, ih]; cases c x <;> simp
      · simp only [act]; rw [hg, ih]; cases c x <;> simp
  have hv : ∀ x, c x = (c 0).map (act g h (W x)) := fun x => by
    conv_lhs => rw [← hW x]
    exact hact _ _
  cases h0 : c 0 with
  | none => left; intro x; rw [hv, h0]; rfl
  | some j =>
    right
    have hv' : ∀ x, c x = some (act g h (W x) j) := fun x => by rw [hv, h0]; rfl
    have : j = 0 := by
      refine hc j fun x => ⟨?_, ?_⟩
      · have := hg x
        rw [hv', hv', Option.map_some] at this
        exact (Option.some.inj this).symm
      · have := hh x
        rw [hv', hv', Option.map_some] at this
        exact (Option.some.inj this).symm
    intro x
    rw [hv', this, hW]

lemma Rigid.apply {n : ℕ} {g h : Fin n → Fin n} (R : Rigid g h) {σ τ : Equiv.Perm (Fin n)}
    (hσ : ∀ x, σ x = g x) (hτ : ∀ x, τ x = h x) {c : PInj (Fin n)}
    (h1 : Comm σ.toPInj c) (h2 : Comm τ.toPInj c) : c = ⊥ ∨ c = PInj.refl _ := by
  have e1 : (σ : Fin n → Fin n) = g := funext hσ
  have e2 : (τ : Fin n → Fin n) = h := funext hτ
  rcases R c (by rw [← e1]; exact comm_perm.1 h1) (by rw [← e2]; exact comm_perm.1 h2) with h | h
  · exact Or.inl (PInj.ext fun x => by rw [h]; rfl)
  · exact Or.inr (PInj.ext fun x => by rw [h]; rfl)

lemma isFullCycle_of_powers {N : ℕ} (σ : Equiv.Perm X) (x : X) (h0 : ∀ y, σ y ≠ y)
    (h : ∀ y, ∃ i : Fin N, (σ ^ (i : ℕ)) x = y) : IsFullCycle σ := by
  refine ⟨⟨x, h0 x, fun y _ => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := h y
    exact ⟨((i : ℕ) : ℤ), by rw [zpow_natCast]; exact hi⟩
  · exact Finset.eq_univ_iff_forall.2 fun y => Equiv.Perm.mem_supportFinset_iff.2 (h0 y)

omit [Fintype X] in
lemma nonCentral_perm {σ : Equiv.Perm X} {x : X} (h : σ x ≠ x) : NonCentral σ.toPInj := by
  rw [nonCentral_iff]
  constructor <;> intro e
  · have := DFunLike.congr_fun e x
    simp [toPInj_apply] at this
  · have := DFunLike.congr_fun e x
    rw [toPInj_apply, PInj.refl_apply] at this
    exact h (Option.some.inj this)

/-- identity on a finite set -/
def idOn (s : Finset X) : PInj X := ⟨fun x => if x ∈ s then some x else none, by
    intro x y z h h'; split_ifs at h h'; exact (Option.some.inj h).trans (Option.some.inj h').symm⟩

omit [Fintype X] in
lemma idOn_apply (s : Finset X) (x : X) : idOn s x = if x ∈ s then some x else none := by
  rfl

omit [Fintype X] in
/-- Upper bound: the path `α - α^i - id_s - id_t - β^j - β`. -/
lemma edist_le_five {α β : Equiv.Perm X} (hα : NonCentral α.toPInj)
    (hβ : NonCentral β.toPInj) (i j : ℕ) (s t : Finset X) {x y x' y' : X}
    (hx : x ∈ s ∧ x' ∉ s) (hy : y ∈ t ∧ y' ∉ t) (hst : s ≠ t)
    (hi : (α ^ i) x ≠ x) (hj : (β ^ j) y ≠ y)
    (hs : ∀ z, (α ^ i) z ∈ s ↔ z ∈ s) (ht : ∀ z, (β ^ j) z ∈ t ↔ z ∈ t)
    (hne : (α ^ i) x ≠ α x ∧ (β ^ j) y ≠ β y) :
    (commutingGraph X).edist ⟨α.toPInj, hα⟩ ⟨β.toPInj, hβ⟩ ≤ 5 := by
  have nc : ∀ (s : Finset X) (x x' : X), x ∈ s → x' ∉ s → NonCentral (idOn s) := by
    intro s x x' h h'
    rw [nonCentral_iff]
    constructor <;> intro e
    · have := DFunLike.congr_fun e x
      rw [idOn_apply, ite_eq_left h] at this; simp at this
    · have := DFunLike.congr_fun e x'
      rw [idOn_apply, ite_eq_right h'] at this; cases this
  have cp : ∀ (σ : Equiv.Perm X) (i : ℕ), Comm σ.toPInj (σ ^ i).toPInj := by
    intro σ i
    rw [comm_perm]; intro z
    rw [toPInj_apply, toPInj_apply, Option.map_some, ← Equiv.Perm.mul_apply,
      ← Equiv.Perm.mul_apply, pow_mul_comm']
  have cs : ∀ (σ : Equiv.Perm X) (s : Finset X), (∀ z, σ z ∈ s ↔ z ∈ s) →
      Comm σ.toPInj (idOn s) := by
    intro σ s h
    rw [comm_perm]; intro z
    rw [idOn_apply, idOn_apply]
    by_cases hz : z ∈ s
    · rw [ite_eq_left hz, ite_eq_left ((h z).2 hz)]; rfl
    · rw [ite_eq_right hz, ite_eq_right (fun h' => hz ((h z).1 h'))]; rfl
  have npe : ∀ (σ τ : Equiv.Perm X) (x : X), σ x ≠ τ x → σ.toPInj ≠ τ.toPInj := by
    intro σ τ x h e
    have := DFunLike.congr_fun e x
    rw [toPInj_apply, toPInj_apply] at this
    exact h (Option.some.inj this)
  have nps : ∀ (σ : Equiv.Perm X) (s : Finset X) (x' : X), x' ∉ s → σ.toPInj ≠ idOn s := by
    intro σ s x h e
    have := DFunLike.congr_fun e x
    rw [toPInj_apply, idOn_apply, ite_eq_right h] at this
    simp at this
  let V := {f : PInj X // NonCentral f}
  let a : V := ⟨_, nonCentral_perm hi⟩
  let e : V := ⟨_, nc s x x' hx.1 hx.2⟩
  let f : V := ⟨_, nc t y y' hy.1 hy.2⟩
  let b : V := ⟨_, nonCentral_perm hj⟩
  have h1 : (commutingGraph X).Adj ⟨α.toPInj, hα⟩ a :=
    ⟨fun h => npe _ _ x hne.1.symm (congrArg Subtype.val h), cp _ _⟩
  have h2 : (commutingGraph X).Adj a e :=
    ⟨fun h => nps _ _ x' hx.2 (congrArg Subtype.val h), cs _ _ hs⟩
  have h3 : (commutingGraph X).Adj e f := by
    refine ⟨fun h => hst ?_, ?_⟩
    · ext z
      have := DFunLike.congr_fun (congrArg Subtype.val h) z
      change idOn s z = idOn t z at this
      rw [idOn_apply, idOn_apply] at this
      by_cases h1 : z ∈ s <;> by_cases h2 : z ∈ t <;> simp_all
    · change Comm (idOn s) (idOn t)
      rw [comm_iff]; intro z
      rw [idOn_apply, idOn_apply]
      by_cases h1 : z ∈ s <;> by_cases h2 : z ∈ t <;> simp [h1, h2, idOn_apply]
  have h4 : (commutingGraph X).Adj f b :=
    ⟨fun h => nps _ _ y' hy.2 (congrArg Subtype.val h).symm, (cs _ _ ht).symm⟩
  have h5 : (commutingGraph X).Adj b ⟨β.toPInj, hβ⟩ :=
    ⟨fun h => npe _ _ y hne.2 (congrArg Subtype.val h), (cp _ _).symm⟩
  exact SimpleGraph.Walk.edist_le (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))))

end StepOne

/-! ### The key lemma on `ZMod n` -/

/-- What is used about `h = φ ∘ (· + Q) ∘ φ⁻¹` on `ZMod n`, `φ = (0 1 ... d)`. -/
structure Move (n : ℕ) (d Q : ℤ) (h : ZMod n → ZMod n) : Prop where
  q1 : 1 ≤ Q
  qd : Q ≤ d
  inj : Function.Injective h
  dn : d + Q < n
  h0 : h 0 = (d + Q : ℤ)
  hx : h (d - Q + 1 : ℤ) = 0
  z1 : ∀ x : ℤ, 1 ≤ x → x ≤ d - Q → h x = (x + Q : ℤ)
  z2 : ∀ x : ℤ, d < x → x < n - Q → h x = (x + Q : ℤ)
  p : ∀ x : ℤ, -Q ≤ x → x ≤ -1 → h x = (x + Q + 1 : ℤ)
  m : ∀ x : ℤ, d - Q + 2 ≤ x → x ≤ d → h x = (x + Q - 1 : ℤ)

section
variable {n : ℕ} {d Q M : ℤ} {h : ZMod n → ZMod n}

lemma icast_inj {a b : ℤ} (e : (a : ZMod n) = b) (h1 : a - b < n) (h2 : b - a < n) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; constructor <;> omega)
  omega

lemma icast_inj2 {a b : ℤ} (e : (a : ZMod n) = b) (h1 : a - b < n) (h2 : b - a < 2 * n) :
    a = b ∨ b = a + n := by
  by_cases h : b - a < n
  · exact Or.inl (icast_inj e h1 h)
  · right
    refine icast_inj (n := n) ?_ (by omega) (by omega)
    push_cast; rw [e]; simp

lemma exists_rep [NeZero n] (Q : ℤ) (x : ZMod n) : ∃ a : ℤ, -Q ≤ a ∧ a < n - Q ∧ x = a := by
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨((x + (Q : ZMod n)).val : ℤ) - Q, ?_, ?_, ?_⟩
  · omega
  · have := ZMod.val_lt (x + (Q : ZMod n)); omega
  · push_cast; rw [ZMod.natCast_zmod_val]; ring

/-- the interval `[-Q, 0]` -/
def InP (n : ℕ) (Q : ℤ) (y : ZMod n) : Prop := ∃ a : ℤ, -Q ≤ a ∧ a ≤ 0 ∧ y = a
/-- the interval `[d-Q+1, d]` -/
def InN (n : ℕ) (d Q : ℤ) (y : ZMod n) : Prop := ∃ a : ℤ, d - Q + 1 ≤ a ∧ a ≤ d ∧ y = a

lemma Move.cover [NeZero n] (H : Move n d Q h) (y : ZMod n) :
    h y = y + Q ∨ InP n Q y ∨ InN n d Q y := by
  obtain ⟨a, h1, h2, rfl⟩ := exists_rep Q y
  have := H.q1; have := H.qd
  by_cases c1 : a ≤ 0
  · exact Or.inr (Or.inl ⟨a, h1, c1, rfl⟩)
  by_cases c2 : a ≤ d - Q
  · left; rw [H.z1 a (by omega) c2]; push_cast; ring
  by_cases c3 : a ≤ d
  · exact Or.inr (Or.inr ⟨a, by omega, c3, rfl⟩)
  · left; rw [H.z2 a (by omega) h2]; push_cast; ring

lemma Move.valP (H : Move n d Q h) {y : ZMod n} (hy : InP n Q y) :
    h y = y + Q + 1 ∨ (y = 0 ∧ h y = y + Q + d) := by
  obtain ⟨a, h1, h2, rfl⟩ := hy
  by_cases c : a = 0
  · right; subst c; rw [Int.cast_zero, H.h0]; push_cast; exact ⟨rfl, by ring⟩
  · left; rw [H.p a h1 (by omega)]; push_cast; ring

lemma Move.valN (H : Move n d Q h) {y : ZMod n} (hy : InN n d Q y) :
    h y = y + Q - 1 ∨ (y = (d - Q + 1 : ℤ) ∧ h y = y + Q - d - 1) := by
  obtain ⟨a, h1, h2, rfl⟩ := hy
  by_cases c : a = d - Q + 1
  · right; subst c; rw [H.hx]; push_cast; exact ⟨rfl, by ring⟩
  · left; rw [H.m a (by omega) h2]; push_cast; ring

lemma InP.not {y : ZMod n} (hy : InP n Q y) {m : ℤ} (h1 : Q < m) (h2 : m < n - Q)
    (hy' : InP n Q (y + m)) : False := by
  obtain ⟨a, a1, a2, rfl⟩ := hy
  obtain ⟨b, b1, b2, e⟩ := hy'
  rw [← Int.cast_add] at e
  have := icast_inj e (by omega) (by omega); omega

lemma InN.not {y : ZMod n} (hy : InN n d Q y) {m : ℤ} (h1 : Q < m) (h2 : m < n - Q)
    (hy' : InN n d Q (y + m)) : False := by
  obtain ⟨a, a1, a2, rfl⟩ := hy
  obtain ⟨b, b1, b2, e⟩ := hy'
  rw [← Int.cast_add] at e
  have := icast_inj e (by omega) (by omega); omega

/-- Among three `M`-translates one is moved by exactly `Q`. -/
lemma Move.exists_three [NeZero n] (H : Move n d Q h) (hM : Q < M) (hn : 3 * M ≤ n) (y : ZMod n) :
    ∃ m : ℤ, (m = 0 ∨ m = M ∨ m = 2 * M) ∧ h (y + m) = y + m + Q := by
  by_contra hc
  push Not at hc
  have c0 := (H.cover (y + (0 : ℤ))).resolve_left (hc 0 (by simp))
  have c1 := (H.cover (y + (M : ℤ))).resolve_left (hc M (by simp))
  have c2 := (H.cover (y + (2 * M : ℤ))).resolve_left (by simpa using hc (2 * M) (by simp))
  rw [Int.cast_zero, add_zero] at c0
  have e : y + ((2 * M : ℤ) : ZMod n) = y + (M : ℤ) + (M : ℤ) := by push_cast; ring
  have hq := H.q1
  rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1
  · exact c0.not hM (by omega) c1
  · rcases c2 with c2 | c2
    · exact c0.not (by omega) (by omega) c2
    · rw [e] at c2; exact c1.not hM (by omega) c2
  · rcases c2 with c2 | c2
    · rw [e] at c2; exact c1.not hM (by omega) c2
    · exact c0.not (by omega) (by omega) c2
  · exact c0.not hM (by omega) c1

lemma periodic_mul {α : Type*} {f : ZMod n → α} {c : ZMod n} (hf : ∀ x, f (x + c) = f x)
    (k : ℤ) (x : ZMod n) : f (x + k * c) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih => rw [← ih x, ← hf (x + (i : ℤ) * c)]; congr 1; push_cast; ring
  | pred i ih => rw [← ih x, ← hf (x + ((-(i : ℤ) - 1 : ℤ) : ZMod n) * c)]; congr 1; push_cast; ring

/-- **Transitivity.** A function invariant under `x ↦ x + M` and `h` is constant. -/
theorem Move.const [NeZero n] (H : Move n d Q h) (hM : Q = M ∨ (Q < M ∧ 3 * M ≤ n))
    {α : Type*} {f : ZMod n → α} (fM : ∀ x, f (x + M) = f x) (fh : ∀ x, f (h x) = f x)
    (x y : ZMod n) : f x = f y := by
  have fQ : ∀ x, f (x + Q) = f x := by
    rcases hM with rfl | ⟨h1, h2⟩
    · exact fM
    intro x
    obtain ⟨m, hm, e⟩ := H.exists_three h1 h2 x
    have fm : ∀ x, f (x + m) = f x := by
      rcases hm with rfl | rfl | rfl
      · simp
      · exact fM
      · intro x; rw [← fM x, ← fM (x + M)]; congr 1; push_cast; ring
    rw [← fm x, ← fh (x + m), e, ← fm (x + Q)]; congr 1; ring
  have hq := H.q1
  have f1 : ∀ x, f (x + 1) = f x := by
    intro x
    obtain ⟨a, -, -, rfl⟩ := exists_rep 0 x
    have e1 := Int.emod_add_mul_ediv a Q
    have e2 := Int.emod_nonneg a (show Q ≠ 0 by omega)
    have e3 := Int.emod_lt_of_pos a (show 0 < Q by omega)
    set r := a % Q
    set k := a / Q
    have key : f ((r - Q : ℤ) + 1) = f (r - Q : ℤ) := by
      rw [← fh ((r - Q : ℤ) : ZMod n), H.p (r - Q) (by omega) (by omega), ← fQ]
      congr 1; push_cast; ring
    have := periodic_mul fQ (k + 1)
    rw [show (a : ZMod n) = (r - Q : ℤ) + ((k + 1 : ℤ) : ZMod n) * Q by
      rw [← e1]; push_cast; ring, add_right_comm, this, this, key]
  obtain ⟨a, -, -, rfl⟩ := exists_rep 0 x
  obtain ⟨b, -, -, rfl⟩ := exists_rep 0 y
  have := periodic_mul f1 (b - a) a
  rw [← this]; congr 1; push_cast; ring

/-- `D` commutes with `x ↦ x + Q` at `x`. -/
def Good (D : ZMod n → ZMod n) (Q : ℤ) (x : ZMod n) : Prop := D (x + Q) = D x + Q

/-- **Case p = q.** -/
theorem Move.fix_zero [NeZero n] (H : Move n d Q h) {D : ZMod n → ZMod n}
    (inj : Function.Injective D) (DQ : ∀ x, D (x + Q) = D x + Q) (Dh : ∀ x, D (h x) = h (D x))
    (hd : (2 * Q ≤ d ∧ d + 2 * Q < n) ∨ (3 * Q = n ∧ d ≤ 2 * Q - 2)) : D 0 = 0 := by
  have hq := H.q1; have hqd := H.qd; have hdn := H.dn
  have S : ∀ x, h x ≠ x + Q → InP n Q (D x) ∨ InN n d Q (D x) := by
    intro x hx
    refine (H.cover (D x)).resolve_left fun e => hx (inj ?_)
    rw [Dh, DQ, e]
  have s0 : h 0 ≠ 0 + Q := by
    rw [H.h0, zero_add]; intro e; have := icast_inj e (by omega) (by omega); omega
  have s1 : h ((-Q : ℤ) : ZMod n) ≠ ((-Q : ℤ) : ZMod n) + Q := by
    rw [H.p _ (by omega) (by omega), ← Int.cast_add]; intro e
    have := icast_inj e (by omega) (by omega); omega
  have D1 : D ((-Q : ℤ) : ZMod n) = D 0 - Q := by
    have := DQ ((-Q : ℤ) : ZMod n)
    rw [show ((-Q : ℤ) : ZMod n) + Q = 0 by push_cast; ring] at this
    rw [this]; ring
  have t0 := S _ s0
  have t1 := S _ s1
  rw [D1] at t1
  rcases hd with ⟨hd1, hd2⟩ | ⟨hn, hd⟩
  · rcases t0 with ⟨a, a1, a2, a3⟩ | ⟨a, a1, a2, a3⟩ <;>
    rcases t1 with ⟨b, b1, b2, b3⟩ | ⟨b, b1, b2, b3⟩ <;>
    · rw [a3, ← Int.cast_sub] at b3
      have := icast_inj b3 (by omega) (by omega)
      first
        | omega
        | (rw [a3, show a = 0 by omega]; simp)
  -- q = 3
  have n0 : ((3 * Q : ℤ) : ZMod n) = 0 := by rw [hn]; simp
  have s2 : h ((Q : ℤ) : ZMod n) ≠ (Q : ZMod n) + Q := by
    rw [H.m _ (by omega) (by omega), ← Int.cast_add]; intro e
    have := icast_inj e (by omega) (by omega); omega
  have t2 := S _ s2
  have D2 : D ((Q : ℤ) : ZMod n) = D 0 + Q := by simpa using DQ 0
  rw [D2] at t2
  -- `D 0` is `0`, `Q` or `-Q`
  have three : D 0 = 0 ∨ D 0 = (Q : ℤ) ∨ D 0 = ((-Q : ℤ) : ZMod n) := by
    obtain ⟨a, a1, a2, a3⟩ := exists_rep Q (D 0)
    rw [a3] at t0 t1 t2 ⊢
    by_contra hc
    push Not at hc
    obtain ⟨c0, c1, c2⟩ := hc
    have c0 : a ≠ 0 := by rintro rfl; simp at c0
    have c1 : a ≠ Q := by rintro rfl; simp at c1
    have c2 : a ≠ -Q := by rintro rfl; simp at c2
    rw [← Int.cast_sub] at t1
    rw [← Int.cast_add] at t2
    rcases t0 with ⟨a, a1, a2, a3⟩ | ⟨a, a1, a2, a3⟩ <;>
    rcases t1 with ⟨b, b1, b2, b3⟩ | ⟨b, b1, b2, b3⟩ <;>
    rcases t2 with ⟨c, c1, c2, c3⟩ | ⟨c, c1, c2, c3⟩ <;>
    · have := icast_inj2 a3 (by omega) (by omega)
      have := icast_inj2 b3 (by omega) (by omega)
      have := icast_inj2 c3 (by omega) (by omega)
      omega
  -- the value `Q` is impossible
  have key : ∀ D : ZMod n → ZMod n, Function.Injective D → (∀ x, D (x + Q) = D x + Q) →
      (∀ x, D (h x) = h (D x)) → D 0 ≠ (Q : ℤ) := by
    intro D inj DQ Dh e0
    have D1 : D ((-Q : ℤ) : ZMod n) = 0 := by
      have := DQ ((-Q : ℤ) : ZMod n)
      rw [show ((-Q : ℤ) : ZMod n) + Q = 0 by push_cast; ring, e0] at this
      simpa using this.symm
    have step : ∀ i : ℤ, 0 ≤ i → i ≤ d - Q → D ((-i : ℤ) : ZMod n) = (Q + i : ℤ) →
        h (D ((-(i + 1) : ℤ) : ZMod n)) = (2 * Q + i : ℤ) := by
      intro i i0 i1 hi
      rw [← Dh, H.p _ (by omega) (by omega),
        show ((-(i + 1) + Q + 1 : ℤ) : ZMod n) = ((-i : ℤ) : ZMod n) + Q by push_cast; ring, DQ, hi]
      push_cast; ring
    have all : ∀ i : ℕ, (i : ℤ) ≤ d - Q → D ((-(i : ℤ) : ℤ) : ZMod n) = (Q + i : ℤ) := by
      intro i
      induction i with
      | zero => intro _; simpa using e0
      | succ i ih =>
        intro hi
        push_cast at hi
        have := step i (by omega) (by omega) (ih (by omega))
        rw [Nat.cast_succ]
        apply H.inj
        rw [this, H.m _ (by omega) (by omega)]
        congr 1; ring
    have last := step (d - Q) (by omega) le_rfl (by
      have := all (d - Q).toNat (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at this)
    rw [show 2 * Q + (d - Q) = d + Q by ring, ← H.h0] at last
    have := inj ((H.inj last).trans D1.symm)
    have := icast_inj this (by omega) (by omega)
    omega
  rcases three with e | e | e
  · exact e
  · exact absurd e (key D inj DQ Dh)
  · exfalso
    refine key (D ∘ D) (inj.comp inj) (fun x => by simp [DQ]) (fun x => by simp [Dh]) ?_
    have : D ((-Q : ℤ) : ZMod n) = ((-Q : ℤ) : ZMod n) - Q := by rw [D1, e]
    simp only [Function.comp]
    rw [e, this]
    push_cast at n0 ⊢
    linear_combination -n0

/-- Among five `M`-translates of `x` and `y` one common translate moves both by exactly `Q`. -/
lemma Move.exists_five [NeZero n] (H : Move n d Q h) (hM : Q < M) (hn : 5 * M ≤ n)
    (x y : ZMod n) : ∃ j : ℕ, j < 5 ∧ h (x + (j * M : ℤ)) = x + (j * M : ℤ) + Q ∧
      h (y + (j * M : ℤ)) = y + (j * M : ℤ) + Q := by
  have hq := H.q1
  let B (z : ZMod n) (j : ℕ) : Prop := h (z + (j * M : ℤ)) ≠ z + (j * M : ℤ) + Q
  have hit : ∀ z, ∃ i k : ℕ, ∀ j < 5, B z j → j = i ∨ j = k := by
    intro z
    have hP : ∃ i : ℕ, ∀ j : ℕ, j < 5 → InP n Q (z + (j * M : ℤ)) → j = i := by
      by_cases hc : ∃ i : ℕ, i < 5 ∧ InP n Q (z + (i * M : ℤ))
      · obtain ⟨i, hi, hc⟩ := hc
        refine ⟨i, fun j hj hj' => ?_⟩
        rcases lt_trichotomy j i with hl | hl | hl
        · exfalso
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
          refine hj'.not (m := (k + 1) * M) (by nlinarith) (by nlinarith) ?_
          convert hc using 1; push_cast; ring
        · exact hl
        · exfalso
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
          refine hc.not (m := (k + 1) * M) (by nlinarith) (by nlinarith) ?_
          convert hj' using 1; push_cast; ring
      · exact ⟨0, fun j hj hj' => absurd ⟨j, hj, hj'⟩ hc⟩
    have hN : ∃ i : ℕ, ∀ j : ℕ, j < 5 → InN n d Q (z + (j * M : ℤ)) → j = i := by
      by_cases hc : ∃ i : ℕ, i < 5 ∧ InN n d Q (z + (i * M : ℤ))
      · obtain ⟨i, hi, hc⟩ := hc
        refine ⟨i, fun j hj hj' => ?_⟩
        rcases lt_trichotomy j i with hl | hl | hl
        · exfalso
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
          refine hj'.not (m := (k + 1) * M) (by nlinarith) (by nlinarith) ?_
          convert hc using 1; push_cast; ring
        · exact hl
        · exfalso
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
          refine hc.not (m := (k + 1) * M) (by nlinarith) (by nlinarith) ?_
          convert hj' using 1; push_cast; ring
      · exact ⟨0, fun j hj hj' => absurd ⟨j, hj, hj'⟩ hc⟩
    obtain ⟨i, hi⟩ := hP
    obtain ⟨k, hk⟩ := hN
    exact ⟨i, k, fun j hj hb => ((H.cover _).resolve_left hb).imp (hi j hj) (hk j hj)⟩
  obtain ⟨a, b, hx⟩ := hit x
  obtain ⟨c, e, hy⟩ := hit y
  by_contra hc
  push Not at hc
  have all : ∀ j < 5, j = a ∨ j = b ∨ j = c ∨ j = e := by
    intro j hj
    by_cases h1 : B x j
    · rcases hx j hj h1 with h | h <;> simp [h]
    · rcases hy j hj (hc j hj (not_not.1 h1)) with h | h <;> simp [h]
  have := all 0; have := all 1; have := all 2; have := all 3; have := all 4
  omega

variable {D : ZMod n → ZMod n}

lemma shift_nat (DM : ∀ x, D (x + M) = D x + M) (j : ℕ) (x : ZMod n) :
    D (x + (j * M : ℤ)) = D x + (j * M : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show x + (((j + 1 : ℕ) : ℤ) * M : ℤ) = x + (j * M : ℤ) + M by push_cast; ring, DM, ih]
    push_cast; ring

/-- `p ≥ 5`, `p < q`. -/
theorem Move.good5 [NeZero n] (H : Move n d Q h) (hM : Q < M) (hn : 5 * M ≤ n)
    (DM : ∀ x, D (x + M) = D x + M) (Dh : ∀ x, D (h x) = h (D x)) (x : ZMod n) :
    D (x + Q) = D x + Q := by
  obtain ⟨j, -, h1, h2⟩ := H.exists_five hM hn x (D x)
  have h3 := Dh (x + (j * M : ℤ))
  rw [h1, shift_nat DM, h2, add_right_comm, shift_nat DM] at h3
  linear_combination h3

/-- `x` has an `M`-translate in each of the two intervals. -/
def Bad (n : ℕ) (d Q M : ℤ) (x : ZMod n) : Prop :=
  ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ InP n Q (x + (i * M : ℤ)) ∧ InN n d Q (x + (j * M : ℤ))

/-- two points of an `M`-orbit moved by the same amount are moved by `Q` -/
lemma Move.eq_moves [NeZero n] (H : Move n d Q h) (hM : Q < M) (hn : 3 * M = n)
    (hd : 2 * d + 1 = n) (hQM : 2 * Q ≠ M + 1) (hd2 : 2 ≤ d) {y : ZMod n} {m : ℤ}
    (hm : m = M ∨ m = 2 * M) (e : h (y + m) - (y + m) = h y - y) : h y = y + Q := by
  have hq := H.q1
  have hqd := H.qd
  have cast0 : ∀ a : ℤ, (a : ZMod n) = 0 → -n < a → a < n → a = 0 := by
    intro a h1 h2 h3
    exact icast_inj (n := n) (b := 0) (by simpa using h1) (by omega) (by omega)
  have d1 : ((2 * d + 1 : ℤ) : ZMod n) = 0 := by rw [hd]; simp
  have spec : ∀ a b : ℤ, b = d - Q + 1 → a = 0 → ∀ m, (m = M ∨ m = 2 * M) →
      ((a : ZMod n) + m = b ∨ (b : ZMod n) + m = a) → False := by
    rintro a b rfl rfl m hm h
    rw [← Int.cast_add, ← Int.cast_add] at h
    rcases h with h | h
    · have := icast_inj h (by omega) (by omega); omega
    · have := icast_inj2 h.symm (by omega) (by omega); omega
  rcases H.cover y with h0 | h0
  · exact h0
  rcases H.cover (y + m) with h1 | h1
  · rw [h1] at e; linear_combination -e
  exfalso
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact h0.not (by omega) (by omega) h1
  · rcases H.valP h0 with a | ⟨a', a⟩ <;> rcases H.valN h1 with b | ⟨b', b⟩ <;> rw [a, b] at e
    · have := cast0 2 (by push_cast; linear_combination -e) (by omega) (by omega); omega
    · have := cast0 (d + 2) (by push_cast; linear_combination -e) (by omega) (by omega); omega
    · have := cast0 (d + 1) (by push_cast; linear_combination -e) (by omega) (by omega); omega
    · exact spec 0 _ rfl rfl m hm (Or.inl (by rw [← b', a']; simp))
  · rcases H.valN h0 with a | ⟨a', a⟩ <;> rcases H.valP h1 with b | ⟨b', b⟩ <;> rw [a, b] at e
    · have := cast0 2 (by push_cast; linear_combination e) (by omega) (by omega); omega
    · have := cast0 (d + 1) (by push_cast; linear_combination e) (by omega) (by omega); omega
    · have := cast0 (d + 2) (by push_cast; linear_combination e) (by omega) (by omega); omega
    · exact spec 0 _ rfl rfl m hm (Or.inr (by rw [← a', b']; simp))
  · exact h0.not (by omega) (by omega) h1

/-- A point which is not bad is good. -/
lemma Move.good_of_not_bad [NeZero n] (H : Move n d Q h) (hM : Q < M) (hn : 3 * M = n)
    (hd : 2 * d + 1 = n) (hQM : 2 * Q ≠ M + 1) (hd2 : 2 ≤ d)
    (DM : ∀ x, D (x + M) = D x + M) (Dh : ∀ x, D (h x) = h (D x)) {x : ZMod n}
    (hb : ¬ Bad n d Q M x) : D (x + Q) = D x + Q := by
  have hq := H.q1
  -- two of the three translates of `x` are moved by `Q`
  have two : ∃ i j : ℕ, (j = i + 1 ∨ j = i + 2) ∧
      h (x + (i * M : ℤ)) = x + (i * M : ℤ) + Q ∧ h (x + (j * M : ℤ)) = x + (j * M : ℤ) + Q := by
    by_contra hc
    have c : ∀ i j : ℕ, (j = i + 1 ∨ j = i + 2) → h (x + (i * M : ℤ)) = x + (i * M : ℤ) + Q →
        h (x + (j * M : ℤ)) = x + (j * M : ℤ) + Q → False :=
      fun i j h1 h2 h3 => hc ⟨i, j, h1, h2, h3⟩
    have two' : ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ (j = i + 1 ∨ j = i + 2) ∧
        h (x + (i * M : ℤ)) ≠ x + (i * M : ℤ) + Q ∧
        h (x + (j * M : ℤ)) ≠ x + (j * M : ℤ) + Q := by
      by_cases a0 : h (x + ((0 : ℕ) * M : ℤ)) = x + ((0 : ℕ) * M : ℤ) + Q
      · exact ⟨1, 2, by omega, by omega, by omega, c 0 1 (by omega) a0, c 0 2 (by omega) a0⟩
      · by_cases a1 : h (x + ((1 : ℕ) * M : ℤ)) = x + ((1 : ℕ) * M : ℤ) + Q
        · exact ⟨0, 2, by omega, by omega, by omega, a0, c 1 2 (by omega) a1⟩
        · exact ⟨0, 1, by omega, by omega, by omega, a0, a1⟩
    obtain ⟨i, j, hi, hj, hij, h1, h2⟩ := two'
    have e : x + (j * M : ℤ) = x + (i * M : ℤ) + (((j - i : ℕ) : ℤ) * M : ℤ) := by
      rcases hij with rfl | rfl <;> simp <;> ring
    have r : Q < ((j - i : ℕ) : ℤ) * M ∧ ((j - i : ℕ) : ℤ) * M < n - Q := by
      rcases hij with rfl | rfl <;> simp <;> omega
    rcases (H.cover _).resolve_left h1 with h1 | h1 <;>
    rcases (H.cover _).resolve_left h2 with h2 | h2
    · rw [e] at h2; exact h1.not r.1 r.2 h2
    · exact hb ⟨i, j, hi, hj, h1, h2⟩
    · exact hb ⟨j, i, hj, hi, h2, h1⟩
    · rw [e] at h2; exact h1.not r.1 r.2 h2
  obtain ⟨i, j, hij, h1, h2⟩ := two
  have e1 := Dh (x + (i * M : ℤ))
  have e2 := Dh (x + (j * M : ℤ))
  rw [h1, shift_nat DM, add_right_comm, shift_nat DM] at e1
  rw [h2, shift_nat DM, add_right_comm, shift_nat DM] at e2
  have := H.eq_moves hM hn hd hQM hd2 (y := D x + (i * M : ℤ)) (m := (j - i : ℤ) * M)
    (by rcases hij with rfl | rfl
        · left; push_cast; ring
        · right; push_cast; ring) (by
      rw [show D x + (i * M : ℤ) + ((j - i : ℤ) * M : ℤ) = D x + (j * M : ℤ) by push_cast; ring,
        ← e1, ← e2]; ring)
  rw [this] at e1
  linear_combination e1

/-- `p = 3`, `q ≥ 7`: nothing is bad. -/
theorem Move.good3 [NeZero n] (H : Move n d Q h) (hM : 2 * Q ≤ M) (hn : 3 * M = n)
    (hd : 2 * d + 1 = n) 
    (DM : ∀ x, D (x + M) = D x + M) (Dh : ∀ x, D (h x) = h (D x)) (x : ZMod n) :
    D (x + Q) = D x + Q := by
  have hq := H.q1
  refine H.good_of_not_bad (by omega) hn hd (by omega) (by omega) DM Dh ?_
  rintro ⟨i, j, hi, hj, ⟨a, a1, a2, ha⟩, ⟨b, b1, b2, hb⟩⟩
  have e : ((b - a : ℤ) : ZMod n) = ((j - i : ℤ) * M : ℤ) := by
    push_cast at ha hb ⊢; linear_combination ha - hb
  interval_cases i <;> interval_cases j <;> norm_num at e <;>
  · rw [← Int.cast_sub] at e
    first
    | (have := icast_inj2 (n := n) (a := b - a) (b := 0) (by simpa using e) (by omega) (by omega)
       omega)
    | (have := icast_inj2 (n := n) (a := b - a) (b := M) (by simpa using e) (by omega) (by omega)
       omega)
    | (have := icast_inj2 (n := n) (a := b - a) (b := 2 * M) (by simpa using e) (by omega) (by omega)
       omega)
    | (have := icast_inj2 (n := n) (a := -M) (b := b - a) (by simpa using e.symm) (by omega) (by omega)
       omega)
    | (have := icast_inj2 (n := n) (a := -(2 * M)) (b := b - a) (by simpa using e.symm) (by omega) (by omega)
       omega)

lemma shift_int (DM : ∀ x, D (x + M) = D x + M) (k : ℤ) (x : ZMod n) :
    D (x + (k * M : ℤ)) = D x + (k * M : ℤ) := by
  have := periodic_mul (f := fun x => D x - x) (c := (M : ZMod n))
    (fun x => by simp only [DM]; ring) k x
  push_cast; linear_combination this

lemma good_shift (DM : ∀ x, D (x + M) = D x + M) (k : ℤ) {x : ZMod n}
    (h : D (x + Q) = D x + Q) : D (x + (k * M : ℤ) + Q) = D (x + (k * M : ℤ)) + Q := by
  rw [add_right_comm, shift_int DM, shift_int DM, h]; ring

/-- the residues mod `5e` which can be bad when `p = 3`, `q = 5` -/
def Res (e a : ℤ) : Prop := ∃ s r : ℤ, a = 5 * e * s + r ∧
  ((-e < 2 * r ∧ r ≤ 0) ∨ (2 * e ≤ r ∧ 2 * r < 5 * e))

lemma res_of_bad {e a : ℤ} (he : 0 < e) (hn : 15 * e = n) (hd : 2 * d + 1 = n)
    (h : Bad n d (3 * e) (5 * e) (a : ZMod n)) : Res e a := by
  obtain ⟨i, j, -, -, ⟨u, u1, u2, hu⟩, ⟨v, v1, v2, hv⟩⟩ := h
  rw [← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub] at hu hv
  obtain ⟨k, hk⟩ := hu
  obtain ⟨l, hl⟩ := hv
  rw [← hn] at hk hl
  obtain ⟨w, hw⟩ : ∃ w : ℤ, v - u = 5 * e * w := ⟨j - i + 3 * l - 3 * k, by linear_combination hl - hk⟩
  have w1 : 0 < w := by by_contra hc; nlinarith
  have w2 : w < 3 := by by_contra hc; nlinarith
  obtain rfl | rfl : w = 1 ∨ w = 2 := by omega
  · exact ⟨-i - 3 * k, u, by linear_combination -hk, Or.inl (by omega)⟩
  · exact ⟨-i - 3 * k - 1, u + 5 * e, by linear_combination -hk, Or.inr (by omega)⟩

lemma not_res {e a : ℤ} (he : 0 < e) (h1 : -5 * e < a) (h2 : a < 20 * e)
    (h : ∀ s : ℤ, -2 ≤ s → s ≤ 4 → ¬ ((-e < 2 * (a - 5 * e * s) ∧ a - 5 * e * s ≤ 0) ∨
      (2 * e ≤ a - 5 * e * s ∧ 2 * (a - 5 * e * s) < 5 * e))) : ¬ Res e a := by
  rintro ⟨s, r, rfl, hr⟩
  refine h s ?_ ?_ (by simpa using hr)
  · have r1 : 2 * r < 5 * e := by omega
    by_contra hc; nlinarith [mul_nonneg he.le (show 0 ≤ -3 - s by omega)]
  · have r1 : -e < 2 * r := by omega
    by_contra hc; nlinarith [mul_nonneg he.le (show 0 ≤ s - 5 by omega)]

/-- `p = 3`, `q = 5`. -/
theorem Move.good35 [NeZero n] {e : ℤ} (H : Move n d (3 * e) h) (he : 2 ≤ e) (hn : 15 * e = n)
    (hd : 2 * d + 1 = n) (inj : Function.Injective D)
    (DM : ∀ x, D (x + (5 * e : ℤ)) = D x + (5 * e : ℤ)) (Dh : ∀ x, D (h x) = h (D x))
    (x : ZMod n) : D (x + (3 * e : ℤ)) = D x + (3 * e : ℤ) := by
  let G (a : ℤ) : Prop := D ((a : ZMod n) + (3 * e : ℤ)) = D a + (3 * e : ℤ)
  have n0 : ((15 * e : ℤ) : ZMod n) = 0 := by rw [hn]; simp
  have g0 : ∀ a, ¬ Res e a → G a := fun a ha =>
    H.good_of_not_bad (by omega) (by omega) hd (by omega) (by omega) DM Dh
      fun hb => ha (res_of_bad (by omega) hn hd hb)
  have gs : ∀ a s, G a → G (5 * e * s + a) := by
    intro a s ha
    have := good_shift DM s ha
    have e1 : ((5 * e * s + a : ℤ) : ZMod n) = (a : ZMod n) + (s * (5 * e) : ℤ) := by
      push_cast; ring
    show D _ = D _ + _
    rw [e1, this]
  have chain : ∀ a, G (a + 3 * e) → G (a + 6 * e) → G (a + 9 * e) → G (a + 12 * e) → G a := by
    intro a g1 g2 g3 g4
    have c1 : D ((a + 3 * e : ℤ) + (3 * e : ℤ) : ZMod n) = _ := g1
    have c2 : D ((a + 6 * e : ℤ) + (3 * e : ℤ) : ZMod n) = _ := g2
    have c3 : D ((a + 9 * e : ℤ) + (3 * e : ℤ) : ZMod n) = _ := g3
    have c4 : D ((a + 12 * e : ℤ) + (3 * e : ℤ) : ZMod n) = _ := g4
    rw [← Int.cast_add, show a + 3 * e + 3 * e = a + 6 * e by ring] at c1
    rw [← Int.cast_add, show a + 6 * e + 3 * e = a + 9 * e by ring] at c2
    rw [← Int.cast_add, show a + 9 * e + 3 * e = a + 12 * e by ring] at c3
    rw [← Int.cast_add, show a + 12 * e + 3 * e = a + 15 * e by ring, Int.cast_add, n0,
      add_zero] at c4
    show D _ = D _ + _
    rw [← Int.cast_add]
    push_cast at c1 c2 c3 c4 n0 ⊢
    linear_combination -c4 - c3 - c2 - c1 - n0
  have g1 : ∀ r, -e < 2 * r → r < 0 → G r := by
    intro r r1 r2
    refine chain r ?_ ?_ ?_ ?_ <;>
    · refine g0 _ (not_res (by omega) (by omega) (by omega) fun s s1 s2 => ?_)
      interval_cases s <;> omega
  have g2 : ∀ r, 2 * e < r → 2 * r < 5 * e → G r := by
    intro r r1 r2
    refine chain r ?_ ?_ ?_ ?_ <;>
    · refine g0 _ (not_res (by omega) (by omega) (by omega) fun s s1 s2 => ?_)
      interval_cases s <;> omega
  have g3 : G (2 * e) := by
    obtain ⟨m, hm, hy⟩ := H.exists_three (M := 5 * e) (by omega) (by omega)
      (D ((2 * e : ℤ) : ZMod n))
    have DM2 : ∀ x, D (x + (2 * (5 * e) : ℤ)) = D x + (2 * (5 * e) : ℤ) := shift_int DM 2
    have k := Dh (((2 * e : ℤ) : ZMod n) + m)
    rcases hm with rfl | rfl | rfl
    · rw [Int.cast_zero, add_zero] at k hy
      rw [hy, H.z1 _ (by omega) (by omega), Int.cast_add] at k
      exact k
    · exfalso
      have g : G (2 * e - 1) := by
        refine g0 _ (not_res (by omega) (by omega) (by omega) fun s s1 s2 => ?_)
        interval_cases s <;> omega
      have g : D _ = D _ + _ := g
      rw [DM, hy, ← Int.cast_add, H.m _ (by omega) (by omega),
        show 2 * e + 5 * e + 3 * e - 1 = (2 * e - 1 + 3 * e) + 5 * e by ring, Int.cast_add, DM,
        Int.cast_add, g] at k
      have := inj (show D ((2 * e - 1 : ℤ) : ZMod n) = D ((2 * e : ℤ) : ZMod n) by
        linear_combination k)
      have := icast_inj this (by omega) (by omega)
      omega
    · exfalso
      have g : G (2 * e + 1) := by
        by_cases he' : 2 * (2 * e + 1) < 5 * e
        · exact g2 _ (by omega) he'
        refine g0 _ (not_res (by omega) (by omega) (by omega) fun s s1 s2 => ?_)
        interval_cases s <;> omega
      have g : D _ = D _ + _ := g
      have e1 : ((2 * e : ℤ) : ZMod n) + ((2 * (5 * e) : ℤ) : ZMod n) = ((-(3 * e) : ℤ) : ZMod n) := by
        push_cast at n0 ⊢; linear_combination n0
      have e2 : ((-(3 * e) + 3 * e + 1 : ℤ) : ZMod n) =
          ((2 * e + 1 : ℤ) : ZMod n) + (3 * e : ℤ) + (2 * (5 * e) : ℤ) := by
        push_cast at n0 ⊢; linear_combination -n0
      rw [DM2, hy, e1, H.p _ (by omega) (by omega), e2, DM2, g] at k
      have := inj (show D ((2 * e + 1 : ℤ) : ZMod n) = D ((2 * e : ℤ) : ZMod n) by
        linear_combination k)
      have := icast_inj this (by omega) (by omega)
      omega
  have g4 : G 0 := by
    refine chain 0 ?_ ?_ ?_ ?_
    pick_goal 4
    · have := gs _ 2 g3
      rwa [show 5 * e * 2 + 2 * e = 0 + 12 * e by ring] at this
    all_goals
      refine g0 _ (not_res (by omega) (by omega) (by omega) fun s s1 s2 => ?_)
      interval_cases s <;> omega
  obtain ⟨a, -, -, rfl⟩ := exists_rep 0 x
  show G a
  by_cases ha : Res e a
  · obtain ⟨s, r, rfl, hr⟩ := ha
    refine gs _ _ ?_
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rcases r2.lt_or_eq with r2 | rfl
      · exact g1 r r1 r2
      · exact g4
    · rcases r1.lt_or_eq with r1 | rfl
      · exact g2 r r1 r2
      · exact g3
  · exact g0 a ha

/-- `D` is the identity. -/
theorem Move.eq_id [NeZero n] (H : Move n d Q h) (hd : 2 * d + 1 = n)
    (hc : (Q = M ∧ (5 * Q ≤ n ∨ (3 * Q = n ∧ 2 ≤ Q))) ∨ (Q < M ∧ 5 * M ≤ n) ∨
      (3 * M = n ∧ 2 * Q ≤ M) ∨ ∃ e, 2 ≤ e ∧ Q = 3 * e ∧ M = 5 * e ∧ 15 * e = n)
    (inj : Function.Injective D)
    (DM : ∀ x, D (x + M) = D x + M) (Dh : ∀ x, D (h x) = h (D x)) (x : ZMod n) : D x = x := by
  have hq := H.q1
  have hqd := H.qd
  have DQ : ∀ x, D (x + Q) = D x + Q := by
    rcases hc with ⟨rfl, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, h1, rfl, rfl, h2⟩
    · exact DM
    · exact H.good5 h1 h2 DM Dh
    · exact H.good3 h2 h1 hd DM Dh
    · exact H.good35 h1 h2 hd inj DM Dh
  have D0 : D 0 = 0 := by
    refine H.fix_zero inj DQ Dh ?_
    rcases hc with ⟨rfl, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, h1, rfl, rfl, h2⟩ <;> omega
  have := H.const (M := M) (by
    rcases hc with ⟨rfl, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, h1, rfl, rfl, h2⟩ <;> omega)
    (f := fun x => D x = x) (fun x => by simp [DM]) (fun x => by simp [Dh, H.inj.eq_iff]) x 0
  exact this.mpr D0

end

/-! ### The explicit pair -/

/-- The map `0 ↦ 1 ↦ 2 ↦ ... ↦ d ↦ 0` on `ZMod n`, other points fixed. -/
def phiFun (n d : ℕ) (y : ZMod n) : ZMod n :=
  if y.val < d then y + 1 else if y.val = d then 0 else y

section
variable {n d : ℕ}

lemma val_int [NeZero n] {a : ℤ} (h0 : 0 ≤ a) (h1 : a < n) : (((a : ZMod n).val : ℕ) : ℤ) = a := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

lemma phi1 [NeZero n] (hd : d < n) {a : ℤ} (h0 : 0 ≤ a) (h1 : a < d) :
    phiFun n d a = (a + 1 : ℤ) := by
  have := val_int (n := n) h0 (by omega)
  rw [phiFun, ite_eq_left (by omega)]; push_cast; rfl

lemma phi2 [NeZero n] (hd : d < n) : phiFun n d (d : ℤ) = 0 := by
  have := val_int (n := n) (a := d) (by omega) (by omega)
  rw [phiFun, ite_eq_right (by omega), ite_eq_left (by omega)]

lemma phi3 [NeZero n] {a : ℤ} (h0 : d < a) (h1 : a < n) : phiFun n d a = a := by
  have := val_int (n := n) (a := a) (by omega) (by omega)
  rw [phiFun, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma phi_bij [NeZero n] (hd : d < n) : Function.Bijective (phiFun n d) := by
  refine Finite.surjective_iff_bijective.1 fun x => ?_
  obtain ⟨a, h1, h2, rfl⟩ := exists_rep 0 x
  by_cases c0 : a = 0
  · exact ⟨_, by rw [phi2 hd, c0]; simp⟩
  by_cases c1 : a ≤ d
  · exact ⟨((a - 1 : ℤ) : ZMod n), by rw [phi1 hd (by omega) (by omega)]; simp⟩
  · exact ⟨a, phi3 (by omega) (by omega)⟩

/-- The permutation `φ = (0 1 ... d)` of `ZMod n`. -/
noncomputable def phi (n d : ℕ) [NeZero n] (hd : d < n) : Equiv.Perm (ZMod n) :=
  Equiv.ofBijective _ (phi_bij hd)

lemma phi_apply [NeZero n] (hd : d < n) (x : ZMod n) : phi n d hd x = phiFun n d x := rfl

/-- The cycle `x ↦ x + 1`. -/
def rot (n : ℕ) : Equiv.Perm (ZMod n) := Equiv.addRight 1

lemma rot_pow (k : ℕ) (x : ZMod n) : (rot n ^ k) x = x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [rot, add_assoc]

/-- `φ (x+1) φ⁻¹`: the cycle `(1 2 ... d 0 d+1 ... n-1)`. -/
noncomputable def bet (n d : ℕ) [NeZero n] (hd : d < n) : Equiv.Perm (ZMod n) :=
  phi n d hd * rot n * (phi n d hd)⁻¹

lemma bet_pow [NeZero n] (hd : d < n) (k : ℕ) :
    bet n d hd ^ k = phi n d hd * rot n ^ k * (phi n d hd)⁻¹ := conj_pow

lemma bet_apply [NeZero n] (hd : d < n) (k : ℕ) (y : ZMod n) :
    (bet n d hd ^ k) (phiFun n d y) = phiFun n d (y + k) := by
  rw [bet_pow, ← phi_apply hd, ← phi_apply hd]
  simp [rot_pow]

lemma move_bet [NeZero n] (hd : d < n) {Q : ℕ} (h1 : 1 ≤ Q) (h2 : Q ≤ d) (h3 : d + Q < n) :
    Move n d Q ⇑(bet n d hd ^ Q : Equiv.Perm (ZMod n)) := by
  have n0 : ((n : ℤ) : ZMod n) = 0 := by simp
  refine ⟨by omega, by omega, Equiv.injective _, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nth_rw 1 [← phi2 hd]
    rw [bet_apply, ← phi3 (n := n) (d := d) (a := (d + Q : ℤ)) (by omega) (by omega)]; push_cast; rfl
  · rw [show ((d : ℤ) - Q + 1) = (d - Q : ℤ) + 1 by ring, ← phi1 hd (by omega) (by omega), bet_apply,
      ← phi2 hd]
    congr 1; push_cast; ring
  · intro x x1 x2
    nth_rw 1 [show x = (x - 1) + 1 by ring]
    rw [← phi1 hd (by omega) (by omega), bet_apply,
      show x + Q = (x + Q - 1) + 1 by ring, ← phi1 hd (by omega) (by omega)]
    congr 1; push_cast; ring
  · intro x x1 x2
    nth_rw 1 [← phi3 (n := n) x1 (by omega)]
    rw [bet_apply, ← phi3 (n := n) (d := d) (a := x + Q) (by omega) (by omega)]
    congr 1; push_cast; ring
  · intro x x1 x2
    have : ((x : ℤ) : ZMod n) = ((n + x : ℤ) : ZMod n) := by push_cast; simp
    rw [this, ← phi3 (n := n) (d := d) (a := n + x) (by omega) (by omega), bet_apply,
      ← phi1 hd (by omega) (by omega)]
    congr 1; push_cast; simp
  · intro x x1 x2
    nth_rw 1 [show x = (x - 1) + 1 by ring]
    rw [← phi1 hd (by omega) (by omega), bet_apply,
      ← phi3 (n := n) (d := d) (a := x + Q - 1) (by omega) (by omega)]
    congr 1; push_cast; ring

/-! ### Only `0` and `1` commute with `α^(n/p)` and `β^(n/q)` -/

/-- Only `0` and `1` commute with both `g` and `h`. -/
def Rig {X : Type*} (g h : Equiv.Perm X) : Prop :=
  ∀ c : PInj X, Comm g.toPInj c → Comm h.toPInj c → c = ⊥ ∨ c = PInj.refl X

lemma Rig.symm {X : Type*} {g h : Equiv.Perm X} (R : Rig g h) : Rig h g :=
  fun c a b => R c b a

lemma Rig.inv {X : Type*} {g h : Equiv.Perm X} (R : Rig g⁻¹ h⁻¹) : Rig g h :=
  fun c a b => R c ((K c).inv_mem a) ((K c).inv_mem b)

lemma Rig.conj {X : Type*} {g h : Equiv.Perm X} (R : Rig g h) (τ : Equiv.Perm X) :
    Rig (τ * g * τ⁻¹) (τ * h * τ⁻¹) := by
  intro c hg hh
  let c' : PInj X := ⟨fun x => (c (τ x)).map τ.symm, by
    intro x y z h1 h2
    obtain ⟨u, u1, u2⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨v, v1, v2⟩ := Option.map_eq_some_iff.1 h2
    obtain rfl := τ.symm.injective (u2.trans v2.symm)
    exact τ.injective (c.inj u1 v1)⟩
  have hc' : ∀ x, c' x = (c (τ x)).map τ.symm := fun _ => rfl
  have go : ∀ g : Equiv.Perm X, Comm (τ * g * τ⁻¹).toPInj c → Comm g.toPInj c' := by
    intro g hg
    rw [comm_perm] at hg ⊢
    intro x
    have := hg (τ x)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    rw [hc', hc', this]
    cases c (τ x) <;> simp
  have back : ∀ y, c y = (c' (τ.symm y)).map τ := by
    intro y; rw [hc']; simp only [Equiv.apply_symm_apply]; cases c y <;> simp
  rcases R c' (go g hg) (go h hh) with e | e
  · left; refine PInj.ext fun y => ?_
    rw [back, e]; rfl
  · right; refine PInj.ext fun y => ?_
    rw [back, e]; simp [PInj.refl_apply]

/-- the arithmetic condition used for `M = n/p ≥ Q = n/q` -/
def Cond (n : ℕ) (M Q : ℕ) : Prop :=
  (Q = M ∧ (5 * Q ≤ n ∨ (3 * Q = n ∧ 2 ≤ Q))) ∨ (Q < M ∧ 5 * M ≤ n) ∨
      (3 * M = n ∧ 2 * Q ≤ M) ∨ ∃ e, 2 ≤ e ∧ Q = 3 * e ∧ M = 5 * e ∧ 15 * e = n

lemma rig_le [NeZero n] (hd : d < n) (hn : 2 * d + 1 = n) {M Q : ℕ} (hQ : 1 ≤ Q)
    (hc : Cond n M Q) : Rig (rot n ^ M) (bet n d hd ^ Q) := by
  have H : Move n d Q ⇑(bet n d hd ^ Q : Equiv.Perm (ZMod n)) := by
    apply move_bet hd hQ <;>
    rcases hc with ⟨rfl, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, h1, rfl, rfl, h2⟩ <;> omega
  intro c h1 h2
  rw [comm_perm] at h1 h2
  have h1 : ∀ x, c (x + (M : ℤ)) = (c x).map (· + ((M : ℤ) : ZMod n)) := by
    intro x
    have := h1 x
    rw [rot_pow] at this
    rw [Int.cast_natCast, this]
    cases c x with
    | none => rfl
    | some y => simp only [Option.map_some, rot_pow]
  have hconst := H.const (M := M) (by
    rcases hc with ⟨rfl, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, h1, rfl, rfl, h2⟩ <;> omega)
    (f := fun x => c x = none) (fun x => by simp only [h1, Option.map_eq_none_iff])
    (fun x => by simp only [h2, Option.map_eq_none_iff])
  by_cases h0 : c 0 = none
  · left; exact PInj.ext fun x => (hconst x 0).mpr h0
  right
  have ht : ∀ x, ∃ y, c x = some y := fun x =>
    Option.ne_none_iff_exists'.1 fun e => h0 ((hconst 0 x).mpr e)
  choose D hD using ht
  refine PInj.ext fun x => ?_
  rw [hD, PInj.refl_apply]
  congr 1
  refine H.eq_id (M := M) (by omega) ?_ (fun x y hxy => c.inj (hD x) (by rw [hxy]; exact hD y))
    (fun x => ?_) (fun x => ?_) x
  · rcases hc with ⟨rfl, h1 | h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨e, h1, rfl, rfl, h2⟩
    · left; omega
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; exact ⟨e, by omega, by push_cast; rfl, by push_cast; rfl, by omega⟩
  · have := h1 x
    rw [hD, hD] at this; exact Option.some.inj this
  · have := h2 x
    rw [hD, hD] at this; exact Option.some.inj this

/-- the reflection `x ↦ d - x` -/
def refl' (n d : ℕ) : Equiv.Perm (ZMod n) := Equiv.subLeft (d : ZMod n)

lemma refl'_apply (x : ZMod n) : refl' n d x = d - x := rfl

lemma phi_refl [NeZero n] (hd : d < n) :
    phi n d hd * refl' n d * phi n d hd = refl' n d := by
  refine Equiv.ext fun x => ?_
  obtain ⟨a, h1, h2, rfl⟩ := exists_rep 0 x
  simp only [Equiv.Perm.mul_apply, refl'_apply, phi_apply]
  have n0 : ((n : ℤ) : ZMod n) = 0 := by simp
  by_cases c1 : a < d
  · rw [phi1 hd (by omega) c1, show (d : ZMod n) - ((a + 1 : ℤ) : ZMod n) = ((d - a - 1 : ℤ) : ZMod n) by
      push_cast; ring, phi1 hd (by omega) (by omega)]
    push_cast; ring
  by_cases c2 : a = d
  · rw [c2, phi2 hd, show (d : ZMod n) - 0 = ((d : ℤ) : ZMod n) by simp, phi2 hd]; simp
  · rw [phi3 (by omega) (by omega), show (d : ZMod n) - (a : ZMod n) = ((n + d - a : ℤ) : ZMod n) by
      push_cast; simp, phi3 (by omega) (by omega)]

lemma refl_rot (k : ℕ) : refl' n d * rot n ^ k * (refl' n d)⁻¹ = (rot n ^ k)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Equiv.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, rot_pow, refl'_apply]
  ring

lemma rig_ge [NeZero n] (hd : d < n) {M Q : ℕ}
    (R : Rig (rot n ^ Q) (bet n d hd ^ M)) : Rig (rot n ^ M) (bet n d hd ^ Q) := by
  have := (R.conj (phi n d hd * refl' n d)).symm
  refine Rig.inv ?_
  convert this using 1
  · rw [bet_pow, ← refl_rot (d := d) M]
    have e := phi_refl hd
    calc _ = (phi n d hd * refl' n d * phi n d hd) * rot n ^ M *
          (phi n d hd * refl' n d * phi n d hd)⁻¹ := by rw [e]
      _ = _ := by group
  · rw [bet_pow, mul_inv_rev, mul_inv_rev, ← refl_rot (d := d) Q]; group

end

/-! ### The upper bound 5 (Proposition 6.13 of the source) -/

section
variable {X : Type*} [DecidableEq X]

lemma nc_idOn {s : Finset X} {x x' : X} (h : x ∈ s) (h' : x' ∉ s) : NonCentral (idOn s) := by
  rw [nonCentral_iff]
  constructor <;> intro e
  · have := DFunLike.congr_fun e x
    rw [idOn_apply, ite_eq_left h] at this; simp at this
  · have := DFunLike.congr_fun e x'
    rw [idOn_apply, ite_eq_right h'] at this; cases this

lemma comm_idOn {f : PInj X} {s : Finset X} (h : ∀ x y, f x = some y → (x ∈ s ↔ y ∈ s)) :
    Comm f (idOn s) := by
  rw [comm_iff]; intro x
  rw [idOn_apply]
  cases hx : f x with
  | none => by_cases hs : x ∈ s <;> simp [hs, hx]
  | some y =>
    have := h x y hx
    by_cases hs : x ∈ s
    · simp [hs, hx, idOn_apply, this.1 hs]
    · simp [hs, idOn_apply, mt this.2 hs]

lemma comm_idOn_idOn (s t : Finset X) : Comm (idOn s) (idOn t) := by
  refine comm_idOn fun x y h => ?_
  rw [idOn_apply] at h
  split_ifs at h
  rw [Option.some.inj h]

omit [DecidableEq X] in
lemma edist_le_one {f g : {f : PInj X // NonCentral f}} (h : Comm f.1 g.1) :
    (commutingGraph X).edist f g ≤ 1 := by
  by_cases e : f = g
  · rw [e, SimpleGraph.edist_self]; exact bot_le
  · have : (commutingGraph X).Adj f g := ⟨e, h⟩
    exact SimpleGraph.Walk.edist_le (.cons this .nil)

/-- `f` is within distance 2 of an idempotent -/
def Near (f : PInj X) : Prop := ∃ g : PInj X, NonCentral g ∧ Comm f g ∧
  ∃ s : Finset X, (∃ x, x ∈ s) ∧ (∃ x, x ∉ s) ∧ Comm g (idOn s)

lemma edist_le_five_of_near {f g : {f : PInj X // NonCentral f}} (hf : Near f.1) (hg : Near g.1) :
    (commutingGraph X).edist f g ≤ 5 := by
  obtain ⟨a, na, c1, s, ⟨x, hx⟩, ⟨x', hx'⟩, c2⟩ := hf
  obtain ⟨b, nb, c3, t, ⟨y, hy⟩, ⟨y', hy'⟩, c4⟩ := hg
  let A : {f : PInj X // NonCentral f} := ⟨a, na⟩
  let B : {f : PInj X // NonCentral f} := ⟨b, nb⟩
  let S : {f : PInj X // NonCentral f} := ⟨_, nc_idOn hx hx'⟩
  let T : {f : PInj X // NonCentral f} := ⟨_, nc_idOn hy hy'⟩
  let G := commutingGraph X
  have h1 : G.edist f A ≤ 1 := edist_le_one c1
  have h2 : G.edist A S ≤ 1 := edist_le_one c2
  have h3 : G.edist S T ≤ 1 := edist_le_one (comm_idOn_idOn s t)
  have h4 : G.edist T B ≤ 1 := edist_le_one c4.symm
  have h5 : G.edist B g ≤ 1 := edist_le_one c3.symm
  calc G.edist f g ≤ G.edist f A + G.edist A g := G.edist_triangle
    _ ≤ G.edist f A + (G.edist A S + G.edist S g) := by gcongr; exact G.edist_triangle
    _ ≤ G.edist f A + (G.edist A S + (G.edist S T + G.edist T g)) := by
        gcongr; exact G.edist_triangle
    _ ≤ G.edist f A + (G.edist A S + (G.edist S T + (G.edist T B + G.edist B g))) := by
        gcongr; exact G.edist_triangle
    _ ≤ 1 + (1 + (1 + (1 + 1))) := by gcongr
    _ = 5 := by norm_num

/-- iterates of a partial map -/
def iter (f : PInj X) : ℕ → PInj X
  | 0 => PInj.refl X
  | m + 1 => (iter f m).trans f

omit [DecidableEq X] in
lemma iter_comm (f : PInj X) (m : ℕ) : Comm f (iter f m) := by
  induction m with
  | zero =>
    rw [comm_iff]; intro x
    change (f x).bind some = (some x).bind f
    cases h : f x <;> simp [h]
  | succ m ih =>
    unfold Comm at *
    change f.trans ((iter f m).trans f) = ((iter f m).trans f).trans f
    rw [← PInj.trans_assoc, ih]

omit [DecidableEq X] in
lemma iter_succ_apply (f : PInj X) (m : ℕ) (x : X) : iter f (m + 1) x = (iter f m x).bind f := rfl

omit [DecidableEq X] in
lemma iter_succ_apply' (f : PInj X) (m : ℕ) (x : X) :
    iter f (m + 1) x = (f x).bind (iter f m) :=
  (comm_iff.1 (iter_comm f m) x).symm

omit [DecidableEq X] in
lemma iter_add (f : PInj X) (a b : ℕ) (x : X) :
    iter f (a + b) x = (iter f a x).bind (iter f b) := by
  induction b with
  | zero => change _ = (iter f a x).bind some; simp
  | succ b ih =>
    rw [← add_assoc, iter_succ_apply, ih, Option.bind_assoc]; rfl

variable [Fintype X]

/-- a non-total map -/
lemma near_of_partial (h3 : 2 < Fintype.card X) {f : PInj X} (hf : NonCentral f) {x0 : X}
    (hx0 : f x0 = none) : Near f := by
  classical
  let S : Finset X := Finset.univ.filter fun x => ∀ m, iter f m x ≠ none
  have hS : ∀ x, x ∈ S ↔ ∀ m, iter f m x ≠ none := fun x => by simp [S]
  have hx0S : x0 ∉ S := by
    rw [hS]; intro h; exact h 1 (by rw [iter_succ_apply']; simp [hx0])
  by_cases hne : ∃ x, x ∈ S
  · refine ⟨f, hf, rfl, S, hne, ⟨x0, hx0S⟩, comm_idOn fun x y hxy => ?_⟩
    rw [hS, hS]
    constructor
    · intro h m; have := h (m + 1); rwa [iter_succ_apply', hxy] at this
    · intro h m
      cases m with
      | zero => change some x ≠ none; simp
      | succ m => rw [iter_succ_apply', hxy]; exact h m
  -- nilpotent
  push Not at hne
  have hm : ∀ x, ∃ m, iter f m x = none := by
    intro x; have := hne x; rw [hS] at this; push Not at this; exact this
  choose m hm using hm
  have hN : iter f (∑ x, m x) = ⊥ := by
    refine PInj.ext fun x => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
    rw [hk, iter_add, hm]; rfl
  have hex : ∃ N, iter f N = ⊥ := ⟨_, hN⟩
  let N := Nat.find hex
  have N1 : iter f N = ⊥ := Nat.find_spec hex
  have N2 : ∀ k < N, iter f k ≠ ⊥ := fun k hk => Nat.find_min hex hk
  have hfb := ne_bot hf
  have i1 : iter f 1 = f := PInj.ext fun x => by rw [iter_succ_apply]; rfl
  have hN2 : 2 ≤ N := by
    by_contra hc
    have : N = 0 ∨ N = 1 := by omega
    rcases this with h | h
    · rw [h] at N1
      have := DFunLike.congr_fun N1 x0
      change some x0 = none at this; cases this
    · rw [h, i1] at N1; exact hfb N1
  set g := iter f (N - 1) with hg
  have g0 : g ≠ ⊥ := N2 _ (by omega)
  have gg : ∀ x y, g x = some y → g y = none := by
    intro x y hxy
    have : iter f (N + (N - 1 - 1)) x = none := by rw [iter_add, N1]; rfl
    rw [show N + (N - 1 - 1) = (N - 1) + (N - 1) by omega, iter_add, ← hg, hxy] at this
    exact this
  obtain ⟨x, y, hxy⟩ : ∃ x y, g x = some y := by
    by_contra hc
    push Not at hc
    exact g0 (PInj.ext fun x => Option.eq_none_iff_forall_ne_some.2 (hc x))
  have gyn := gg x y hxy
  refine ⟨g, ?_, iter_comm f _, {x, y}, ⟨x, by simp⟩, ?_, comm_idOn fun a b hab => ?_⟩
  · rw [nonCentral_iff]
    refine ⟨g0, fun e => ?_⟩
    rw [e, PInj.refl_apply] at gyn; cases gyn
  · by_contra hc
    push Not at hc
    have : Finset.univ ⊆ ({x, y} : Finset X) := fun z _ => hc z
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [Finset.card_univ] at this; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · right; exact Option.some.inj (hab.symm.trans hxy)
      · rw [gyn] at hab; cases hab
    · rintro (rfl | rfl)
      · rw [gg a b hab] at hxy; cases hxy
      · left; exact g.inj hab hxy

/-- a permutation -/
lemma near_of_perm (h3 : ¬ (Fintype.card X).Prime) {σ : Equiv.Perm X}
    (hσ : NonCentral σ.toPInj) : Near σ.toPInj := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra hc
    push Not at hc
    exact ne_refl hσ (PInj.ext fun x => by rw [toPInj_apply, hc]; rfl)
  -- the orbit of `x` under `τ`
  have orb : ∀ τ : Equiv.Perm X, (∃ y, ∀ i : ℕ, (τ ^ i) x ≠ y) →
      ∃ s : Finset X, (∃ x, x ∈ s) ∧ (∃ x, x ∉ s) ∧ Comm τ.toPInj (idOn s) := by
    rintro τ ⟨y, hy⟩
    let S : Finset X := Finset.univ.filter fun z => ∃ i : ℕ, (τ ^ i) x = z
    have hS : ∀ z, z ∈ S ↔ ∃ i : ℕ, (τ ^ i) x = z := fun z => by simp [S]
    refine ⟨S, ⟨x, (hS x).2 ⟨0, rfl⟩⟩, ⟨y, by rw [hS]; push Not; exact hy⟩,
      comm_idOn fun a b hab => ?_⟩
    rw [toPInj_apply] at hab
    obtain rfl := Option.some.inj hab
    rw [hS, hS]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i + 1, by rw [pow_succ']; rfl⟩
    · rintro ⟨i, hi⟩
      refine ⟨i + (orderOf τ - 1), τ.injective ?_⟩
      rw [← hi, ← Equiv.Perm.mul_apply, ← pow_succ']
      have := orderOf_pos τ
      rw [show i + (orderOf τ - 1) + 1 = i + orderOf τ by omega, pow_add, pow_orderOf_eq_one,
        mul_one]
  by_cases ho : ∃ y, ∀ i : ℕ, (σ ^ i) x ≠ y
  · obtain ⟨s, h1, h2, h3⟩ := orb σ ho
    exact ⟨σ.toPInj, hσ, rfl, s, h1, h2, h3⟩
  push Not at ho
  have full : IsFullCycle σ := by
    refine isFullCycle_of_powers (N := orderOf σ) σ x (fun y hy => ?_) (fun y => ?_)
    · obtain ⟨i, rfl⟩ := ho y
      apply hx
      apply (σ ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ']; exact hy
    · obtain ⟨i, rfl⟩ := ho y
      exact ⟨⟨i % orderOf σ, Nat.mod_lt _ (orderOf_pos σ)⟩, by rw [pow_mod_orderOf]⟩
  have hn := full.orderOf
  have h1 : Fintype.card X ≠ 1 := by
    intro h
    rw [h, orderOf_eq_one_iff] at hn
    exact hx (by rw [hn]; rfl)
  have h0 : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨a, ⟨b, hab⟩, ha1, ha2⟩ := Nat.exists_dvd_of_not_prime2 (by omega) h3
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · omega
    · exact h
  obtain ⟨s, h4, h5, h6⟩ := orb (σ ^ a) (by
    by_contra hc
    push Not at hc
    have : Finset.univ ⊆ (Finset.range b).image fun i => ((σ ^ a) ^ i) x := by
      intro y _
      obtain ⟨i, rfl⟩ := hc y
      refine Finset.mem_image.2 ⟨i % b, Finset.mem_range.2 (Nat.mod_lt _ hb), ?_⟩
      have hb1 : (σ ^ a) ^ b = 1 := by rw [← pow_mul, ← hab, ← hn, pow_orderOf_eq_one]
      change ((σ ^ a) ^ (i % b)) x = _
      rw [← pow_mod_orderOf (σ ^ a) i, ← pow_mod_orderOf (σ ^ a) (i % b),
        Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one hb1)]
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_univ, Finset.card_range] at this
    nlinarith)
  refine ⟨(σ ^ a).toPInj, ?_, ?_, s, h4, h5, h6⟩
  · have : σ ^ a ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    obtain ⟨z, hz⟩ : ∃ z, (σ ^ a) z ≠ z := by
      by_contra hc; push Not at hc; exact this (Equiv.ext hc)
    exact nonCentral_perm hz
  · exact (K σ.toPInj).pow_mem (show σ ∈ K σ.toPInj from rfl) a |>.symm

/-- **The upper bound.** If `|X|` is composite, any two vertices of the commuting graph of `I(X)`
are at distance at most 5. -/
theorem edist_le_five_all (h2 : 2 < Fintype.card X) (h3 : ¬ (Fintype.card X).Prime)
    (f g : {f : PInj X // NonCentral f}) : (commutingGraph X).edist f g ≤ 5 := by
  have near : ∀ f : {f : PInj X // NonCentral f}, Near f.1 := by
    rintro ⟨f, hf⟩
    by_cases h : ∃ x, f x = none
    · obtain ⟨x, hx⟩ := h; exact near_of_partial h2 hf hx
    push Not at h
    choose d hd using fun x => Option.ne_none_iff_exists'.1 (h x)
    have inj : Function.Injective d := fun x y hxy => f.inj (hd x) (by rw [hxy]; exact hd y)
    let σ : Equiv.Perm X := Equiv.ofBijective d (Finite.injective_iff_bijective.1 inj)
    obtain rfl : f = σ.toPInj := PInj.ext fun x => by rw [hd]; rfl
    exact near_of_perm h3 hf
  exact edist_le_five_of_near (near f) (near g)

end

/-! ### The theorem -/

lemma cond_of {n p q : ℕ} (hn : Odd n) (hnp : ¬ n.Prime) (hp : p.Prime)
    (hq : q.Prime) (pn : p ∣ n) (qn : q ∣ n) (hpq : p ≤ q) :
    Cond n (n / p) (n / q) ∨ (n = 15 ∧ n / p = 5 ∧ n / q = 3) := by
  have odd : ∀ r, r.Prime → r ∣ n → r = 3 ∨ 5 ≤ r := by
    intro r hr hrn
    have h2 := hr.two_le
    have : r ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 hrn)
    have : r ≠ 4 := by rintro rfl; revert hr; norm_num
    omega
  have n0 : 0 < n := hn.pos
  obtain ⟨M, rfl⟩ := pn
  obtain ⟨Q, hQ⟩ := qn
  have e1 : p * M / p = M := Nat.mul_div_cancel_left _ hp.pos
  have e2 : p * M / q = Q := by rw [hQ]; exact Nat.mul_div_cancel_left _ hq.pos
  rw [e1, e2]
  have M0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · simp at n0
    · exact h
  have M1 : M ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
  by_cases h15 : p = 3 ∧ q = 5 ∧ M = 5
  · obtain ⟨rfl, rfl, rfl⟩ := h15; right; omega
  left
  rcases hpq.eq_or_lt with rfl | hlt
  · obtain rfl : M = Q := Nat.eq_of_mul_eq_mul_left hp.pos hQ
    left
    rcases odd p hp ⟨M, rfl⟩ with rfl | h5
    · exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
    · exact ⟨rfl, Or.inl (by nlinarith)⟩
  right
  have hQM : Q < M := by by_contra hc; nlinarith
  rcases odd p hp ⟨M, rfl⟩ with rfl | h5
  · right
    rcases odd q hq ⟨Q, hQ⟩ with rfl | h5
    · omega
    have h6 : q ≠ 6 := by rintro rfl; revert hq; norm_num
    by_cases h : q = 5
    · subst h
      have : M ≠ 5 := fun h => h15 ⟨rfl, rfl, h⟩
      right
      exact ⟨M / 5, by omega, by omega, by omega, by omega⟩
    · left; exact ⟨rfl, by nlinarith [show 7 ≤ q by omega]⟩
  · left; exact ⟨hQM, by nlinarith⟩

/-! `n = 15`, `p = 3`, `q = 5`: a finite check. -/

def h15 : Fin 15 → Fin 15 := ![10, 4, 5, 6, 7, 0, 8, 9, 11, 12, 13, 14, 1, 2, 3]
def g15 : Fin 15 → Fin 15 := ![5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2, 3, 4]

lemma rigid15' : Rigid g15 h15 :=
  rigid_of_words g15 h15 ![[], [true, false, true, true, false, false], [false, false, false], [true, false, false], [false, true, false, true, true, false, false], [true], [false, true, false, false], [true, false, false, false], [true, true, false, false], [false, true, false, false, false], [false], [false, true, true, false, false], [true, true, false, false, false], [false, false], [false, false, true, true, false, false]]
    (by decide +kernel) (by decide +kernel)

lemma g15_eq : ∀ x : ZMod 15, x + ((5 : ℕ) : ZMod 15) = (id g15 : ZMod 15 → ZMod 15) x := by
  change ∀ x : Fin 15, x + 5 = g15 x
  decide +kernel

lemma h15_eq : ∀ y : ZMod 15, phiFun 15 7 (y + ((3 : ℕ) : ZMod 15)) =
    (id h15 : ZMod 15 → ZMod 15) (phiFun 15 7 y) := by
  change ∀ y : Fin 15, (id (phiFun 15 7) : Fin 15 → Fin 15) (y + 3) =
    h15 ((id (phiFun 15 7) : Fin 15 → Fin 15) y)
  decide +kernel

lemma rig15 (hd : 7 < 15) : Rig (rot 15 ^ 5) (bet 15 7 hd ^ 3) := by
  intro c h1 h2
  refine rigid15'.apply (σ := rot 15 ^ 5) (τ := bet 15 7 hd ^ 3) (fun x => ?_) (fun x => ?_) h1 h2
  · exact (rot_pow (n := 15) 5 x).trans (g15_eq x)
  · obtain ⟨y, rfl⟩ := (phi_bij hd).2 x
    exact (bet_apply (n := 15) hd 3 y).trans (h15_eq y)

lemma rot_full (n : ℕ) [NeZero n] (hn : 1 < n) : IsFullCycle (rot n) := by
  have : Fact (1 < n) := ⟨hn⟩
  refine isFullCycle_of_powers (N := n) (rot n) 0 (fun y => by simp [rot]) (fun y => ?_)
  exact ⟨⟨y.val, y.val_lt⟩, by rw [rot_pow]; simp⟩

lemma bet_full (n d : ℕ) [NeZero n] (hn : 1 < n) (hd : d < n) : IsFullCycle (bet n d hd) := by
  have : Fact (1 < n) := ⟨hn⟩
  refine isFullCycle_of_powers (N := n) (bet n d hd) (phiFun n d 0) (fun y => ?_) (fun y => ?_)
  · obtain ⟨z, rfl⟩ := (phi_bij hd).2 y
    have := bet_apply hd 1 z
    rw [pow_one] at this
    rw [this]; intro e
    have := (phi_bij hd).1 e
    simp at this
  · obtain ⟨z, rfl⟩ := (phi_bij hd).2 y
    exact ⟨⟨z.val, z.val_lt⟩, by rw [bet_apply]; simp⟩

/-- **Explicit form, lower bound.** For every odd composite `n` the cycles
`α = (0 1 ... n-1)` and `β = (1 2 ... d 0 d+1 ... n-1)`, `d = (n-1)/2`, are at distance `≥ 5`. -/
theorem explicit_ge {n d : ℕ} [NeZero n] (hd : d < n) (hnd : 2 * d + 1 = n) (h1 : 1 < n)
    (hnp : ¬ n.Prime) (hα : NonCentral (rot n).toPInj)
    (hβ : NonCentral (bet n d hd).toPInj) :
    5 ≤ (commutingGraph (ZMod n)).edist ⟨(rot n).toPInj, hα⟩ ⟨(bet n d hd).toPInj, hβ⟩ := by
  have hodd : Odd n := ⟨d, hnd.symm⟩
  refine five_le_edist (rot_full n h1) (bet_full n d h1 hd) ?_ hα hβ
  intro p q hp hq pn qn
  rw [ZMod.card] at pn qn ⊢
  have pos : ∀ r, r.Prime → r ∣ n → 1 ≤ n / r := fun r hr hrn =>
    Nat.div_pos (Nat.le_of_dvd (by omega) hrn) hr.pos
  have go : ∀ p q, p.Prime → q.Prime → p ∣ n → q ∣ n → p ≤ q →
      Rig (rot n ^ (n / p)) (bet n d hd ^ (n / q)) := by
    intro p q hp hq pn qn h
    rcases cond_of hodd hnp hp hq pn qn h with hc | ⟨rfl, h5, h3⟩
    · exact rig_le hd hnd (pos q hq qn) hc
    · obtain rfl : d = 7 := by omega
      rw [h5, h3]
      exact rig15 hd
  rcases le_total p q with h | h
  · exact go p q hp hq pn qn h
  · exact rig_ge hd (go q p hq hp qn pn h)

/-- **Explicit form.** They are at distance exactly 5. -/
theorem explicit_eq {n d : ℕ} [NeZero n] (hd : d < n) (hnd : 2 * d + 1 = n) (h1 : 1 < n)
    (hnp : ¬ n.Prime) (hα : NonCentral (rot n).toPInj) (hβ : NonCentral (bet n d hd).toPInj) :
    (commutingGraph (ZMod n)).edist ⟨(rot n).toPInj, hα⟩ ⟨(bet n d hd).toPInj, hβ⟩ = 5 :=
  le_antisymm (edist_le_five_all (by rw [ZMod.card]; omega) (by rwa [ZMod.card]) _ _)
    (explicit_ge hd hnd h1 hnp hα hβ)

/-- **Theorem A, first half.** For every odd composite `n` there are `n`-cycles `α`, `β` at
distance exactly 5 in the commuting graph of `I_n`. -/
theorem exists_dist_five (n : ℕ) (hodd : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ α β : Equiv.Perm (Fin n), IsFullCycle α ∧ IsFullCycle β ∧
      ∃ (hα : NonCentral α.toPInj) (hβ : NonCentral β.toPInj),
        (commutingGraph (Fin n)).edist ⟨α.toPInj, hα⟩ ⟨β.toPInj, hβ⟩ = 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, hnd⟩ := hodd
  have hd : d < k + 1 := by omega
  have nc : ∀ σ : Equiv.Perm (Fin (k + 1)), IsFullCycle σ → NonCentral σ.toPInj := by
    intro σ hσ
    refine nonCentral_perm (x := 0) ?_
    rw [← Equiv.Perm.mem_supportFinset_iff, hσ.2]; exact Finset.mem_univ _
  have fa : IsFullCycle (X := Fin (k + 1)) (rot (k + 1)) := rot_full (k + 1) h1
  have fb : IsFullCycle (X := Fin (k + 1)) (bet (k + 1) d hd) := bet_full (k + 1) d h1 hd
  refine ⟨rot (k + 1), bet (k + 1) d hd, fa, fb, nc _ fa, nc _ fb, ?_⟩
  exact explicit_eq hd hnd.symm h1 hnp _ _

/-- **Theorem A.** For every odd composite `n` the commuting graph of `I_n` has diameter 5. -/
theorem ediam_eq_five (n : ℕ) (hodd : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    (commutingGraph (Fin n)).ediam = 5 := by
  obtain ⟨α, β, -, -, hα, hβ, h⟩ := exists_dist_five n hodd h1 hnp
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun f g => ?_)
    (h ▸ SimpleGraph.edist_le_ediam)
  refine edist_le_five_all ?_ (by simpa using hnp) f g
  obtain ⟨d, rfl⟩ := hodd
  rw [Fintype.card_fin]; omega

/-- The same for the `ℕ`-valued diameter. -/
theorem diam_eq_five (n : ℕ) (hodd : Odd n) (h1 : 1 < n) (hnp : ¬ n.Prime) :
    (commutingGraph (Fin n)).diam = 5 := by
  rw [SimpleGraph.diam, ediam_eq_five n hodd h1 hnp]; rfl

end IX

#print axioms IX.criterion
#print axioms IX.edist_le_five_all
#print axioms IX.explicit_eq
#print axioms IX.exists_dist_five
#print axioms IX.ediam_eq_five
#print axioms IX.diam_eq_five
