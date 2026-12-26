import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic

namespace IX

/-!
# Theorem A: distance 5 between two n-cycles in the commuting graph of `I_n`

Source: J. Araujo, W. Bentz, J. Konieczny, "The commuting graph of the symmetric inverse
semigroup", arXiv 1205.1664v1, end of Section 6: "Let n >= 15 be odd and divisible by at least two
primes. Are there n-cycles α, β in I(X) such that d(α,β) = 5?"

COVERS
* `criterion`, `five_le_edist`: Step 1 for every finite `X`, both forms of the criterion.
* `dist15`, `dist21`: two explicit 15-cycles (21-cycles) are at distance EXACTLY 5
  (lower bound `dist15_ge`, `dist21_ge`; upper bound by an explicit path). So the Question has
  answer yes for n = 15 and n = 21.
* `question_15_21`: the same in the wording of the Question.
* `nonCentral_iff`: the vertices are exactly the elements other than 0 and 1.
DOES NOT COVER: the counting argument for n >= 33 (so not the general theorem); the prime-power
case; the source's upper bound 5 for ALL pairs of vertices (so not "the diameter is 5").

`I(X)` is modelled by the structure `PInj X` below (partial injections `X → Option X`). It is the
same data as Mathlib's `X ≃. X`; that file (`Mathlib.Basic.PEquiv`) was not among the compiled
modules on this machine.
-/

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

/-! ### n = 15 -/

/-- The cycle `(0 1 2 ... 14)`. -/
def a15 : Equiv.Perm (Fin 15) := List.formPerm [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

/-- The cycle `(0 13 3 4 5 9 14 6 11 12 2 1 8 10 7)`. -/
def b15 : Equiv.Perm (Fin 15) := List.formPerm
  [0, 13, 3, 4, 5, 9, 14, 6, 11, 12, 2, 1, 8, 10, 7]

lemma a15_full : IsFullCycle a15 := by
  exact isFullCycle_of_powers (N := 15) a15 0 (by decide +kernel) (by decide +kernel)

lemma b15_full : IsFullCycle b15 := by
  exact isFullCycle_of_powers (N := 15) b15 0 (by decide +kernel) (by decide +kernel)

def a15_3 : Fin 15 → Fin 15 := ![5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2, 3, 4]
lemma a15_3_eq : ∀ x, (a15 ^ (15 / 3)) x = a15_3 x := by decide +kernel

def b15_3 : Fin 15 → Fin 15 := ![9, 13, 0, 6, 11, 12, 8, 5, 3, 2, 4, 10, 7, 14, 1]
lemma b15_3_eq : ∀ x, (b15 ^ (15 / 3)) x = b15_3 x := by decide +kernel

def a15_5 : Fin 15 → Fin 15 := ![3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2]
lemma a15_5_eq : ∀ x, (a15 ^ (15 / 5)) x = a15_5 x := by decide +kernel

def b15_5 : Fin 15 → Fin 15 := ![4, 7, 10, 9, 14, 6, 2, 3, 0, 11, 13, 1, 8, 5, 12]
lemma b15_5_eq : ∀ x, (b15 ^ (15 / 5)) x = b15_5 x := by decide +kernel

lemma rigid15_3_3 : Rigid a15_3 b15_3 := by
  let T := true
  let F := false
  exact rigid_of_words a15_3 b15_3 ![[], [F,T,F], [F,F], [T,F,F,T,F], [F,T,T], [T], [T,F,T,F], [F,F,T], [F,T,F,T,F], [F], [T,T], [F,F,T,T], [F,T], [F,F,T,F], [T,F]]
    (by decide +kernel) (by decide +kernel)

lemma rigid15_3_5 : Rigid a15_3 b15_5 := by
  let T := true
  let F := false
  exact rigid_of_words a15_3 b15_5 ![[], [T,T,F,T], [F,F,T], [T,F,T,T], [F], [T], [F,T], [T,F,F,T], [F,F,F,F], [T,F], [T,T], [T,F,T], [F,F,F], [F,T,T], [F,F]]
    (by decide +kernel) (by decide +kernel)

lemma rigid15_5_3 : Rigid a15_5 b15_3 := by
  let T := true
  let F := false
  exact rigid_of_words a15_5 b15_3 ![[], [F,T,T,F,T,T], [F,F], [T], [F,T,F,T,F], [T,F,F], [T,T], [F,T,F], [F,T,T], [F], [T,F,T,F], [T,F,T,T], [T,F], [T,T,F,T,F], [T,T,F,T,T]]
    (by decide +kernel) (by decide +kernel)

lemma rigid15_5_5 : Rigid a15_5 b15_5 := by
  let T := true
  let F := false
  exact rigid_of_words a15_5 b15_5 ![[], [F,F,F,T], [F,T,T], [T], [F], [T,F,T,T], [T,T], [T,F], [F,T,F,T], [F,T], [T,T,F], [F,F,T], [T,F,T], [T,T,T,F], [F,F]]
    (by decide +kernel) (by decide +kernel)

lemma crit15 : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 15 → q ∣ 15 → ∀ c : PInj (Fin 15),
    Comm (a15 ^ (15 / p)).toPInj c → Comm (b15 ^ (15 / q)).toPInj c →
      c = ⊥ ∨ c = PInj.refl _ := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ 15 → p = 3 ∨ p = 5 := by
    intro p hp hd
    have : p ≤ 15 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> revert hp hd <;> decide +kernel
  intro p q p1 q1 p2 q2 c h1 h2
  rcases hp p p1 p2 with rfl | rfl <;> rcases hp q q1 q2 with rfl | rfl
  · exact rigid15_3_3.apply a15_3_eq b15_3_eq h1 h2
  · exact rigid15_3_5.apply a15_3_eq b15_5_eq h1 h2
  · exact rigid15_5_3.apply a15_5_eq b15_3_eq h1 h2
  · exact rigid15_5_5.apply a15_5_eq b15_5_eq h1 h2

/-- **n = 15, lower bound.** -/
theorem dist15_ge (hα : NonCentral a15.toPInj) (hβ : NonCentral b15.toPInj) :
    5 ≤ (commutingGraph (Fin 15)).edist ⟨a15.toPInj, hα⟩ ⟨b15.toPInj, hβ⟩ :=
  five_le_edist a15_full b15_full (by simpa using crit15) hα hβ

/-- **n = 15.** The two `15`-cycles are vertices of the commuting graph of `I(15)` at distance
exactly 5. -/
theorem dist15 : ∃ (hα : NonCentral a15.toPInj) (hβ : NonCentral b15.toPInj),
    (commutingGraph (Fin 15)).edist ⟨a15.toPInj, hα⟩ ⟨b15.toPInj, hβ⟩ = 5 := by
  have hα : NonCentral a15.toPInj := nonCentral_perm (x := 0) (by decide +kernel)
  have hβ : NonCentral b15.toPInj := nonCentral_perm (x := 0) (by decide +kernel)
  refine ⟨hα, hβ, le_antisymm ?_ (dist15_ge hα hβ)⟩
  exact edist_le_five hα hβ 5 5 {0, 5, 10} {1, 13, 14}
    (x := 0) (y := 1) (x' := 1) (y' := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### n = 21 -/

/-- The cycle `(0 1 2 ... 20)`. -/
def a21 : Equiv.Perm (Fin 21) := List.formPerm [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-- The cycle `(0 18 5 1 11 9 15 3 17 4 12 16 20 19 7 6 8 2 14 10 13)`. -/
def b21 : Equiv.Perm (Fin 21) := List.formPerm
  [0, 18, 5, 1, 11, 9, 15, 3, 17, 4, 12, 16, 20, 19, 7, 6, 8, 2, 14, 10, 13]

lemma a21_full : IsFullCycle a21 := by
  exact isFullCycle_of_powers (N := 21) a21 0 (by decide +kernel) (by decide +kernel)

lemma b21_full : IsFullCycle b21 := by
  exact isFullCycle_of_powers (N := 21) b21 0 (by decide +kernel) (by decide +kernel)

def a21_3 : Fin 21 → Fin 21 := ![7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2, 3, 4, 5, 6]
lemma a21_3_eq : ∀ x, (a21 ^ (21 / 3)) x = a21_3 x := by decide +kernel

def b21_3 : Fin 21 → Fin 21 := ![3, 12, 1, 7, 8, 4, 18, 0, 5, 20, 9, 16, 2, 15, 11, 19, 14, 6, 17, 13, 10]
lemma b21_3_eq : ∀ x, (b21 ^ (21 / 3)) x = b21_3 x := by decide +kernel

def a21_7 : Fin 21 → Fin 21 := ![3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 0, 1, 2]
lemma a21_7_eq : ∀ x, (a21 ^ (21 / 7)) x = a21_7 x := by decide +kernel

def b21_7 : Fin 21 → Fin 21 := ![1, 15, 13, 12, 20, 9, 14, 2, 10, 17, 18, 3, 19, 5, 0, 4, 7, 16, 11, 8, 6]
lemma b21_7_eq : ∀ x, (b21 ^ (21 / 7)) x = b21_7 x := by decide +kernel

lemma rigid21_3_3 : Rigid a21_3 b21_3 := by
  let T := true
  let F := false
  exact rigid_of_words a21_3 b21_3 ![[], [F,T,F,F,T,T], [T,F,F,T,T], [F], [T,T,F,T,T], [F,F,T,T,F,T,T], [F,T,T,F], [T], [F,T,T,F,T,T], [F,T,F], [T,F], [F,T,T], [F,F,T,F,F,T,T], [T,F,T,T,F], [T,T], [F,T,F,T,T,F], [F,F,T,T], [T,T,F], [T,F,T,T], [F,F,T,F,T,T,F], [F,F,T,F]]
    (by decide +kernel) (by decide +kernel)

lemma rigid21_3_7 : Rigid a21_3 b21_7 := by
  let T := true
  let F := false
  exact rigid_of_words a21_3 b21_7 ![[], [F], [F,T], [T,F,T,F,T], [F,F,F], [F,F,F,T], [T,T,F,F,T], [T], [T,F], [T,F,T], [F,T,F], [T,F,F,F], [T,F,F,F,T], [F,F,T], [T,T], [F,F], [T,T,F,T], [F,T,F,T], [F,F,T,F], [T,T,F,F,F,T], [T,F,F,T]]
    (by decide +kernel) (by decide +kernel)

lemma rigid21_7_3 : Rigid a21_7 b21_3 := by
  let T := true
  let F := false
  exact rigid_of_words a21_7 b21_3 ![[], [F,F,T,T,T,T], [F,T,T,T,T], [T], [F,T,F,T,T,T,T], [T,F,T,T,T,T], [T,T], [F,T], [T,T,F,T,T,T,T], [T,T,T], [T,F,T], [F,F,T,T,T,F,T], [T,T,T,T], [T,T,F,T], [F,T,T,T,F,T], [T,T,T,T,T], [T,T,T,F,T], [F,F,T,T], [F,T,T], [F,T,T,T,T,T], [F,T,T,T]]
    (by decide +kernel) (by decide +kernel)

lemma rigid21_7_7 : Rigid a21_7 b21_7 := by
  let T := true
  let F := false
  exact rigid_of_words a21_7 b21_7 ![[], [F], [F,T,T,F], [T], [T,F], [T,F,T,T,F], [T,T], [T,T,F], [F,F,F,T], [T,T,T], [T,T,T,F], [F,T,F,F], [F,T], [T,T,T,T,F], [F,T,T], [F,F], [F,F,T,T,T], [F,T,T,T], [T,F,F], [F,F,T], [F,T,F]]
    (by decide +kernel) (by decide +kernel)

lemma crit21 : ∀ p q : ℕ, p.Prime → q.Prime → p ∣ 21 → q ∣ 21 → ∀ c : PInj (Fin 21),
    Comm (a21 ^ (21 / p)).toPInj c → Comm (b21 ^ (21 / q)).toPInj c →
      c = ⊥ ∨ c = PInj.refl _ := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ 21 → p = 3 ∨ p = 7 := by
    intro p hp hd
    have : p ≤ 21 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> revert hp hd <;> decide +kernel
  intro p q p1 q1 p2 q2 c h1 h2
  rcases hp p p1 p2 with rfl | rfl <;> rcases hp q q1 q2 with rfl | rfl
  · exact rigid21_3_3.apply a21_3_eq b21_3_eq h1 h2
  · exact rigid21_3_7.apply a21_3_eq b21_7_eq h1 h2
  · exact rigid21_7_3.apply a21_7_eq b21_3_eq h1 h2
  · exact rigid21_7_7.apply a21_7_eq b21_7_eq h1 h2

/-- **n = 21, lower bound.** -/
theorem dist21_ge (hα : NonCentral a21.toPInj) (hβ : NonCentral b21.toPInj) :
    5 ≤ (commutingGraph (Fin 21)).edist ⟨a21.toPInj, hα⟩ ⟨b21.toPInj, hβ⟩ :=
  five_le_edist a21_full b21_full (by simpa using crit21) hα hβ

/-- **n = 21.** The two `21`-cycles are vertices of the commuting graph of `I(21)` at distance
exactly 5. -/
theorem dist21 : ∃ (hα : NonCentral a21.toPInj) (hβ : NonCentral b21.toPInj),
    (commutingGraph (Fin 21)).edist ⟨a21.toPInj, hα⟩ ⟨b21.toPInj, hβ⟩ = 5 := by
  have hα : NonCentral a21.toPInj := nonCentral_perm (x := 0) (by decide +kernel)
  have hβ : NonCentral b21.toPInj := nonCentral_perm (x := 0) (by decide +kernel)
  refine ⟨hα, hβ, le_antisymm ?_ (dist21_ge hα hβ)⟩
  exact edist_le_five hα hβ 7 7 {0, 7, 14} {1, 2, 12}
    (x := 0) (y := 1) (x' := 1) (y' := 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The Question of the source has answer yes for `n = 15` and `n = 21`. -/
theorem question_15_21 : ∀ n ∈ ({15, 21} : Set ℕ), ∃ α β : Equiv.Perm (Fin n),
    IsFullCycle α ∧ IsFullCycle β ∧ ∃ (hα : NonCentral α.toPInj) (hβ : NonCentral β.toPInj),
      (commutingGraph (Fin n)).edist ⟨α.toPInj, hα⟩ ⟨β.toPInj, hβ⟩ = 5 := by
  rintro n (rfl | rfl)
  · exact ⟨a15, b15, a15_full, b15_full, dist15⟩
  · exact ⟨a21, b21, a21_full, b21_full, dist21⟩

end IX

#print axioms IX.criterion
#print axioms IX.nonCentral_iff
#print axioms IX.dist15_ge
#print axioms IX.dist15
#print axioms IX.dist21_ge
#print axioms IX.dist21
#print axioms IX.question_15_21
