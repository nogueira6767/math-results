import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# Theorem B1: odd girths >= 5 do not occur for completely regular semigroups

Source: T. Paulista, "Commuting graphs of inverse semigroups and completely regular semigroups",
arXiv 2511.10612v1, Problem 7.3. Definitions follow Section 2.2-2.3 of that paper.

COVERS: for every completely regular semigroup `S` (finite or not), if the girth of the commuting
graph is at least 5 (Mathlib's `girth`, which is 0 when there is no cycle) then it is even.
So no odd `n >= 5` is a girth. The structure theorem (semilattice of completely simple
semigroups) is NOT used and NOT assumed: the facts needed (F1, `F1'`, `prod_eq`) are proved below
from the definition. `isCompletelyRegular_iff_subgroup` proves that the definition used is
equivalent to "every element lies in a subgroup".

DOES NOT COVER: that girth 3 and the even girths >= 4 do occur; Theorem B2 (knit degree).
-/

namespace CR
variable {S : Type*} [Semigroup S]

/-- pointwise form: `y` is an inverse of `x` that commutes with `x`. -/
def Inv (x y : S) : Prop := x * y * x = x ∧ y * x * y = y ∧ x * y = y * x

lemma Inv.symm {x y : S} (h : Inv x y) : Inv y x := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- what commutes with `x` commutes with its inverse -/
lemma Inv.comm {x y b : S} (h : Inv x y) (hb : x * b = b * x) : y * b = b * y := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : x * y * b = x * y * b * (x * y) := by
    calc x * y * b = y * (x * b) := by rw [h3, mul_assoc]
      _ = y * (b * (x * y * x)) := by rw [h1, hb]
      _ = y * (b * x) * (y * x) := by simp only [mul_assoc]
      _ = _ := by rw [← hb, ← h3]; simp only [← mul_assoc]; rw [← h3]
  have e2 : b * (x * y) = x * y * b * (x * y) := by
    calc b * (x * y) = (b * x) * y := by rw [mul_assoc]
      _ = x * y * x * b * y := by rw [← hb, h1]
      _ = x * y * (x * b) * y := by simp only [mul_assoc]
      _ = _ := by rw [hb]; simp only [mul_assoc]
  have e : x * y * b = b * (x * y) := e1.trans e2.symm
  calc y * b = y * (x * y * b) := by rw [← mul_assoc, ← mul_assoc, h2]
    _ = y * (b * x) * y := by rw [e]; simp only [mul_assoc]
    _ = (y * x) * b * y := by rw [← hb]; simp only [mul_assoc]
    _ = b * (x * y * y) := by rw [← h3, e]; simp only [mul_assoc]
    _ = b * y := by rw [h3, h2]

/-- (F1) If `g ≤ e` are idempotents and `e ∈ S g S`, then `e = g`. -/
lemma F1 (hS : ∀ x : S, ∃ y, Inv x y) {e g p q : S} (he : e * e = e)
    (h1 : e * g = g) (h2 : g * e = g) (hg : g * g = g) (h : e = p * g * q) : e = g := by
  obtain ⟨a, ha⟩ : ∃ a, a = e * p * g := ⟨_, rfl⟩
  obtain ⟨y, hy1, hy2, hy3⟩ := hS a
  have ea : e * a = a := by rw [ha, ← mul_assoc, ← mul_assoc, he]
  have ag : a * g = a := by rw [ha, mul_assoc, hg]
  have ab : a * (q * e) = e := by
    calc a * (q * e) = e * (p * g * q) * e := by rw [ha]; simp only [mul_assoc]
      _ = e := by rw [← h, he, he]
  have k1 : a * y * e = e := by
    calc a * y * e = a * y * a * (q * e) := by rw [mul_assoc (a*y), ab]
      _ = e := by rw [hy1, ab]
  have k2 : e * g = a * y := by
    calc e * g = a * y * (e * g) := by rw [← mul_assoc, k1]
      _ = y * (a * g) := by rw [h1, hy3, mul_assoc]
      _ = a * y := by rw [ag, hy3]
  rw [h1] at k2
  rw [← k2, h2] at k1
  exact k1.symm

lemma mulc {z : S} (hz : ∀ s, s * z = z * s) (a b : S) : a * z * b = z * (a * b) := by
  rw [hz, mul_assoc]

/-- `NC x`: `x` is not central. -/
def NC (x : S) : Prop := ∃ y, x * y ≠ y * x

lemma not_NC {x : S} (h : ¬ NC x) (s : S) : s * x = x * s := by
  unfold NC at h; push Not at h; exact (h s).symm

/-- No triangle in the commuting graph. -/
def NoTri (S : Type*) [Semigroup S] : Prop := ∀ a b c : S, NC a → NC b → NC c →
  a ≠ b → b ≠ c → a ≠ c → a * b = b * a → b * c = c * b → a * c = c * a → False
/-- No 4-cycle in the commuting graph. -/
def NoSq (S : Type*) [Semigroup S] : Prop := ∀ a b c d : S, NC a → NC b → NC c → NC d →
  a ≠ b → b ≠ c → c ≠ d → d ≠ a → a ≠ c → b ≠ d →
  a * b = b * a → b * c = c * b → c * d = d * c → d * a = a * d → False

/-- Elements `x`, `x'` of the same principal two-sided ideal class, in one direction. -/
def Below (x' x : S) : Prop := ∃ p q, x' = p * x * q

/-- if `x'`, `y'` are idempotents J-equivalent to `x`, `y`, and `z = xy = yx` is a central
idempotent, then `x'y' = z`. -/
lemma prod_eq (hS : ∀ x : S, ∃ y, Inv x y) {x y x' y' : S}
    (hz : ∀ s, s * (x * y) = (x * y) * s) (hxy : x * y = y * x)
    (hx : x * x = x) (hy : y * y = y) (hx' : x' * x' = x') (hy' : y' * y' = y')
    (a1 : Below x' x) (a2 : Below x x') (b1 : Below y' y) (b2 : Below y y') :
    x' * y' = x * y := by
  obtain ⟨z, hzd⟩ : ∃ z, z = x * y := ⟨_, rfl⟩
  rw [← hzd] at hz hxy ⊢
  have zx : z * x = z := by rw [hxy, mul_assoc, hx]
  have yz : z * y = z := by rw [hzd, mul_assoc, hy]
  have zz : z * z = z := by nth_rw 2 [hzd]; rw [← mul_assoc, zx, yz]
  have key : ∀ {t t' : S}, z * t = z → t' * t' = t' → Below t t' → z * t' = z := by
    rintro t t' h1 h2 ⟨p, q, h⟩
    refine (F1 hS (p := p) (q := q) zz ?_ ?_ ?_ ?_).symm
    · rw [← mul_assoc, zz]
    · rw [mul_assoc, hz t', ← mul_assoc, zz]
    · rw [mul_assoc, ← mul_assoc t', hz t', mul_assoc, h2, ← mul_assoc, zz]
    · rw [← mul_assoc, hz p, mul_assoc, mul_assoc, ← mul_assoc p, ← h, h1]
  have k1 := key zx hx' a2
  have k2 := key yz hy' b2
  obtain ⟨p, q, hp⟩ := a1
  obtain ⟨r, s, hr⟩ := b1
  obtain ⟨u, hu⟩ : ∃ u, u = x * (q * r) * y := ⟨_, rfl⟩
  obtain ⟨u', hu1, hu2, hu3⟩ := hS u
  have uz : z * u = u := by
    have : u = z * (x * (q * r) * ((q * r) * y * u')) := by
      calc u = u * (u * u') := by rw [hu3, ← mul_assoc, hu1]
        _ = x * (q * r) * (y * x) * ((q * r) * y * u') := by
            nth_rw 1 [hu]; nth_rw 1 [hu]; simp only [mul_assoc]
        _ = _ := by rw [← hxy, mulc hz]
    rw [this, ← mul_assoc, zz]
  have e1 : x' * y' = p * u * s := by rw [hp, hr, hu]; simp only [mul_assoc]
  have e2 : z * (x' * y') = x' * y' := by
    rw [e1]
    calc z * (p * u * s) = p * (z * u) * s := by
          rw [← mul_assoc p, hz p]; simp only [mul_assoc]
      _ = _ := by rw [uz]
  rw [← e2, ← mul_assoc, k1, k2]

/-- Step (2), second half: `x` is the only idempotent of its class. -/
lemma step2_aux (hS : ∀ x : S, ∃ y, Inv x y) (hT : NoTri S) {x y : S}
    (hx : x * x = x) (nx : NC x) (ny : NC y) (hne : x ≠ y)
    (hxy : x * y = y * x) (hz : ∀ s, s * (x * y) = (x * y) * s)
    (hu : ∀ x', x' * x' = x' → Below x' x → Below x x' → x' = x) : False := by
  obtain ⟨w, hw⟩ := nx
  obtain ⟨u, hud⟩ : ∃ u, u = x * w * x := ⟨_, rfl⟩
  obtain ⟨v, h1, h2, h3⟩ := hS u
  obtain ⟨f, hf⟩ : ∃ f, f = u * v := ⟨_, rfl⟩
  have xu : x * u = u := by rw [hud, ← mul_assoc, ← mul_assoc, hx]
  have ux : u * x = u := by rw [hud, mul_assoc, hx]
  have fu : f * u = u := by rw [hf, h1]
  have uf : u * f = u := by rw [hf, h3, ← mul_assoc, h1]
  have ff : f * f = f := by nth_rw 2 [hf]; rw [← mul_assoc, fu, hf]
  have xf : x * f = f := by rw [hf, ← mul_assoc, xu]
  have fx : f * x = f := by rw [hf, h3, mul_assoc, ux]
  obtain ⟨m, m1, m2, m3⟩ := hS (x * w)
  obtain ⟨m', m1', m2', m3'⟩ := hS (w * x)
  -- `f` acts as identity on `xw` (left) and `wx` (right)
  have L : f * (x * w) = x * w := by
    have : x * w = u * (w * m) := by
      calc x * w = (x * w) * ((x * w) * m) := by rw [m3, ← mul_assoc, m1]
        _ = _ := by rw [hud]; simp only [mul_assoc]
    rw [this, ← mul_assoc, fu]
  have R : (w * x) * f = w * x := by
    have : w * x = (m' * w) * u := by
      calc w * x = (m' * (w * x)) * (w * x) := by rw [← m3', m1']
        _ = _ := by rw [hud]; simp only [mul_assoc]
    rw [this, mul_assoc, uf]
  have fnx : f ≠ x := by
    intro e
    have i1 : (x * w) * m = x := by
      refine hu _ ?_ ⟨x, w * m, ?_⟩ ⟨x, x * w * x * v, ?_⟩
      · rw [← mul_assoc, m1]
      · rw [hx, mul_assoc]
      · symm
        calc x * (x * w * m) * (x * w * x * v)
            = (x * x) * (w * m * (x * w)) * (x * v) := by simp only [mul_assoc]
          _ = (x * w * m * (x * w)) * (x * v) := by rw [hx]; simp only [mul_assoc]
          _ = x * w * x * v := by rw [m1]; simp only [mul_assoc]
          _ = x := by rw [← hud, ← hf, e]
    have i2 : (w * x) * m' = x := by
      refine hu _ ?_ ⟨w, m', rfl⟩ ⟨v * x, w * x, ?_⟩
      · rw [← mul_assoc, m1']
      · symm
        calc v * x * (w * x * m') * (w * x) = v * x * (w * x * m' * (w * x)) := by
              simp only [mul_assoc]
          _ = v * (x * w * x) := by rw [m1']; simp only [mul_assoc]
          _ = x := by rw [← hud, ← h3, ← hf, e]
    apply hw
    calc x * w = (x * w) * (m * (x * w)) := by rw [← mul_assoc, m1]
      _ = x * w * x := by rw [← m3, i1]
      _ = (w * x * m') * (w * x) := by rw [i2, mul_assoc]
      _ = w * x := m1'
  have ncf : NC f := by
    by_contra hc
    have hc := not_NC hc
    apply hw
    calc x * w = f * w := by rw [← L, ← mul_assoc, fx]
      _ = w * f := (hc w).symm
      _ = w * x := by rw [← R, mul_assoc, xf]
  obtain ⟨z, hzd⟩ : ∃ z, z = x * y := ⟨_, rfl⟩
  rw [← hzd] at hz hxy
  have xz : x * z = z := by rw [hzd, ← mul_assoc, hx]
  have ncx : NC x := ⟨w, hw⟩
  have zfn : z * f ≠ f := by
    intro e
    apply hw
    have a1 : z * (x * w) = x * w := by rw [← L, ← mul_assoc, e]
    have a2 : z * (w * x) = w * x := by rw [← R, ← hz, mul_assoc, hz f, e]
    rw [← a1, ← a2, ← mul_assoc, ← hz x, xz, ← mul_assoc, ← hz w, mul_assoc, ← hz x, xz, hz]
  by_cases hzf : NC (z * f)
  · refine hT x f (z * f) ncx ncf hzf fnx.symm zfn.symm ?_ (by rw [xf, fx]) ?_ ?_
    · intro e
      apply fnx
      calc f = x * f := xf.symm
        _ = z * f * f := by rw [← e]
        _ = x := by rw [mul_assoc, ff, ← e]
    · rw [← mul_assoc, hz f]
    · rw [← mul_assoc, xz, mul_assoc, fx]
  · have hzf := not_NC hzf
    have e1 : y * f = z * f := by rw [hxy, mul_assoc, xf]
    have e2 : f * y = z * f := by
      calc f * y = f * x * y := by rw [fx]
        _ = f * z := by rw [hzd, mul_assoc]
        _ = _ := hz f
    refine hT x y f ncx ny ncf hne ?_ fnx.symm (by rw [← hzd, hxy]) (by rw [e1, e2])
      (by rw [xf, fx])
    rintro rfl
    obtain ⟨t, ht⟩ := ny
    apply ht
    rw [← xf, ← hzd, hz]

/-- commuting idempotents of the same class are equal -/
lemma F1' (hS : ∀ x : S, ∃ y, Inv x y) {e e' : S} (he : e * e = e) (he' : e' * e' = e')
    (h1 : Below e' e) (h2 : Below e e') (hc : e * e' = e' * e) : e' = e := by
  have half : ∀ {e e' : S}, e * e = e → e' * e' = e' → Below e e' → e * e' = e' * e →
      e = e * e' := by
    rintro e e' he he' ⟨r, s, h⟩ hc
    obtain ⟨u, hu⟩ : ∃ u, u = e * r * e' := ⟨_, rfl⟩
    obtain ⟨v, h1, h2, h3⟩ := hS u
    have hu' : u = (e * r) * (e * e') * (r * e' * v) := by
      calc u = u * (u * v) := by rw [h3, ← mul_assoc, h1]
        _ = (e * r) * (e' * e) * (r * e' * v) := by rw [hu]; simp only [mul_assoc]
        _ = _ := by rw [hc]
    refine F1 hS (p := e * r) (q := r * e' * v * (e' * s)) he ?_ ?_ ?_ ?_
    · rw [← mul_assoc, he]
    · rw [hc, mul_assoc, he]
    · rw [← mul_assoc, hc, mul_assoc e', he, mul_assoc, hc, ← mul_assoc, he']
    · calc e = e * (r * (e' * e') * s) := by rw [he', ← h, he]
        _ = u * (e' * s) := by rw [hu]; simp only [mul_assoc]
        _ = _ := by nth_rw 1 [hu']; simp only [mul_assoc]
  rw [half he he' h2 hc, hc]
  exact half he' he h1 hc.symm

/-- Step (2): an edge between two non-central idempotents is comparable. -/
lemma step2 (hS : ∀ x : S, ∃ y, Inv x y) (hT : NoTri S) (hQ : NoSq S) {x y : S}
    (hx : x * x = x) (hy : y * y = y) (nx : NC x) (ny : NC y) (hne : x ≠ y)
    (hxy : x * y = y * x) : x * y = x ∨ x * y = y := by
  by_contra hcon
  push Not at hcon
  by_cases hc : NC (x * y)
  · refine hT x y (x * y) nx ny hc hne hcon.2.symm hcon.1.symm hxy ?_ ?_
    · rw [hxy, ← mul_assoc, hy, mul_assoc, hxy, ← mul_assoc, hy]
    · rw [← mul_assoc, hx, mul_assoc, ← hxy, ← mul_assoc, hx]
  have hz := not_NC hc
  by_cases ux : ∀ x', x' * x' = x' → Below x' x → Below x x' → x' = x
  · exact step2_aux hS hT hx nx ny hne hxy hz ux
  by_cases uy : ∀ y', y' * y' = y' → Below y' y → Below y y' → y' = y
  · exact step2_aux hS hT hy ny nx hne.symm hxy.symm (by rw [← hxy]; exact hz) uy
  push Not at ux uy
  obtain ⟨x', hx', a1, a2, nex⟩ := ux
  obtain ⟨y', hy', b1, b2, ney⟩ := uy
  have rx : Below x x := ⟨x, x, by rw [hx, hx]⟩
  have ry : Below y y := ⟨y, y, by rw [hy, hy]⟩
  have hz' : ∀ s, s * (y * x) = (y * x) * s := by rw [← hxy]; exact hz
  have p1 := prod_eq hS hz hxy hx hy hx' hy' a1 a2 b1 b2
  have p2 := prod_eq hS hz hxy hx hy hx' hy a1 a2 ry ry
  have p3 := prod_eq hS hz hxy hx hy hx hy' rx rx b1 b2
  have q1 := prod_eq hS hz' hxy.symm hy hx hy' hx' b1 b2 a1 a2
  have q2 := prod_eq hS hz' hxy.symm hy hx hy hx' ry ry a1 a2
  have q3 := prod_eq hS hz' hxy.symm hy hx hy' hx b1 b2 rx rx
  have ncx' : NC x' := by
    by_contra h
    exact nex (F1' hS hx hx' a1 a2 (not_NC h x))
  have ncy' : NC y' := by
    by_contra h
    exact ney (F1' hS hy hy' b1 b2 (not_NC h y))
  refine hQ x y x' y' nx ny ncx' ncy' hne ?_ ?_ ?_ nex.symm ney.symm hxy
    (by rw [p2, q2, hxy]) (by rw [p1, q1, hxy]) (by rw [p3, q3, hxy])
  · rintro rfl
    exact hcon.2 (by rw [← p2, hy])
  · rintro rfl
    rw [hx'] at p1
    exact hc (p1 ▸ ncx')
  · rintro rfl
    exact hcon.1 (by rw [← p3, hx])

/-- Step (1): a vertex with two neighbours satisfies `x³ = x`, and `x²` is `x` or central. -/
lemma step1 (hS : ∀ x : S, ∃ y, Inv x y) (hT : NoTri S) {x n n' : S}
    (nx : NC x) (nn : NC n) (nn' : NC n') (h1 : x ≠ n) (h2 : x ≠ n') (h3 : n ≠ n')
    (c1 : x * n = n * x) (c2 : x * n' = n' * x) :
    x * x * x = x ∧ (x * x = x ∨ ∀ s, s * (x * x) = (x * x) * s) := by
  -- any non-central `y` whose centraliser contains that of `x` is `x`
  have key : ∀ y, NC y → (∀ b, x * b = b * x → y * b = b * y) → y = x := by
    intro y ny hy
    by_contra hne
    by_cases h : y = n
    · refine hT x y n' nx ny nn' (Ne.symm hne) (by rw [h]; exact h3) h2 ?_ (hy _ c2) c2
      exact (hy x rfl).symm
    · exact hT x y n nx ny nn (Ne.symm hne) h h1 (hy x rfl).symm (hy _ c1) c1
  obtain ⟨y, hy⟩ := hS x
  have ny : NC y := by
    by_contra h
    obtain ⟨t, ht⟩ := nx
    exact ht (hy.symm.comm (not_NC h t).symm)
  have e := key y ny (fun b hb => hy.comm hb)
  subst e
  refine ⟨hy.1, ?_⟩
  by_cases h : NC (y * y)
  · left
    refine key _ h fun b hb => ?_
    rw [mul_assoc, hb, ← mul_assoc, hb, mul_assoc]
  · right; exact not_NC h

/-- `x` is a vertex having at least two neighbours. -/
def Deg2 (x : S) : Prop := NC x ∧ ∀ a, ∃ n, NC n ∧ n ≠ a ∧ n ≠ x ∧ x * n = n * x

/-- Step (3), first case: `n x² ≠ x`. -/
lemma step3a (hT : NoTri S) {x n : S} (dx : NC x) (dn : Deg2 n) (hne : x ≠ n)
    (hc : x * n = n * x) (ce : ∀ s, s * (x * x) = (x * x) * s) : n * (x * x) ≠ x := by
  intro h
  obtain ⟨m, nm, mx, mn, hm⟩ := dn.2 x
  refine hT x n m dx dn.1 nm hne mn.symm mx.symm hc hm ?_
  calc x * m = n * (x * x) * m := by rw [h]
    _ = n * m * (x * x) := by rw [mul_assoc, ← ce, mul_assoc]
    _ = m * (n * (x * x)) := by rw [hm, mul_assoc]
    _ = m * x := by rw [h]

/-- Step (3): if `x` is non-idempotent with `x³ = x` and `x²` central, each neighbour `n`
satisfies `x n = n`. -/
lemma step3 (hT : NoTri S) (hQ : NoSq S) {x n : S} (dx : NC x) (dn : Deg2 n)
    (hm : ∃ m, Deg2 m ∧ m ≠ n ∧ m ≠ x ∧ x * m = m * x)
    (hne : x ≠ n) (hc : x * n = n * x) (h3 : x * x * x = x)
    (ce : ∀ s, s * (x * x) = (x * x) * s) : x * n = n := by
  obtain ⟨m, dm, mn, mx, hxm⟩ := hm
  obtain ⟨e, he⟩ : ∃ e, e = x * x := ⟨_, rfl⟩
  have ex : e * x = x := by rw [he, h3]
  have xe : x * e = x := by rw [he, ← mul_assoc, h3]
  have ee : e * e = e := by nth_rw 2 [he]; rw [← mul_assoc, ex, he]
  have ne1 := step3a hT dx dn hne hc ce
  have me1 := step3a hT dx dm mx.symm hxm ce
  rw [← he] at ce ne1 me1
  -- generic: `a e` for a neighbour `a` of `x` with `ae ≠ x` is `a` or central
  have gen : ∀ a, NC a → x ≠ a → x * a = a * x → a * e ≠ x → a * e = a ∨ ¬ NC (a * e) := by
    intro a na hxa ha hae
    by_contra hcon
    push Not at hcon
    refine hT x a (a * e) dx na hcon.2 hxa hcon.1.symm hae.symm ha ?_ ?_
    · rw [mul_assoc, ce]
    · rw [← mul_assoc, ha, mul_assoc, mul_assoc, xe, ex]
  -- if `a e` is central then `a` commutes with every `u = u e`
  have cen : ∀ a, ¬ NC (a * e) → ∀ u, u * e = u → a * u = u * a := by
    intro a h u hu
    calc a * u = a * e * u := by rw [← hu, ce u, mul_assoc, ← mul_assoc e, ee]
      _ = u * (a * e) := (not_NC h u).symm
      _ = u * a := by rw [ce, ← mul_assoc, hu]
  have hne' : n * e = n := by
    rcases gen n dn.1 hne hc ne1 with h | h
    · exact h
    exfalso
    rcases gen m dm.1 mx.symm hxm me1 with h' | h'
    · exact hT x n m dx dn.1 dm.1 hne mn.symm mx.symm hc (cen n h m h') hxm
    · obtain ⟨t, ht⟩ := dx
      have a1 : x * (t * e) = x * t := by rw [ce, ← mul_assoc, xe]
      have a2 : t * e * x = t * x := by rw [mul_assoc, ex]
      have a3 : t * e * e = t * e := by rw [mul_assoc, ee]
      have nte : ∀ a, x * a = a * x → a ≠ t * e := by
        rintro a ha rfl
        exact ht (by rw [← a1, ha, a2])
      refine hQ n x m (t * e) dn.1 ⟨t, ht⟩ dm.1 ⟨x, by rw [a1, a2]; exact ht.symm⟩ hne.symm
        mx.symm (nte m hxm) (nte n hc).symm mn.symm (nte x rfl) hc.symm hxm
        (cen m h' _ a3) (cen n h _ a3).symm
  have en : e * n = n := by rw [← ce, hne']
  have xxn : x * (x * n) = n := by rw [← mul_assoc, ← he, en]
  by_contra hcon
  by_cases h : NC (x * n)
  · refine hT x n (x * n) dx dn.1 h hne (Ne.symm hcon) ?_ hc ?_ ?_
    · intro h'
      rw [← h', ← he] at xxn
      obtain ⟨t, ht⟩ := dn.1
      exact ht (by rw [← xxn, ce])
    · rw [hc, mul_assoc, hc]
    · rw [mul_assoc x n x, ← hc]
  · have h := not_NC h
    obtain ⟨m, dm, mn, mx, hxm⟩ : ∃ m, Deg2 m ∧ m ≠ n ∧ m ≠ x ∧ x * m = m * x :=
      ⟨m, dm, mn, mx, hxm⟩
    refine hT x n m dx dn.1 dm.1 hne mn.symm mx.symm hc ?_ hxm
    calc n * m = x * (x * n) * m := by rw [xxn]
      _ = x * m * (x * n) := by rw [mul_assoc, ← h, mul_assoc]
      _ = m * n := by rw [hxm, mul_assoc, xxn]

/-- The orientation: `y` is an idempotent absorbed by `x`: `xy = y = yx`. -/
def Dn (x y : S) : Prop := y * y = y ∧ x * y = y ∧ y * x = y

lemma Dn.antisymm {x y : S} (h : Dn x y) (h' : Dn y x) : x = y := by
  rw [← h'.2.2, h.2.1]

lemma Dn.trans {x y z : S} (h : Dn x y) (h' : Dn y z) : Dn x z :=
  ⟨h'.1, by rw [← h'.2.1, ← mul_assoc, h.2.1], by
    nth_rw 1 [← h'.2.2]; rw [mul_assoc, h.2.2, h'.2.2]⟩

/-- `x` has two distinct neighbours, both of which are themselves `Deg2`. -/
def Good (x : S) : Prop := Deg2 x ∧ ∀ a, ∃ n, Deg2 n ∧ n ≠ a ∧ n ≠ x ∧ x * n = n * x

/-- Steps (2)-(4): every edge between good vertices is oriented. -/
lemma orient (hS : ∀ x : S, ∃ y, Inv x y) (hT : NoTri S) (hQ : NoSq S) {x y : S}
    (gx : Good x) (gy : Good y) (hne : x ≠ y) (hxy : x * y = y * x) : Dn x y ∨ Dn y x := by
  have s1 : ∀ {x : S}, Good x →
      x * x * x = x ∧ (x * x = x ∨ ∀ s, s * (x * x) = (x * x) * s) := by
    intro x gx
    obtain ⟨n, a1, -, a2, a3⟩ := gx.1.2 x
    obtain ⟨n', b1, b0, b2, b3⟩ := gx.1.2 n
    exact step1 hS hT gx.1.1 a1 b1 a2.symm b2.symm b0.symm a3 b3
  obtain ⟨x3, hx⟩ := s1 gx
  obtain ⟨y3, hy⟩ := s1 gy
  by_cases ix : x * x = x <;> by_cases iy : y * y = y
  · rcases step2 hS hT hQ ix iy gx.1.1 gy.1.1 hne hxy with h | h
    · exact Or.inr ⟨ix, by rw [← hxy, h], h⟩
    · exact Or.inl ⟨iy, h, by rw [← hxy, h]⟩
  · have := step3 hT hQ gy.1.1 gx.1 (gy.2 x) hne.symm hxy.symm y3 (hy.resolve_left iy)
    exact Or.inr ⟨ix, this, by rw [hxy, this]⟩
  · have := step3 hT hQ gx.1.1 gy.1 (gx.2 y) hne hxy x3 (hx.resolve_left ix)
    exact Or.inl ⟨iy, this, by rw [← hxy, this]⟩
  · have a := step3 hT hQ gx.1.1 gy.1 (gx.2 y) hne hxy x3 (hx.resolve_left ix)
    have b := step3 hT hQ gy.1.1 gx.1 (gy.2 x) hne.symm hxy.symm y3 (hy.resolve_left iy)
    exact absurd (by rw [← b, ← hxy, a]) hne

/-- Step (5): a closed cyclic sequence of good vertices has even period. -/
lemma even_of_seq (hS : ∀ x : S, ∃ y, Inv x y) (hT : NoTri S) (hQ : NoSq S) (g : ℕ)
    (v : ℕ → S) (hg : ∀ i, Good (v i)) (h1 : ∀ i, v i ≠ v (i+1))
    (h2 : ∀ i, v i ≠ v (i+2)) (hc : ∀ i, v i * v (i+1) = v (i+1) * v i)
    (hp : v g = v 0) (hp' : v (g+1) = v 1) : Even g := by
  have T : ∀ {a b c : S}, NC a → NC b → NC c → a ≠ b → b ≠ c → a ≠ c → Dn a b → Dn b c →
      False := by
    intro a b c na nb nc h1 h2 h3 d1 d2
    have d3 := d1.trans d2
    exact hT a b c na nb nc h1 h2 h3 (by rw [d1.2.1, d1.2.2]) (by rw [d2.2.1, d2.2.2])
      (by rw [d3.2.1, d3.2.2])
  have step : ∀ i, Dn (v i) (v (i+1)) ↔ ¬ Dn (v (i+1)) (v (i+2)) := by
    intro i
    constructor
    · intro a b
      exact T (hg _).1.1 (hg _).1.1 (hg _).1.1 (h1 i) (h1 (i+1)) (h2 i) a b
    · intro a
      have b := (orient hS hT hQ (hg _) (hg _) (h1 (i+1)) (hc (i+1))).resolve_left a
      by_contra c
      have d := (orient hS hT hQ (hg _) (hg _) (h1 i) (hc i)).resolve_left c
      exact T (hg _).1.1 (hg _).1.1 (hg _).1.1 (h1 (i+1)).symm (h1 i).symm (h2 i).symm b d
  have par : ∀ i, (Dn (v i) (v (i+1)) ↔ (Dn (v 0) (v 1) ↔ Even i)) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      have := step k
      rw [Nat.even_add_one]
      tauto
  have := par g
  rw [hp, hp'] at this
  tauto

/-! ### Statement -/

/-- Completely regular semigroup, exactly (2.1)-(2.3) of arXiv 2511.10612: there is a unary
operation `inv` with `(x⁻¹)⁻¹ = x`, `x x⁻¹ x = x`, `x⁻¹ x = x x⁻¹`. -/
def IsCompletelyRegular (S : Type*) [Semigroup S] : Prop :=
  ∃ inv : S → S, ∀ x, inv (inv x) = x ∧ x * inv x * x = x ∧ inv x * x = x * inv x

/-- The commuting graph: vertices are the non-central elements, distinct vertices are
adjacent iff they commute. -/
def commutingGraph (S : Type*) [Semigroup S] :
    SimpleGraph {x : S // x ∉ Set.center S} where
  Adj x y := x ≠ y ∧ (x : S) * y = y * x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma nc_iff {x : S} : x ∉ Set.center S ↔ NC x := by
  rw [Semigroup.mem_center_iff, NC, not_forall]
  exact ⟨fun ⟨y, h⟩ => ⟨y, fun e => h e.symm⟩, fun ⟨y, h⟩ => ⟨y, fun e => h e.symm⟩⟩

/-- **Theorem B1.** If the commuting graph of a completely regular semigroup has (finite) girth
at least 5, the girth is even. (`SimpleGraph.girth` is `0` for an acyclic graph, so
`5 ≤ girth` forces a cycle to exist. Finiteness of `S` is not needed.) -/
theorem even_girth (hS : IsCompletelyRegular S) (h5 : 5 ≤ (commutingGraph S).girth) :
    Even (commutingGraph S).girth := by
  have hS' : ∀ x : S, ∃ y, Inv x y := by
    obtain ⟨inv, h⟩ := hS
    intro x
    refine ⟨inv x, (h x).2.1, ?_, (h x).2.2.symm⟩
    have := (h (inv x)).2.1
    rwa [(h x).1] at this
  have hna : ¬ (commutingGraph S).IsAcyclic := by
    rw [← SimpleGraph.girth_eq_zero]; omega
  have hT : NoTri S := by
    intro a b c na nb nc h1 h2 h3 c1 c2 c3
    let A : {x : S // x ∉ Set.center S} := ⟨a, nc_iff.2 na⟩
    let B : {x : S // x ∉ Set.center S} := ⟨b, nc_iff.2 nb⟩
    let C : {x : S // x ∉ Set.center S} := ⟨c, nc_iff.2 nc⟩
    have hAB : (commutingGraph S).Adj A B := ⟨fun h => h1 (congrArg Subtype.val h), c1⟩
    have hBC : (commutingGraph S).Adj B C := ⟨fun h => h2 (congrArg Subtype.val h), c2⟩
    have hCA : (commutingGraph S).Adj C A :=
      ⟨fun h => h3 (congrArg Subtype.val h).symm, c3.symm⟩
    have hw : (SimpleGraph.Walk.cons hAB (.cons hBC (.cons hCA .nil))).IsCycle := by
      have := hAB.ne; have := hBC.ne; have := hCA.ne
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      grind
    have := hw.girth_le_length
    simp at this
    omega
  have hQ : NoSq S := by
    intro a b c d na nb nc nd h1 h2 h3 h4 h5' h6 c1 c2 c3 c4
    let A : {x : S // x ∉ Set.center S} := ⟨a, nc_iff.2 na⟩
    let B : {x : S // x ∉ Set.center S} := ⟨b, nc_iff.2 nb⟩
    let C : {x : S // x ∉ Set.center S} := ⟨c, nc_iff.2 nc⟩
    let D : {x : S // x ∉ Set.center S} := ⟨d, nc_iff.2 nd⟩
    have hAB : (commutingGraph S).Adj A B := ⟨fun h => h1 (congrArg Subtype.val h), c1⟩
    have hBC : (commutingGraph S).Adj B C := ⟨fun h => h2 (congrArg Subtype.val h), c2⟩
    have hCD : (commutingGraph S).Adj C D := ⟨fun h => h3 (congrArg Subtype.val h), c3⟩
    have hDA : (commutingGraph S).Adj D A := ⟨fun h => h4 (congrArg Subtype.val h), c4⟩
    have hAC : A ≠ C := fun h => h5' (congrArg Subtype.val h)
    have hBD : B ≠ D := fun h => h6 (congrArg Subtype.val h)
    have hw : (SimpleGraph.Walk.cons hAB (.cons hBC (.cons hCD (.cons hDA .nil)))).IsCycle := by
      have := hAB.ne; have := hBC.ne; have := hCD.ne; have := hDA.ne
      simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
      grind
    have := hw.girth_le_length
    simp at this
    omega
  obtain ⟨a, w, hw, hl⟩ := SimpleGraph.exists_girth_eq_length.2 hna
  set g := (commutingGraph S).girth with hgdef
  let v : ℕ → {x : S // x ∉ Set.center S} := fun i => w.getVert (i % g)
  have hadj : ∀ i, (commutingGraph S).Adj (v i) (v (i+1)) := by
    intro i
    have hlt : i % g < g := Nat.mod_lt _ (by omega)
    have h := w.adj_getVert_succ (i := i % g) (by omega)
    have : v (i+1) = w.getVert (i % g + 1) := by
      simp only [v]
      by_cases h' : i % g + 1 = g
      · have : (i+1) % g = 0 := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega), h', Nat.mod_self]
        rw [this, h', hl]; simp
      · congr 1
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]; exact h
  have hinj : ∀ i, v i ≠ v (i+2) := by
    intro i h
    have hlt : i % g < g := Nat.mod_lt _ (by omega)
    have hlt' : (i+2) % g < g := Nat.mod_lt _ (by omega)
    have := hw.getVert_injOn' (x₁ := i % g) (x₂ := (i+2) % g)
      (by simp; omega) (by simp; omega) h
    have h0 : (i + 2) ≡ i + 0 [MOD g] := by simpa [Nat.ModEq] using this.symm
    have := Nat.ModEq.add_left_cancel' i h0
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at this
    omega
  have hadj' : ∀ i, ((v i).1 ≠ (v (i+1)).1) ∧ (v i).1 * (v (i+1)).1 = (v (i+1)).1 * (v i).1 :=
    fun i => ⟨fun h => (hadj i).1 (Subtype.ext h), (hadj i).2⟩
  have hinj' : ∀ i, (v i).1 ≠ (v (i+2)).1 := fun i h => hinj i (Subtype.ext h)
  have hper : ∀ i, v (i + g) = v i := fun i => by simp [v]
  -- two neighbours
  have nb : ∀ (P : S → Prop), (∀ i, P (v i).1) → ∀ i a, ∃ n, P n ∧ n ≠ a ∧ n ≠ (v i).1 ∧
      (v i).1 * n = n * (v i).1 := by
    intro P hP i a
    have e : v i = v (i + g - 1 + 1) := by
      rw [show i + g - 1 + 1 = i + g by omega, hper]
    by_cases h : (v (i+1)).1 = a
    · refine ⟨(v (i+g-1)).1, hP _, ?_, ?_, ?_⟩
      · rw [← h, ← hper (i+1)]
        have := hinj' (i+g-1)
        rwa [show i + g - 1 + 2 = i + 1 + g by omega] at this
      · rw [e]; exact (hadj' _).1
      · rw [e]; exact (hadj' _).2.symm
    · exact ⟨_, hP _, h, (hadj' i).1.symm, (hadj' i).2⟩
  have d2 : ∀ i, Deg2 (v i).1 := fun i =>
    ⟨nc_iff.1 (v i).2, nb NC (fun i => nc_iff.1 (v i).2) i⟩
  have gd : ∀ i, Good (v i).1 := fun i => ⟨d2 i, nb Deg2 d2 i⟩
  refine even_of_seq hS' hT hQ g (fun i => (v i).1) gd (fun i => (hadj' i).1) hinj'
    (fun i => (hadj' i).2) ?_ ?_
  · have := hper 0; rw [zero_add] at this; exact congrArg _ this
  · have := hper 1; rw [add_comm] at this; exact congrArg _ this

/-- "Every element lies in a subgroup of `S`": a subset `T` closed under multiplication with a
two-sided identity `e ∈ T` and inverses. (Theorem 2.1 of the source.) -/
theorem isCompletelyRegular_iff_subgroup : IsCompletelyRegular S ↔
    ∀ x : S, ∃ T : Subsemigroup S, x ∈ T ∧ ∃ e ∈ T, (∀ a ∈ T, e * a = a ∧ a * e = a) ∧
      ∀ a ∈ T, ∃ b ∈ T, a * b = e ∧ b * a = e := by
  constructor
  · rintro ⟨inv, h⟩ x
    obtain ⟨y, hy⟩ : ∃ y, y = inv x := ⟨_, rfl⟩
    have h1 : x * y * x = x := by rw [hy]; exact (h x).2.1
    have h3 : y * x = x * y := by rw [hy]; exact (h x).2.2
    have h2 : y * x * y = y := by
      have := (h (inv x)).2.1; rw [(h x).1] at this; rw [hy]; exact this
    have ee : x * y * (x * y) = x * y := by rw [← mul_assoc, h1]
    refine ⟨⟨{a | x * y * a = a ∧ a * (x * y) = a ∧ ∃ b, x * y * b = b ∧ b * (x * y) = b ∧
      a * b = x * y ∧ b * a = x * y}, ?_⟩, ?_, x * y, ?_, ?_, ?_⟩
    · rintro a c ⟨a1, a2, b, b1, b2, b3, b4⟩ ⟨c1, c2, d, d1, d2, d3, d4⟩
      refine ⟨by rw [← mul_assoc, a1], by rw [mul_assoc, c2], d * b, by rw [← mul_assoc, d1],
        by rw [mul_assoc, b2], ?_, ?_⟩
      · rw [mul_assoc, ← mul_assoc c, d3, b1, b3]
      · rw [mul_assoc, ← mul_assoc b, b4, c1, d4]
    · exact ⟨h1, by rw [← h3, ← mul_assoc, h1], y, by rw [← h3, h2], by
        rw [← mul_assoc, h2], rfl, h3⟩
    · exact ⟨ee, ee, x * y, ee, ee, ee, ee⟩
    · rintro a ⟨a1, a2, -⟩; exact ⟨a1, a2⟩
    · rintro a ⟨a1, a2, b, b1, b2, b3, b4⟩
      exact ⟨b, ⟨b1, b2, a, a1, a2, b4, b3⟩, b3, b4⟩
  · intro h
    have h' : ∀ x : S, ∃ y, Inv x y := by
      intro x
      obtain ⟨T, hx, e, he, h1, h2⟩ := h x
      obtain ⟨b, hb, b1, b2⟩ := h2 x hx
      exact ⟨b, by rw [b1, (h1 x hx).1], by rw [b2, (h1 b hb).1], by rw [b1, b2]⟩
    choose inv hinv using h'
    refine ⟨inv, fun x => ⟨?_, (hinv x).1, (hinv x).2.2.symm⟩⟩
    -- commuting inverses are unique
    have a := hinv x
    have b := hinv (inv x)
    have cxy : x * inv (inv x) = inv (inv x) * x := (b.comm a.2.2.symm).symm
    obtain ⟨z, hz⟩ : ∃ z, z = inv (inv x) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = inv x := ⟨_, rfl⟩
    rw [← hy] at a
    rw [← hz, ← hy] at b
    rw [← hz] at cxy ⊢
    have p : z * y = x * y := by
      calc z * y = z * (y * x * y) := by rw [a.2.1]
        _ = y * (z * x) * y := by rw [← mul_assoc, ← mul_assoc, ← b.2.2]; simp only [mul_assoc]
        _ = x * (y * z * y) := by rw [← cxy, ← mul_assoc, ← a.2.2]; simp only [mul_assoc]
        _ = x * y := by rw [b.1]
    calc z = z * y * z := b.2.1.symm
      _ = x * (y * z) := by rw [p, mul_assoc]
      _ = x * (y * x) := by rw [b.2.2, p, a.2.2]
      _ = x := by rw [← mul_assoc, a.1]

/-- Problem 7.3 of the source, for odd `n ≥ 5`: the answer is no. -/
theorem no_odd_girth [Finite S] (hS : IsCompletelyRegular S) {n : ℕ} (hn : Odd n) (h5 : 5 ≤ n) :
    (commutingGraph S).girth ≠ n := by
  rintro rfl
  exact Nat.not_even_iff_odd.2 hn (even_girth hS h5)

end CR
#print axioms CR.even_girth
#print axioms CR.no_odd_girth
#print axioms CR.isCompletelyRegular_iff_subgroup
