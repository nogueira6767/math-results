import QC.Alg

/-! # Exact arithmetic: reading coefficients off one big number -/

open Finset Polynomial

namespace QCat

/-- `go f a b N`: with `a, b` followed by the first `f` digits of `N`, every triple of
neighbours satisfies `a c < b^2`, and all these digits are at most `h`.
(Written with `Nat.rec` because Lean's kernel then needs less memory.) -/
def go (B mask h f : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => true)
    (fun _ ih a b N => (fun c => Nat.ble (Nat.succ (Nat.mul a c)) (Nat.mul b b) &&
      (Nat.ble c h && ih b c (Nat.shiftRight N B))) (Nat.land N mask)) f
def leaf (B mask h f N : Nat) : Bool :=
  go B mask h f (Nat.land N mask) (Nat.land (Nat.shiftRight N B) mask) (Nat.shiftRight N (2*B))
/-- checks `f * 2^d` consecutive triples of digits, by halving -/
def chk (B mask h f d : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun N => leaf B mask h f N)
    (fun d ih N => ih (Nat.land N (Nat.sub (Nat.shiftLeft 1 (B*(f*2^d+2))) 1)) &&
      ih (Nat.shiftRight N (B*(f*2^d)))) d
/-- checks that the first `f` digits are at most `h` -/
def low (B mask h f : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih N => Nat.ble (Nat.land N mask) h && ih (Nat.shiftRight N B)) f

lemma go_succ (B mask h f a b N : Nat) : go B mask h (f+1) a b N =
    (Nat.ble (Nat.succ (Nat.mul a (Nat.land N mask))) (Nat.mul b b) &&
      (Nat.ble (Nat.land N mask) h && go B mask h f b (Nat.land N mask) (Nat.shiftRight N B))) := rfl
lemma chk_zero (B mask h f N : Nat) : chk B mask h f 0 N = leaf B mask h f N := rfl
lemma chk_succ (B mask h f d N : Nat) : chk B mask h f (d+1) N =
    (chk B mask h f d (Nat.land N (Nat.sub (Nat.shiftLeft 1 (B*(f*2^d+2))) 1)) &&
      chk B mask h f d (Nat.shiftRight N (B*(f*2^d)))) := rfl
lemma low_succ (B mask h f N : Nat) : low B mask h (f+1) N =
    (Nat.ble (Nat.land N mask) h && low B mask h f (Nat.shiftRight N B)) := rfl

def D (B N i : ℕ) : ℕ := N / (2 ^ B) ^ i % 2 ^ B

lemma land_mask (N B : ℕ) : Nat.land N (Nat.sub (Nat.shiftLeft 1 B) 1) = N % 2 ^ B := by
  have : Nat.shiftLeft 1 B = 2 ^ B := by
    show 1 <<< B = _; rw [Nat.shiftLeft_eq, one_mul]
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod N B
lemma shr (N B : ℕ) : Nat.shiftRight N B = N / 2 ^ B := Nat.shiftRight_eq_div_pow N B

lemma D_div (B N i j : ℕ) : D B (N / 2 ^ (B * j)) i = D B N (i + j) := by
  rw [D, D, Nat.div_div_eq_div_mul, pow_mul, ← pow_add, add_comm]
lemma D_mod {B N i j : ℕ} (h : i < j) : D B (N % 2 ^ (B * j)) i = D B N i := by
  rw [D, D, pow_mul]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show i + c + 1 = i + (c + 1) by omega, pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
lemma D_zero (B N : ℕ) : D B N 0 = N % 2 ^ B := by simp [D]

lemma go_spec {B h : ℕ} : ∀ f a b N, go B (Nat.sub (Nat.shiftLeft 1 B) 1) h f a b N = true →
    ∀ i < f, (if i = 0 then a else if i = 1 then b else D B N (i - 2)) * D B N i <
      (if i = 0 then b else D B N (i - 1)) ^ 2 ∧ D B N i ≤ h := by
  intro f
  induction f with
  | zero => intro a b N _ i hi; omega
  | succ f ih =>
    intro a b N hg i hi
    simp only [go_succ, land_mask, shr, Bool.and_eq_true] at hg
    obtain ⟨h1, h2, h3⟩ := hg
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 := Nat.le_of_ble_eq_true h2
    have key := ih _ _ _ h3
    have hD : ∀ i, D B (N / 2 ^ B) i = D B N (i + 1) := fun i => by simpa using D_div B N i 1
    rcases i with _ | i
    · simp only [D_zero, ite_true]
      exact ⟨by rw [pow_two]; exact h1, h2⟩
    · have := key i (by omega)
      simp only [hD] at this
      rcases i with _ | _ | i
      · simpa [D_zero] using this
      · simpa [D_zero] using this
      · simpa using this

lemma leaf_spec {B h f N : ℕ} (H : leaf B (Nat.sub (Nat.shiftLeft 1 B) 1) h f N = true) :
    ∀ i < f, D B N i * D B N (i + 2) < D B N (i + 1) ^ 2 ∧ D B N (i + 2) ≤ h := by
  intro i hi
  have := go_spec _ _ _ _ H i hi
  simp only [land_mask, shr] at this
  rw [show 2 * B = B * 2 by ring] at this
  simp only [D_div] at this
  have e1 : N / 2 ^ B % 2 ^ B = D B N 1 := by simp [D]
  rw [e1, ← D_zero] at this
  rcases i with _ | _ | i
  · simpa using this
  · simpa using this
  · simpa [add_assoc] using this

lemma chk_spec {B h f : ℕ} : ∀ d N, chk B (Nat.sub (Nat.shiftLeft 1 B) 1) h f d N = true →
    ∀ i < f * 2 ^ d, D B N i * D B N (i + 2) < D B N (i + 1) ^ 2 ∧ D B N (i + 2) ≤ h := by
  intro d
  induction d with
  | zero => intro N H i hi; exact leaf_spec H i (by simpa using hi)
  | succ d ih =>
    intro N H i hi
    simp only [chk_succ, Bool.and_eq_true] at H
    obtain ⟨h1, h2⟩ := H
    rw [land_mask] at h1
    rw [shr] at h2
    by_cases hc : i < f * 2 ^ d
    · have := ih _ h1 i hc
      rwa [D_mod (by omega), D_mod (by omega), D_mod (by omega)] at this
    · have := ih _ h2 (i - f * 2 ^ d) (by
        have : f * 2 ^ (d + 1) = f * 2 ^ d + f * 2 ^ d := by ring
        omega)
      simp only [D_div] at this
      rwa [show i - f * 2 ^ d + f * 2 ^ d = i by omega,
        show i - f * 2 ^ d + 2 + f * 2 ^ d = i + 2 by omega,
        show i - f * 2 ^ d + 1 + f * 2 ^ d = i + 1 by omega] at this

lemma low_spec {B h : ℕ} : ∀ f N, low B (Nat.sub (Nat.shiftLeft 1 B) 1) h f N = true →
    ∀ i < f, D B N i ≤ h := by
  intro f
  induction f with
  | zero => intro N _ i hi; omega
  | succ f ih =>
    intro N H i hi
    simp only [low_succ, Bool.and_eq_true, land_mask, shr] at H
    rcases i with _ | i
    · rw [D_zero]; exact Nat.le_of_ble_eq_true H.1
    · have := ih _ H.2 i (by omega)
      rwa [show D B (N / 2 ^ B) i = D B N (i + 1) by simpa using D_div B N i 1] at this

/-- small coefficients can be read off as digits -/
lemma digits_eq {B h : ℕ} (hB : 2 * h < 2 ^ B) : ∀ (L : ℕ) (p : ℤ[X]) (N : ℕ),
    (((2 ^ B : ℕ) : ℤ) ^ L ∣ p.eval ((2 ^ B : ℕ) : ℤ) - N) →
    (∀ k < L, |p.coeff k| ≤ h) → (∀ k < L, D B N k ≤ h) → ∀ k < L, p.coeff k = D B N k := by
  intro L
  induction L with
  | zero => intro p N _ _ _ k hk; omega
  | succ L ih =>
    intro p N hdvd hp hN k hk
    set β : ℕ := 2 ^ B with hβ
    have hβ0 : (β : ℤ) ≠ 0 := by positivity
    have e := divX_mul_X_add p
    have ev : p.eval (β : ℤ) = p.divX.eval (β : ℤ) * β + p.coeff 0 := by
      conv_lhs => rw [← e]
      simp
    have hNd : (N : ℤ) = (N / β : ℕ) * β + D B N 0 := by
      rw [D_zero, mul_comm]; exact_mod_cast (Nat.div_add_mod N β).symm
    have h0 : p.coeff 0 = D B N 0 := by
      have d1 : (β : ℤ) ∣ p.coeff 0 - D B N 0 := by
        have h1 : (β : ℤ) ∣ p.eval (β : ℤ) - N := (dvd_pow_self _ (by omega)).trans hdvd
        rw [ev, hNd] at h1
        have h2 : (β : ℤ) ∣ (p.divX.eval (β : ℤ) - (N / β : ℕ)) * β := Dvd.intro_left _ rfl
        have := dvd_sub h1 h2
        convert this using 1; ring
      have b1 := hp 0 (by omega)
      have b2 := hN 0 (by omega)
      have : |p.coeff 0 - D B N 0| < β := by
        rw [abs_le] at b1; rw [abs_lt]
        have : (D B N 0 : ℤ) ≤ h := by exact_mod_cast b2
        have h3 : (2 * h : ℤ) < β := by exact_mod_cast hB
        constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd d1 this
      omega
    rcases k with _ | k
    · exact h0
    · have := ih p.divX (N / β) ?_ (fun k hk => by rw [coeff_divX]; exact hp _ (by omega))
        (fun k hk => by
          rw [show D B (N / β) k = D B N (k + 1) by simpa using D_div B N k 1]; exact hN _ (by omega))
        k (by omega)
      · rw [coeff_divX] at this
        rw [this, show D B (N / β) k = D B N (k + 1) by simpa using D_div B N k 1]
      · rw [ev, h0, hNd, pow_succ] at hdvd
        apply Int.dvd_of_mul_dvd_mul_right hβ0
        convert hdvd using 1
        push_cast; ring

end QCat
