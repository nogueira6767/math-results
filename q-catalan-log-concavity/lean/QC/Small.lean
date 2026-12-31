import QC.Digits

/-! # Exact check for one value of `n` -/

open Finset Polynomial

namespace QCat

/-- `∏_{j<2^d} (2^(B(a+j)) - 1)` -/
def pr (B : Nat) : Nat → Nat → Nat
  | 0, a => Nat.sub (Nat.shiftLeft 1 (B*a)) 1
  | d+1, a => Nat.mul (pr B d a) (pr B d (a+2^d))
def prn (B : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | d+1, a, n => bif Nat.ble (2^d) n then Nat.mul (pr B d a) (prn B d (a+2^d) (n-2^d)) else prn B d a n
/-- the value of the `q`-Catalan polynomial at `2^B` -/
def cat (B n : Nat) : Nat := Nat.div (prn B 9 (n+2) (n-1)) (prn B 9 2 (n-1))

def checkN (B h f d N : Nat) : Bool :=
  low B (Nat.sub (Nat.shiftLeft 1 B) 1) h 73 N &&
    chk B (Nat.sub (Nat.shiftLeft 1 B) 1) h f d (Nat.shiftRight N (B*71))

/-- the full check for `n`, all `72 ≤ k ≤ n(n-1)/2` -/
def ck (n f d : Nat) : Bool := checkN (2*n+2) (Nat.shiftLeft 1 (2*n)) f d (cat (2*n+2) n)

lemma shl (B : ℕ) : Nat.shiftLeft 1 B = 2 ^ B := by
  show 1 <<< B = _; rw [Nat.shiftLeft_eq, one_mul]

lemma pr_eq (B : ℕ) : ∀ d a, pr B d a = ∏ j ∈ range (2 ^ d), ((2 ^ B) ^ (a + j) - 1) := by
  intro d
  induction d with
  | zero => intro a; simp only [pr, shl, pow_zero, prod_range_one, add_zero, pow_mul]; rfl
  | succ d ih =>
    intro a
    rw [pr, ih, ih, pow_succ, mul_two, prod_range_add]
    simp only [add_assoc]; rfl

lemma prn_eq (B : ℕ) : ∀ d a n, n < 2 ^ d → prn B d a n = ∏ j ∈ range n, ((2 ^ B) ^ (a + j) - 1) := by
  intro d
  induction d with
  | zero => intro a n h; obtain rfl : n = 0 := by simpa using h
            simp [prn]
  | succ d ih =>
    intro a n h
    rw [prn]
    have e2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hc : 2 ^ d ≤ n
    · rw [Nat.ble_eq_true_of_le hc, Bool.cond_true, ih _ _ (by omega), pr_eq]
      conv_rhs => rw [show n = 2 ^ d + (n - 2 ^ d) by omega, prod_range_add]
      simp only [add_assoc]; rfl
    · rw [show Nat.ble (2 ^ d) n = false by
        rw [← Bool.not_eq_true]; exact fun h => hc (Nat.le_of_ble_eq_true h), Bool.cond_false,
        ih _ _ (by omega)]

lemma prn_cast {B d a n : ℕ} (h : n < 2 ^ d) :
    ((prn B d (a + 1) n : ℕ) : ℤ) = (-1) ^ n * (F a n).eval ((2 ^ B : ℕ) : ℤ) := by
  rw [prn_eq B d _ n h, F, eval_prod,
    show ((-1) ^ n : ℤ) = ∏ _j ∈ range n, (-1) by simp, ← prod_mul_distrib]
  push_cast
  refine prod_congr rfl fun j _ => ?_
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by positivity))]
  simp only [eval_sub, eval_one, eval_pow, eval_X]
  push_cast
  rw [show a + 1 + j = a + (j + 1) by omega]; ring

lemma cat_cast {B m : ℕ} (hB : B ≠ 0) (h : m < 512) :
    ((cat B (m + 1) : ℕ) : ℤ) = (P m).eval ((2 ^ B : ℕ) : ℤ) := by
  have h1 : ((prn B 9 (m + 1 + 2) m : ℕ) : ℤ) = _ := prn_cast (a := m + 2) h
  have h2 : ((prn B 9 2 m : ℕ) : ℤ) = _ := prn_cast (a := 1) h
  have hP := congrArg (fun p => (-1) ^ m * eval ((2 ^ B : ℕ) : ℤ) p) (P_mul m)
  simp only [eval_mul] at hP
  rw [← h1, mul_left_comm, ← h2] at hP
  have hne : ((prn B 9 2 m : ℕ) : ℤ) ≠ 0 := by
    rw [prn_eq B 9 _ m h, Nat.cast_ne_zero, prod_ne_zero_iff]
    intro j _
    have : 1 < (2 ^ B) ^ (2 + j) := Nat.one_lt_pow (by omega) (Nat.one_lt_pow hB (by norm_num))
    omega
  have : ((cat B (m + 1) : ℕ) : ℤ) = (prn B 9 (m + 1 + 2) m : ℕ) / (prn B 9 2 m : ℕ) := by
    exact Int.natCast_div _ _
  rw [this, ← hP, Int.mul_ediv_cancel _ hne]

lemma G_nonneg : ∀ a r k, 0 ≤ (G a r).coeff k := by
  intro a
  induction a with
  | zero => intro r k; rw [G_zero_left, coeff_one]; split_ifs <;> norm_num
  | succ a iha =>
    intro r
    induction r with
    | zero => intro k; rw [G_zero_right, coeff_one]; split_ifs <;> norm_num
    | succ r ihr =>
      intro k
      rw [G_succ, coeff_add, mul_comm, coeff_mul_X_pow']
      have := iha (r + 1) k
      split_ifs
      · exact add_nonneg this (ihr _)
      · simpa using this

lemma G_eval_one : ∀ a r, (G a r).eval 1 = ((a + r).choose r : ℕ) := by
  intro a
  induction a with
  | zero => intro r; simp
  | succ a iha =>
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [G_succ, eval_add, eval_mul, iha, ihr, eval_pow, eval_X, one_pow, one_mul,
        show a + 1 + (r + 1) = (a + 1 + r) + 1 by omega, Nat.choose_succ_succ,
        show a + 1 + r = a + (r + 1) by omega]
      push_cast; ring

lemma coeff_le_eval_one {p : ℤ[X]} (h : ∀ k, 0 ≤ p.coeff k) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  by_cases hk : k ≤ p.natDegree
  · have := single_le_sum (f := fun i => p.coeff i * 1 ^ i) (s := range (p.natDegree + 1))
      (fun i _ => by simpa using h i) (mem_range.2 (Nat.lt_succ_of_le hk))
    simpa using this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact sum_nonneg fun i _ => by simpa using h i

lemma P_bound (m k : ℕ) : |(P m).coeff k| ≤ ((2 ^ (2 * (m + 1)) : ℕ) : ℤ) := by
  have hG : ∀ a r, a + r = 2 * (m + 1) → ∀ k, (G a r).coeff k ≤ ((2 ^ (2 * (m + 1)) : ℕ) : ℤ) := by
    intro a r h k
    refine (coeff_le_eval_one (G_nonneg a r) k).trans ?_
    rw [G_eval_one, h]
    exact_mod_cast Nat.choose_le_two_pow _ _
  have h1 := hG (m + 1) (m + 1) (by omega) k
  have h0 := G_nonneg (m + 1) (m + 1) k
  rw [P, coeff_sub]
  rcases k with _ | k
  · simp only [coeff_X_mul_zero, sub_zero]; rwa [abs_of_nonneg h0]
  · rw [coeff_X_mul]
    have h2 := hG m (m + 2) (by omega) k
    have h3 := G_nonneg m (m + 2) k
    rw [abs_le]; constructor <;> linarith

/-- what `checkN` proves -/
lemma checkN_spec {B h f d N L : ℕ} {p : ℤ[X]} (hB : 2 * h < 2 ^ B)
    (H : checkN B h f d N = true) (hL : L ≤ f * 2 ^ d + 73)
    (hdvd : ((2 ^ B : ℕ) : ℤ) ^ L ∣ p.eval ((2 ^ B : ℕ) : ℤ) - N) (hp : ∀ k < L, |p.coeff k| ≤ h) :
    ∀ k, 72 ≤ k → k + 1 < L → p.coeff (k - 1) * p.coeff (k + 1) < p.coeff k ^ 2 := by
  simp only [checkN, Bool.and_eq_true] at H
  have h1 := low_spec _ _ H.1
  have h2 := chk_spec _ _ H.2
  rw [shr] at h2
  simp only [D_div] at h2
  have hd : ∀ k < L, D B N k ≤ h := by
    intro k hk
    by_cases hc : k < 73
    · exact h1 k hc
    · have := (h2 (k - 73) (by omega)).2
      rwa [show k - 73 + 2 + 71 = k by omega] at this
  have key := digits_eq hB L p N hdvd hp hd
  intro k hk hkL
  rw [key _ (by omega), key _ hkL, key k (by omega)]
  have := (h2 (k - 72) (by omega)).1
  rw [show k - 72 + 71 = k - 1 by omega, show k - 72 + 2 + 71 = k + 1 by omega,
    show k - 72 + 1 + 71 = k by omega] at this
  exact_mod_cast this

lemma ck_spec {m f d : ℕ} (hm : m < 512) (H : ck (m + 1) f d = true)
    (hf : m * (m + 1) / 2 ≤ f * 2 ^ d + 71) :
    ∀ k, 72 ≤ k → k ≤ m * (m + 1) / 2 → a m (k - 1) * a m (k + 1) < a m k ^ 2 := by
  intro k h1 h2
  refine checkN_spec (L := m * (m + 1) / 2 + 2) (h := 2 ^ (2 * (m + 1))) (B := 2 * (m + 1) + 2)
    (f := f) (d := d) (p := P m) (N := cat (2 * (m + 1) + 2) (m + 1)) ?_ ?_ (by omega) ?_
    (fun k _ => P_bound m k) k h1 (by omega)
  · rw [pow_add]; have : 0 < 2 ^ (2 * (m + 1)) := by positivity
    omega
  · rw [ck, shl] at H; exact H
  · rw [cat_cast (by omega) hm, sub_self]; exact dvd_zero _

end QCat
