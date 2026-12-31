import QC.Small
open Finset
namespace QCat

/-- the number whose `L` digits in base `2^B` are all `(2^t-1) 2^(B-t)` -/
def rep (B t L : Nat) : Nat :=
  Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 t) 1) (B-t))
    (Nat.div (Nat.sub (Nat.shiftLeft 1 (B*L)) 1) (Nat.sub (Nat.shiftLeft 1 B) 1))

lemma rep_digit {B t L : ℕ} (hB : 0 < B) (htB : t ≤ B) (i : ℕ) (hi : i < L) :
    D B (rep B t L) i = (2 ^ t - 1) * 2 ^ (B - t) := by
  have hβ : 1 < 2 ^ B := Nat.one_lt_two_pow (by omega)
  have e : rep B t L = (2 ^ t - 1) * 2 ^ (B - t) * ∑ j ∈ range L, (2 ^ B) ^ j := by
    rw [Nat.geomSum_eq hβ, rep, shl, shl, shl, pow_mul]
    show (Nat.shiftLeft _ _) * _ = _
    congr 1
    exact Nat.shiftLeft_eq _ _
  have hcβ : (2 ^ t - 1) * 2 ^ (B - t) < 2 ^ B := by
    have : 2 ^ t * 2 ^ (B - t) = 2 ^ B := by rw [← pow_add]; congr 1; omega
    rw [← this]; exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) one_pos) (by positivity)
  rw [e, D]
  generalize (2 ^ t - 1) * 2 ^ (B - t) = c at *
  generalize 2 ^ B = β at *
  have lt : ∀ j, c * ∑ j ∈ range j, β ^ j < β ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, mul_add, pow_succ]
      calc _ < β ^ j + c * β ^ j := by omega
        _ = β ^ j * (c + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hcβ
  obtain ⟨r, rfl⟩ : ∃ r, L = i + (r + 1) := ⟨L - i - 1, by omega⟩
  have e2 : c * ∑ j ∈ range (i + (r + 1)), β ^ j =
      c * ∑ j ∈ range i, β ^ j + β ^ i * (c + β * (c * ∑ j ∈ range r, β ^ j)) := by
    rw [sum_range_add, sum_range_succ' _ r]
    have : ∑ k ∈ range r, β ^ (i + (k + 1)) = β ^ i * (β * ∑ k ∈ range r, β ^ k) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [e2, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (lt i), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcβ]

/-- tests that all digits are below `2^(B-t)` with one operation -/
def small (B t L N : Nat) : Bool := Nat.beq (Nat.land N (rep B t L)) 0

lemma small_spec {B t L N : ℕ} (hB : 0 < B) (htB : t ≤ B) (H : small B t L N = true) :
    ∀ i < L, D B N i ≤ 2 ^ (B - t) := by
  intro i hi
  have H : N &&& rep B t L = 0 := Nat.eq_of_beq_eq_true H
  have key : ∀ M, ∀ r < B, (D B M i).testBit r = M.testBit (B * i + r) := by
    intro M r hr
    rw [D, Nat.testBit_mod_two_pow, ← pow_mul, Nat.testBit_div_two_pow]
    simp [hr, add_comm]
  refine le_of_lt (Nat.lt_pow_two_of_testBit _ fun r hr => ?_)
  by_cases hrB : r < B
  · have h1 := congrArg (fun M => M.testBit (B * i + r)) H
    simp only [Nat.testBit_and, Nat.zero_testBit] at h1
    rw [← key _ r hrB, ← key _ r hrB, rep_digit hB htB i hi, mul_comm, Nat.testBit_two_pow_mul,
      Nat.testBit_two_pow_sub_one] at h1
    have h2 : r - (B - t) < t := by omega
    simpa [hr, h2] using h1
  · rw [D]
    exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

end QCat
