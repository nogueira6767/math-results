import QC.Walk.W499
import QC.Walk.W599
import QC.Walk.W699
import QC.Walk.W799
import QC.Walk.W899
import QC.Walk.W999
import QC.Walk.W1000
import QC.Walk.W1100
import QC.Walk.W1200
import QC.Walk.W1300
import QC.Walk.W1400
import QC.Walk.W1500
import QC.Walk.W1600
import QC.Walk.W1700
import QC.Walk.W1800
import QC.Walk.W1900
import QC.Walk.W2000
import QC.Walk.W2100
import QC.Walk.W2200
import QC.Walk.W2300
import QC.Walk.W2400
import QC.Walk.W2500
import QC.Walk.W2600

/-! # The first 2648 coefficients, for every `n ≥ 501` -/

namespace QCat

lemma iter_add (B L : ℕ) : ∀ c c' m N, iter B L c' (m + c) (iter B L c m N) = iter B L (c + c') m N := by
  intro c
  induction c with
  | zero => intro c' m N; simp [iter]
  | succ c ih =>
    intro c' m N
    rw [iter, show m + (c + 1) = m + 1 + c by omega, ih, show c + 1 + c' = (c + c') + 1 by omega, iter]

lemma chunk {c m a N : ℕ} (i : ℕ) (hm : m = a + i) (ha : 499 ≤ a)
    (hS : St 186 2649 (2 ^ 172) m (iter 186 2649 i a N))
    (H : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 c m (iter 186 2649 i a N) = true) :
    St 186 2649 (2 ^ 172) (m + c) (iter 186 2649 (i + c) a N) ∧
      ∀ m', m < m' → m' ≤ m + c → GoodLow 2649 m' := by
  rw [shl] at H
  have h3 : 2649 / (m + 3) ≤ 2649 / 502 := Nat.div_le_div_left (by omega) (by norm_num)
  have := walkC_spec (h := 2 ^ 184) (by norm_num) (by norm_num) c m _ (by
    calc 4 * 2 ^ 172 * (2649 / (m + 3) + 1) ≤ 4 * 2 ^ 172 * (2649 / 502 + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ 184 := by norm_num) hS H
  subst hm
  rwa [iter_add] at this

lemma iter_zero (B L m N : ℕ) : iter B L 0 m N = N := by rw [iter]

/-- a chunk that starts at a resting point -/
lemma chunk0 {c m N : ℕ} (ha : 499 ≤ m) (hS : St 186 2649 (2 ^ 172) m N)
    (H : walkC 186 2649 (Nat.shiftLeft 1 172) 161 4 c m (iter 186 2649 0 m N) = true) :
    St 186 2649 (2 ^ 172) (m + c) (iter 186 2649 c m N) ∧
      ∀ m', m < m' → m' ≤ m + c → GoodLow 2649 m' := by
  have := chunk (c := c) (m := m) (a := m) (N := N) 0 rfl ha (by rwa [iter_zero]) H
  rwa [zero_add] at this

section
attribute [local irreducible] iter walkC St GoodLow L499 L1000 L1500 L2000 L2300

lemma s599' : St 186 2649 (2 ^ 172) 599 (iter 186 2649 100 499 L499) ∧
    ∀ m', 499 < m' → m' ≤ 599 → GoodLow 2649 m' :=
  chunk0 (by norm_num) st499 w499
lemma s699' : St 186 2649 (2 ^ 172) 699 (iter 186 2649 200 499 L499) ∧
    ∀ m', 599 < m' → m' ≤ 699 → GoodLow 2649 m' :=
  chunk 100 (by norm_num) (by norm_num) s599'.1 w599
lemma s799' : St 186 2649 (2 ^ 172) 799 (iter 186 2649 300 499 L499) ∧
    ∀ m', 699 < m' → m' ≤ 799 → GoodLow 2649 m' :=
  chunk 200 (by norm_num) (by norm_num) s699'.1 w699
lemma s899' : St 186 2649 (2 ^ 172) 899 (iter 186 2649 400 499 L499) ∧
    ∀ m', 799 < m' → m' ≤ 899 → GoodLow 2649 m' :=
  chunk 300 (by norm_num) (by norm_num) s799'.1 w799
lemma s999' : St 186 2649 (2 ^ 172) 999 (iter 186 2649 500 499 L499) ∧
    ∀ m', 899 < m' → m' ≤ 999 → GoodLow 2649 m' :=
  chunk 400 (by norm_num) (by norm_num) s899'.1 w899
lemma s1000' : St 186 2649 (2 ^ 172) 1000 (iter 186 2649 501 499 L499) ∧
    ∀ m', 999 < m' → m' ≤ 1000 → GoodLow 2649 m' :=
  chunk 500 (by norm_num) (by norm_num) s999'.1 w999
lemma s1000 : St 186 2649 (2 ^ 172) 1000 L1000 := by
  have := s1000'.1; rwa [e1000] at this
lemma s1100' : St 186 2649 (2 ^ 172) 1100 (iter 186 2649 100 1000 L1000) ∧
    ∀ m', 1000 < m' → m' ≤ 1100 → GoodLow 2649 m' :=
  chunk0 (by norm_num) s1000 w1000
lemma s1200' : St 186 2649 (2 ^ 172) 1200 (iter 186 2649 200 1000 L1000) ∧
    ∀ m', 1100 < m' → m' ≤ 1200 → GoodLow 2649 m' :=
  chunk 100 (by norm_num) (by norm_num) s1100'.1 w1100
lemma s1300' : St 186 2649 (2 ^ 172) 1300 (iter 186 2649 300 1000 L1000) ∧
    ∀ m', 1200 < m' → m' ≤ 1300 → GoodLow 2649 m' :=
  chunk 200 (by norm_num) (by norm_num) s1200'.1 w1200
lemma s1400' : St 186 2649 (2 ^ 172) 1400 (iter 186 2649 400 1000 L1000) ∧
    ∀ m', 1300 < m' → m' ≤ 1400 → GoodLow 2649 m' :=
  chunk 300 (by norm_num) (by norm_num) s1300'.1 w1300
lemma s1500' : St 186 2649 (2 ^ 172) 1500 (iter 186 2649 500 1000 L1000) ∧
    ∀ m', 1400 < m' → m' ≤ 1500 → GoodLow 2649 m' :=
  chunk 400 (by norm_num) (by norm_num) s1400'.1 w1400
lemma s1500 : St 186 2649 (2 ^ 172) 1500 L1500 := by
  have := s1500'.1; rwa [e1500] at this
lemma s1600' : St 186 2649 (2 ^ 172) 1600 (iter 186 2649 100 1500 L1500) ∧
    ∀ m', 1500 < m' → m' ≤ 1600 → GoodLow 2649 m' :=
  chunk0 (by norm_num) s1500 w1500
lemma s1700' : St 186 2649 (2 ^ 172) 1700 (iter 186 2649 200 1500 L1500) ∧
    ∀ m', 1600 < m' → m' ≤ 1700 → GoodLow 2649 m' :=
  chunk 100 (by norm_num) (by norm_num) s1600'.1 w1600
lemma s1800' : St 186 2649 (2 ^ 172) 1800 (iter 186 2649 300 1500 L1500) ∧
    ∀ m', 1700 < m' → m' ≤ 1800 → GoodLow 2649 m' :=
  chunk 200 (by norm_num) (by norm_num) s1700'.1 w1700
lemma s1900' : St 186 2649 (2 ^ 172) 1900 (iter 186 2649 400 1500 L1500) ∧
    ∀ m', 1800 < m' → m' ≤ 1900 → GoodLow 2649 m' :=
  chunk 300 (by norm_num) (by norm_num) s1800'.1 w1800
lemma s2000' : St 186 2649 (2 ^ 172) 2000 (iter 186 2649 500 1500 L1500) ∧
    ∀ m', 1900 < m' → m' ≤ 2000 → GoodLow 2649 m' :=
  chunk 400 (by norm_num) (by norm_num) s1900'.1 w1900
lemma s2000 : St 186 2649 (2 ^ 172) 2000 L2000 := by
  have := s2000'.1; rwa [e2000] at this
lemma s2100' : St 186 2649 (2 ^ 172) 2100 (iter 186 2649 100 2000 L2000) ∧
    ∀ m', 2000 < m' → m' ≤ 2100 → GoodLow 2649 m' :=
  chunk0 (by norm_num) s2000 w2000
lemma s2200' : St 186 2649 (2 ^ 172) 2200 (iter 186 2649 200 2000 L2000) ∧
    ∀ m', 2100 < m' → m' ≤ 2200 → GoodLow 2649 m' :=
  chunk 100 (by norm_num) (by norm_num) s2100'.1 w2100
lemma s2300' : St 186 2649 (2 ^ 172) 2300 (iter 186 2649 300 2000 L2000) ∧
    ∀ m', 2200 < m' → m' ≤ 2300 → GoodLow 2649 m' :=
  chunk 200 (by norm_num) (by norm_num) s2200'.1 w2200
lemma s2300 : St 186 2649 (2 ^ 172) 2300 L2300 := by
  have := s2300'.1; rwa [e2300] at this
lemma s2400' : St 186 2649 (2 ^ 172) 2400 (iter 186 2649 100 2300 L2300) ∧
    ∀ m', 2300 < m' → m' ≤ 2400 → GoodLow 2649 m' :=
  chunk0 (by norm_num) s2300 w2300
lemma s2500' : St 186 2649 (2 ^ 172) 2500 (iter 186 2649 200 2300 L2300) ∧
    ∀ m', 2400 < m' → m' ≤ 2500 → GoodLow 2649 m' :=
  chunk 100 (by norm_num) (by norm_num) s2400'.1 w2400
lemma s2600' : St 186 2649 (2 ^ 172) 2600 (iter 186 2649 300 2300 L2300) ∧
    ∀ m', 2500 < m' → m' ≤ 2600 → GoodLow 2649 m' :=
  chunk 200 (by norm_num) (by norm_num) s2500'.1 w2500
lemma s2648' : St 186 2649 (2 ^ 172) 2648 (iter 186 2649 348 2300 L2300) ∧
    ∀ m', 2600 < m' → m' ≤ 2648 → GoodLow 2649 m' :=
  chunk 300 (by norm_num) (by norm_num) s2600'.1 w2600

lemma goodLow_mid {m : ℕ} (h1 : 499 < m) (h2 : m ≤ 2648) : GoodLow 2649 m := by
  rcases le_or_gt m 599 with h | h1
  · exact s599'.2 m h1 h
  rcases le_or_gt m 699 with h | h1
  · exact s699'.2 m h1 h
  rcases le_or_gt m 799 with h | h1
  · exact s799'.2 m h1 h
  rcases le_or_gt m 899 with h | h1
  · exact s899'.2 m h1 h
  rcases le_or_gt m 999 with h | h1
  · exact s999'.2 m h1 h
  rcases le_or_gt m 1000 with h | h1
  · exact s1000'.2 m h1 h
  rcases le_or_gt m 1100 with h | h1
  · exact s1100'.2 m h1 h
  rcases le_or_gt m 1200 with h | h1
  · exact s1200'.2 m h1 h
  rcases le_or_gt m 1300 with h | h1
  · exact s1300'.2 m h1 h
  rcases le_or_gt m 1400 with h | h1
  · exact s1400'.2 m h1 h
  rcases le_or_gt m 1500 with h | h1
  · exact s1500'.2 m h1 h
  rcases le_or_gt m 1600 with h | h1
  · exact s1600'.2 m h1 h
  rcases le_or_gt m 1700 with h | h1
  · exact s1700'.2 m h1 h
  rcases le_or_gt m 1800 with h | h1
  · exact s1800'.2 m h1 h
  rcases le_or_gt m 1900 with h | h1
  · exact s1900'.2 m h1 h
  rcases le_or_gt m 2000 with h | h1
  · exact s2000'.2 m h1 h
  rcases le_or_gt m 2100 with h | h1
  · exact s2100'.2 m h1 h
  rcases le_or_gt m 2200 with h | h1
  · exact s2200'.2 m h1 h
  rcases le_or_gt m 2300 with h | h1
  · exact s2300'.2 m h1 h
  rcases le_or_gt m 2400 with h | h1
  · exact s2400'.2 m h1 h
  rcases le_or_gt m 2500 with h | h1
  · exact s2500'.2 m h1 h
  rcases le_or_gt m 2600 with h | h1
  · exact s2600'.2 m h1 h
  exact s2648'.2 m h1 h2

end

/-- for `n = m + 1 ≥ 501`: strict log-concavity for `72 ≤ k ≤ 2647`, and these `a_k` are positive -/
theorem goodLow {m : ℕ} (h1 : 499 < m) : GoodLow 2649 m := by
  rcases le_or_gt m 2648 with h | h
  · exact goodLow_mid h1 h
  · intro k hk hkL
    have := goodLow_mid (m := 2648) (by norm_num) le_rfl k hk hkL
    rwa [← a_stable (by omega) h.le, ← a_stable (by omega) h.le, ← a_stable (by omega) h.le] at this

end QCat
