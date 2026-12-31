import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-! # q-Catalan polynomials: algebra -/

open Finset Polynomial

namespace QCat

/-- Gaussian binomial `[a+r, r]`, by its Pascal rule. -/
noncomputable def G : ℕ → ℕ → ℤ[X]
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, r + 1 => G a (r + 1) + X ^ (a + 1) * G (a + 1) r

@[simp] lemma G_zero_left (r : ℕ) : G 0 r = 1 := by simp [G]
@[simp] lemma G_zero_right (a : ℕ) : G a 0 = 1 := by cases a <;> simp [G]
lemma G_succ (a r : ℕ) : G (a + 1) (r + 1) = G a (r + 1) + X ^ (a + 1) * G (a + 1) r := by
  rw [G]

/-- `∏_{j=1}^r (1 - X^(a+j))` -/
noncomputable def F (a r : ℕ) : ℤ[X] := ∏ j ∈ range r, (1 - X ^ (a + (j + 1)))

lemma F_succ (a r : ℕ) : F a (r + 1) = F a r * (1 - X ^ (a + (r + 1))) := prod_range_succ _ _
lemma F_succ' (a r : ℕ) : F a (r + 1) = (1 - X ^ (a + 1)) * F (a + 1) r := by
  rw [F, prod_range_succ', F, mul_comm]
  congr 1
  exact prod_congr rfl fun j _ => by rw [show a + (j + 1 + 1) = a + 1 + (j + 1) by omega]

lemma G_mul (a r : ℕ) : G a r * F 0 r = F a r := by
  induction a generalizing r with
  | zero => simp
  | succ a iha =>
    induction r with
    | zero => simp [F]
    | succ r ihr =>
      rw [G_succ, add_mul, iha, F_succ' a r, F_succ 0 r,
        show X ^ (a + 1) * G (a + 1) r * (F 0 r * (1 - X ^ (0 + (r + 1)))) =
          X ^ (a + 1) * (1 - X ^ (0 + (r + 1))) * (G (a + 1) r * F 0 r) by ring, ihr, F_succ (a + 1) r]
      ring

lemma one_sub_X_pow_ne {m : ℕ} (hm : m ≠ 0) : (1 - X ^ m : ℤ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  simp [Polynomial.coeff_X_pow, hm, eq_comm] at this

lemma F_ne (a r : ℕ) : F a r ≠ 0 := prod_ne_zero_iff.2 fun j _ => one_sub_X_pow_ne (by omega)

/-- The q-Catalan polynomial `C_(m+1)`. -/
noncomputable def P (m : ℕ) : ℤ[X] := G (m + 1) (m + 1) - X * G m (m + 2)

lemma prod_Icc_eq (n m : ℕ) : ∏ j ∈ Icc 2 (m + 1), (1 - X ^ (n + j) : ℤ[X]) = F (n + 1) m := by
  rw [F, ← Finset.Ico_succ_right_eq_Icc, prod_Ico_eq_prod_range]
  exact prod_congr (by simp) fun j _ => by rw [show n + (2 + j) = n + 1 + (j + 1) by omega]

lemma P_mul (m : ℕ) : P m * F 1 m = F (m + 2) m := by
  have h1 := G_mul (m + 1) (m + 1)
  have h2 := G_mul m (m + 2)
  have hne : ((1 - X ^ (1:ℕ)) * (1 - X ^ (m + 2)) : ℤ[X]) ≠ 0 :=
    mul_ne_zero (one_sub_X_pow_ne (by omega)) (one_sub_X_pow_ne (by omega))
  apply mul_right_cancel₀ hne
  have e1 : F 0 (m + 1) = (1 - X ^ (1:ℕ)) * F 1 m := F_succ' 0 m
  have e2 : F 0 (m + 2) = F 0 (m + 1) * (1 - X ^ (m + 2)) := by rw [F_succ 0 (m + 1), zero_add]
  have e3 : F (m + 1) (m + 1) = (1 - X ^ (m + 2)) * F (m + 2) m := F_succ' (m + 1) m
  have e4 : F m (m + 2) = (1 - X ^ (m + 1)) * F (m + 1) (m + 1) := F_succ' m (m + 1)
  rw [e2, e4, e1, e3] at h2
  rw [e1, e3] at h1
  rw [P]
  calc _ = (G (m + 1) (m + 1) * ((1 - X ^ (1:ℕ)) * F 1 m)) * (1 - X ^ (m + 2))
        - X * (G m (m + 2) * ((1 - X ^ (1:ℕ)) * F 1 m * (1 - X ^ (m + 2)))) := by ring
    _ = _ := by rw [h1, h2]; ring

lemma natDegree_one_sub {m : ℕ} (hm : m ≠ 0) : (1 - X ^ m : ℤ[X]).natDegree = m := by
  rw [← natDegree_neg, neg_sub]; exact natDegree_X_pow_sub_C (n := m) (a := (1:ℤ))

lemma natDegree_F (a r : ℕ) : (F a r).natDegree = ∑ j ∈ range r, (a + (j + 1)) := by
  rw [F, natDegree_prod _ _ fun j _ => one_sub_X_pow_ne (by omega)]
  exact sum_congr rfl fun j _ => natDegree_one_sub (by omega)

lemma P_ne (m : ℕ) : P m ≠ 0 := by
  intro h; have := P_mul m; rw [h, zero_mul] at this; exact F_ne _ _ this.symm

lemma natDegree_P (m : ℕ) : (P m).natDegree = m * (m + 1) := by
  have h := congrArg natDegree (P_mul m)
  rw [natDegree_mul (P_ne m) (F_ne _ _), natDegree_F, natDegree_F] at h
  have : ∑ j ∈ range m, (m + 2 + (j + 1)) = m * (m + 1) + ∑ j ∈ range m, (1 + (j + 1)) := by
    rw [sum_congr rfl (fun j _ => show m + 2 + (j + 1) = (m + 1) + (1 + (j + 1)) by omega),
      sum_add_distrib]; simp
  omega

lemma reverse_one_sub {m : ℕ} (hm : m ≠ 0) : (1 - X ^ m : ℤ[X]).reverse = -(1 - X ^ m) := by
  ext k
  rw [coeff_reverse, natDegree_one_sub hm, coeff_neg]
  simp only [coeff_sub, coeff_one, coeff_X_pow]
  rcases le_or_gt k m with hk | hk
  · rw [revAt_le hk]
    by_cases h0 : k = 0
    · subst h0; simp [hm]; omega
    · by_cases h1 : k = m
      · subst h1; simp [h0, eq_comm]
      · simp [h0, h1, show m - k ≠ 0 by omega, show m - k ≠ m by omega]
  · rw [revAt_eq_self_of_lt hk]
    simp [show k ≠ 0 by omega, show k ≠ m by omega]

lemma reverse_F (a r : ℕ) : (F a r).reverse = (-1) ^ r * F a r := by
  induction r with
  | zero => simpa [F] using reverse_C (1:ℤ)
  | succ r ih =>
    rw [F_succ, reverse_mul_of_domain, ih, reverse_one_sub (by omega)]; ring

lemma reverse_P (m : ℕ) : (P m).reverse = P m := by
  have h := congrArg reverse (P_mul m)
  rw [reverse_mul_of_domain, reverse_F, reverse_F, ← P_mul m] at h
  have hne : ((-1) ^ m * F 1 m : ℤ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (F_ne _ _)
  apply mul_right_cancel₀ hne
  rw [h]; ring

/-- symmetry of the coefficients -/
lemma coeff_symm {m k : ℕ} (hk : k ≤ m * (m + 1)) :
    (P m).coeff (m * (m + 1) - k) = (P m).coeff k := by
  conv_rhs => rw [← reverse_P m, coeff_reverse, natDegree_P, revAt_le hk]

/-- `C` is the q-Catalan number `C_n(q)`, as a power series with integer coefficients. -/
def IsQCatalan (n : ℕ) (C : PowerSeries ℤ) : Prop :=
  C * ∏ j ∈ Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) =
    ∏ j ∈ Icc 2 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (n + j))

lemma coe_prod (n m : ℕ) : ((∏ j ∈ Icc 2 (m + 1), (1 - X ^ (n + j)) : ℤ[X]) : PowerSeries ℤ) =
    ∏ j ∈ Icc 2 (m + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (n + j)) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  exact prod_congr rfl fun j _ => by simp

lemma coe_ne {p : ℤ[X]} (h : p ≠ 0) : (p : PowerSeries ℤ) ≠ 0 := by
  rwa [Ne, Polynomial.coe_eq_zero_iff]

lemma isQCatalan_iff (m : ℕ) (C : PowerSeries ℤ) : IsQCatalan (m + 1) C ↔ C = (P m : PowerSeries ℤ) := by
  have h := congrArg (fun p : ℤ[X] => (p : PowerSeries ℤ)) (P_mul m)
  have e1 := prod_Icc_eq 0 m
  have e2 := prod_Icc_eq (m + 1) m
  simp only [Polynomial.coe_mul] at h
  rw [show F (m + 2) m = F (m + 1 + 1) m from rfl, ← e2, show F 1 m = F (0 + 1) m from rfl, ← e1,
    coe_prod, coe_prod] at h
  simp only [zero_add] at h
  have hne : (∏ j ∈ Icc 2 (m + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ j)) ≠ 0 := by
    have := coe_ne (F_ne 1 m)
    rw [show F 1 m = F (0 + 1) m from rfl, ← e1, coe_prod] at this
    simpa using this
  unfold IsQCatalan
  rw [← h]
  exact ⟨fun h' => mul_right_cancel₀ hne h', fun h' => by rw [h']⟩

/-- the coefficients `a_k` -/
noncomputable def a (m k : ℕ) : ℤ := (P m).coeff k

/-- `q`-binomial theorem -/
lemma qbinom {R : Type*} [CommRing R] (z y : R) (N : ℕ) :
    ∏ j ∈ range N, (1 + y * z ^ (j + 1)) =
      ∑ r ∈ range (N + 1), z ^ (r * (r + 1) / 2) * aeval z (G (N - r) r) * y ^ r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, sum_range_succ' _ (N + 1), mul_add, mul_one, sum_mul]
    have key : ∀ r ∈ range (N + 1),
        z ^ ((r + 1) * (r + 1 + 1) / 2) * aeval z (G (N + 1 - (r + 1)) (r + 1)) * y ^ (r + 1) =
        (if r + 1 ≤ N then z ^ ((r + 1) * (r + 1 + 1) / 2) * aeval z (G (N - (r + 1)) (r + 1)) * y ^ (r + 1)
          else 0) + z ^ (r * (r + 1) / 2) * aeval z (G (N - r) r) * y ^ r * (y * z ^ (N + 1)) := by
      intro r hr
      have hr : r ≤ N := by simp only [mem_range] at hr; omega
      have ht : (r + 1) * (r + 1 + 1) / 2 = r * (r + 1) / 2 + (r + 1) := by
        rw [show (r + 1) * (r + 1 + 1) = r * (r + 1) + (r + 1) * 2 by ring]
        exact Nat.add_mul_div_right _ _ (by norm_num)
      rw [show N + 1 - (r + 1) = N - r by omega, ht]
      split_ifs with h
      · obtain ⟨b, hb⟩ : ∃ b, N - r = b + 1 := ⟨N - r - 1, by omega⟩
        rw [hb, G_succ, show N - (r + 1) = b by omega, show N + 1 = (b + 1) + (r + 1) by omega]
        simp only [map_add, map_mul, map_pow, aeval_X]
        ring
      · rw [show N - r = 0 by omega, show N = r by omega]
        simp only [G_zero_left, map_one]; ring
    rw [sum_congr rfl key, sum_add_distrib]
    have h0 : ∑ r ∈ range (N + 1), (if r + 1 ≤ N then
        z ^ ((r + 1) * (r + 1 + 1) / 2) * aeval z (G (N - (r + 1)) (r + 1)) * y ^ (r + 1) else 0) =
        ∑ r ∈ range N, z ^ ((r + 1) * (r + 1 + 1) / 2) * aeval z (G (N - (r + 1)) (r + 1)) * y ^ (r + 1) := by
      rw [sum_range_succ, ite_eq_right (by omega), add_zero]
      exact sum_congr rfl fun r hr => by rw [ite_eq_left (by simp only [mem_range] at hr; omega)]
    rw [h0, sum_range_succ' _ N]
    simp
    ring

end QCat
