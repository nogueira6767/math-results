import QC.Rep

/-! # Small `k`: a recursion in `n` for the first coefficients -/

open Finset Polynomial

namespace QCat

lemma P_succ (m : ℕ) : P (m + 1) * (1 - X ^ (m + 3)) =
    P m * ((1 + X ^ (m + 2)) * (1 - X ^ (2 * m + 3))) := by
  have h1 := P_mul m
  have h2 := P_mul (m + 1)
  have e1 : F 1 (m + 1) = F 1 m * (1 - X ^ (m + 2)) := by
    rw [F_succ, show 1 + (m + 1) = m + 2 by omega]
  have e2 : (1 - X ^ (m + 3)) * F (m + 3) (m + 1) =
      F (m + 2) m * (1 - X ^ (2 * m + 3)) * (1 - X ^ (2 * m + 4)) := by
    rw [← F_succ', F_succ, F_succ, show m + 2 + (m + 1) = 2 * m + 3 by omega,
      show m + 2 + (m + 1 + 1) = 2 * m + 4 by omega]
  have e3 : (1 - X ^ (2 * m + 4) : ℤ[X]) = (1 - X ^ (m + 2)) * (1 + X ^ (m + 2)) := by
    rw [show 2 * m + 4 = (m + 2) + (m + 2) by omega, pow_add]; ring
  have hne : (F 1 m * (1 - X ^ (m + 2)) : ℤ[X]) ≠ 0 :=
    mul_ne_zero (F_ne _ _) (one_sub_X_pow_ne (by omega))
  apply mul_right_cancel₀ hne
  calc P (m + 1) * (1 - X ^ (m + 3)) * (F 1 m * (1 - X ^ (m + 2)))
      = (1 - X ^ (m + 3)) * (P (m + 1) * F 1 (m + 1)) := by rw [e1]; ring
    _ = F (m + 2) m * (1 - X ^ (2 * m + 3)) * (1 - X ^ (2 * m + 4)) := by rw [h2, e2]
    _ = _ := by rw [← h1, e3]; ring

lemma coeff_mul_one_sub (p : ℤ[X]) (e k : ℕ) :
    (p * (1 - X ^ e)).coeff k = p.coeff k - if e ≤ k then p.coeff (k - e) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
lemma coeff_mul_one_add (p : ℤ[X]) (e k : ℕ) :
    (p * (1 + X ^ e)).coeff k = p.coeff k + if e ≤ k then p.coeff (k - e) else 0 := by
  rw [mul_add, mul_one, coeff_add, coeff_mul_X_pow']

/-- the first coefficients do not depend on `n` -/
lemma a_stable {m m' k : ℕ} (hk : k ≤ m + 1) (h : m ≤ m') : a m' k = a m k := by
  induction m', h using Nat.le_induction with
  | base => rfl
  | succ m' hm ih =>
    rw [← ih]
    have := congrArg (fun p : ℤ[X] => p.coeff k) (P_succ m')
    rw [← mul_assoc, coeff_mul_one_sub, coeff_mul_one_sub, coeff_mul_one_add,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at this
    simpa [a] using this

lemma bound_step {m L A : ℕ} (hA : ∀ k < L, |(P m).coeff k| ≤ A) :
    ∀ k < L, |(P (m + 1)).coeff k| ≤ ((4 * A * (k / (m + 3) + 1) : ℕ) : ℤ) := by
  have hQ : ∀ k < L, |(P m * ((1 + X ^ (m + 2)) * (1 - X ^ (2 * m + 3)))).coeff k| ≤ ((4 * A : ℕ) : ℤ) := by
    have h1 : ∀ k < L, |(P m * (1 + X ^ (m + 2))).coeff k| ≤ ((2 * A : ℕ) : ℤ) := by
      intro k hk
      rw [coeff_mul_one_add]
      have a1 := hA k hk
      split_ifs
      · have a2 := hA (k - (m + 2)) (by omega)
        refine (abs_add_le _ _).trans ?_; push_cast; linarith
      · rw [add_zero]; push_cast; linarith [abs_nonneg ((P m).coeff k)]
    intro k hk
    rw [← mul_assoc, coeff_mul_one_sub]
    have a1 := h1 k hk
    split_ifs
    · have a2 := h1 (k - (2 * m + 3)) (by omega)
      refine (abs_sub _ _).trans ?_; push_cast at *; linarith
    · rw [sub_zero]; push_cast at *; linarith [abs_nonneg ((P m * (1 + X ^ (m + 2))).coeff k)]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have := hQ k hk
    rw [← P_succ, coeff_mul_one_sub] at this
    split_ifs at this with hc
    · have h2 := ih (k - (m + 3)) (by omega) (by omega)
      have e : k / (m + 3) = (k - (m + 3)) / (m + 3) + 1 := Nat.div_eq_sub_div (by omega) hc
      rw [e]
      have h3 := abs_sub_abs_le_abs_sub ((P (m + 1)).coeff k) ((P (m + 1)).coeff (k - (m + 3)))
      push_cast at *; linarith
    · rw [sub_zero] at this
      refine this.trans ?_
      exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- `N + N β^e + N β^(2e) + ...`, modulo `2^W` (`W` a number of bits) -/
def geo (W : Nat) : Nat → Nat → Nat → Nat
  | 0, _, N => N
  | f+1, e, N => bif Nat.ble W e then N else
      geo W f (2*e) (Nat.land (Nat.add N (Nat.shiftLeft N e)) (Nat.sub (Nat.shiftLeft 1 W) 1))

/-- candidate for the next number -/
def nxt (B W m N : Nat) : Nat :=
  (fun Q => geo W 13 (B*(m+3)) (Nat.land (Nat.sub (Nat.add Q (Nat.shiftLeft 1 (4*W)))
      (Nat.shiftLeft Q (B*(2*m+3)))) (Nat.sub (Nat.shiftLeft 1 W) 1)))
    (Nat.land (Nat.add N (Nat.shiftLeft N (B*(m+2)))) (Nat.sub (Nat.shiftLeft 1 W) 1))

/-- `N'` is the right next number (checked, so nothing about `nxt` has to be proved) -/
def okstep (B W m N N' : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add N' (Nat.add (Nat.shiftLeft N (B*(2*m+3))) (Nat.shiftLeft N (B*(3*m+5)))))
      (Nat.sub (Nat.shiftLeft 1 W) 1))
    (Nat.land (Nat.add (Nat.add N (Nat.shiftLeft N (B*(m+2)))) (Nat.shiftLeft N' (B*(m+3))))
      (Nat.sub (Nat.shiftLeft 1 W) 1))

/-- `N` is the value of `P m` modulo `β^L`, and the first `L` coefficients are at most `h` -/
def Inv (B L h m N : ℕ) : Prop :=
  ((2 ^ B : ℕ) : ℤ) ^ L ∣ (P m).eval ((2 ^ B : ℕ) : ℤ) - N ∧ ∀ k < L, |(P m).coeff k| ≤ h

lemma okstep_spec {B L h m N N' : ℕ} (hI : Inv B L h m N)
    (H : okstep B (B * L) m N N' = true) :
    ((2 ^ B : ℕ) : ℤ) ^ L ∣ (P (m + 1)).eval ((2 ^ B : ℕ) : ℤ) - N' := by
  have H := Nat.eq_of_beq_eq_true H
  rw [land_mask, land_mask] at H
  have sl : ∀ M e, Nat.shiftLeft M (B * e) = M * (2 ^ B) ^ e := fun M e => by
    rw [← pow_mul]; exact Nat.shiftLeft_eq _ _
  simp only [sl] at H
  rw [pow_mul] at H
  set β : ℕ := 2 ^ B with hβ
  have H2 : ((β : ℤ)) ^ L ∣ ((N : ℤ) + N * β ^ (m + 2) + N' * β ^ (m + 3)) -
      (N' + (N * β ^ (2 * m + 3) + N * β ^ (3 * m + 5))) := by
    have := (Nat.modEq_iff_dvd (n := β ^ L)).1 H
    exact_mod_cast this
  have hP := congrArg (eval (β : ℤ)) (P_succ m)
  simp only [eval_mul, eval_sub, eval_add, eval_one, eval_pow, eval_X] at hP
  have h1 : (β : ℤ) ^ L ∣ ((P (m + 1)).eval (β : ℤ) - N') * (1 - (β : ℤ) ^ (m + 3)) := by
    have h2 := (hI.1.mul_right ((1 + (β : ℤ) ^ (m + 2)) * (1 - (β : ℤ) ^ (2 * m + 3)))).add H2
    convert h2 using 1
    rw [sub_mul, hP]; ring
  refine IsCoprime.dvd_of_dvd_mul_right ?_ h1
  apply IsCoprime.pow_left
  exact ⟨(β : ℤ) ^ (m + 2), 1, by ring⟩

/-- `c` steps of the walk in `n`, from `m`, without testing log-concavity -/
def walk (B L t : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | c+1, m, N => (fun N' => okstep B (B*L) m N N' &&
      (small B t L N' && walk B L t c (m+1) N')) (nxt B (B*L) m N)

/-- the number after `c` steps -/
def iter (B L : Nat) : Nat → Nat → Nat → Nat
  | 0, _, N => N
  | c+1, m, N => iter B L c (m+1) (nxt B (B*L) m N)

/-- same as `walk`, but also tests log-concavity from `k = 72` on -/
def walkC (B L h0 f d : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | c+1, m, N => (fun N' => okstep B (B*L) m N N' &&
      (checkN B h0 f d N' && walkC B L h0 f d c (m+1) N')) (nxt B (B*L) m N)

/-- everything known at stage `m` -/
def St (B L h0 m N : ℕ) : Prop :=
  ((2 ^ B : ℕ) : ℤ) ^ L ∣ (P m).eval ((2 ^ B : ℕ) : ℤ) - N ∧ ∀ k < L, (P m).coeff k = D B N k ∧ D B N k ≤ h0

lemma St.step {B L h0 h m N N' : ℕ} (hS : St B L h0 m N) (h1 : 2 * h < 2 ^ B)
    (h2 : 4 * h0 * (L / (m + 3) + 1) ≤ h) (hok : okstep B (B * L) m N N' = true)
    (hd : ∀ k < L, D B N' k ≤ h0) : St B L h0 (m + 1) N' := by
  have hA : ∀ k < L, |(P m).coeff k| ≤ h0 := fun k hk => by
    obtain ⟨e, b⟩ := hS.2 k hk
    rw [e, abs_of_nonneg (by positivity)]; exact_mod_cast b
  have h0h : h0 ≤ h := le_trans (by nlinarith [Nat.zero_le (h0 * (L / (m + 3)))]) h2
  have hv := okstep_spec ⟨hS.1, fun k hk => hA k hk⟩ hok
  refine ⟨hv, fun k hk => ⟨digits_eq h1 L _ N' hv (fun k hk => ?_) (fun k hk => (hd k hk).trans h0h) k hk,
    hd k hk⟩⟩
  refine (bound_step hA k hk).trans ?_
  have : k / (m + 3) ≤ L / (m + 3) := Nat.div_le_div_right hk.le
  exact_mod_cast (Nat.mul_le_mul_left _ (by omega)).trans h2

lemma walk_spec {B L t h : ℕ} (hB : 0 < B) (ht : t ≤ B) (h1 : 2 * h < 2 ^ B) :
    ∀ c m N, 4 * 2 ^ (B - t) * (L / (m + 3) + 1) ≤ h →
    St B L (2 ^ (B - t)) m N → walk B L t c m N = true → St B L (2 ^ (B - t)) (m + c) (iter B L c m N) := by
  intro c
  induction c with
  | zero => intro m N _ hS _; exact hS
  | succ c ih =>
    intro m N h2 hS H
    simp only [walk, Bool.and_eq_true] at H
    have h3 : L / (m + 1 + 3) ≤ L / (m + 3) := Nat.div_le_div_left (by omega) (by omega)
    have := ih (m + 1) _ ((Nat.mul_le_mul_left _ (by omega)).trans h2)
      (hS.step h1 h2 H.1 (small_spec hB ht H.2.1)) H.2.2
    rwa [show m + (c + 1) = m + 1 + c by omega]

/-- log-concavity and positivity for the first coefficients -/
def GoodLow (L m : ℕ) : Prop :=
  ∀ k, 72 ≤ k → k + 1 < L → a m (k - 1) * a m (k + 1) < a m k ^ 2 ∧ 0 < a m k

lemma checkN_low {B h f d N L : ℕ} (H : checkN B h f d N = true) (hL : L ≤ f * 2 ^ d + 73) :
    (∀ k < L, D B N k ≤ h) ∧
    ∀ k, 72 ≤ k → k + 1 < L → D B N (k - 1) * D B N (k + 1) < D B N k ^ 2 := by
  simp only [checkN, Bool.and_eq_true] at H
  have h1 := low_spec _ _ H.1
  have h2 := chk_spec _ _ H.2
  rw [shr] at h2
  simp only [D_div] at h2
  constructor
  · intro k hk
    by_cases hc : k < 73
    · exact h1 k hc
    · have := (h2 (k - 73) (by omega)).2
      rwa [show k - 73 + 2 + 71 = k by omega] at this
  · intro k hk hkL
    have := (h2 (k - 72) (by omega)).1
    rwa [show k - 72 + 71 = k - 1 by omega, show k - 72 + 2 + 71 = k + 1 by omega,
      show k - 72 + 1 + 71 = k by omega] at this

lemma walkC_spec {B L h0 h f d : ℕ} (h1 : 2 * h < 2 ^ B) (hL : L ≤ f * 2 ^ d + 73) :
    ∀ c m N, 4 * h0 * (L / (m + 3) + 1) ≤ h →
    St B L h0 m N → walkC B L h0 f d c m N = true →
      St B L h0 (m + c) (iter B L c m N) ∧ ∀ m', m < m' → m' ≤ m + c → GoodLow L m' := by
  intro c
  induction c with
  | zero => intro m N _ hS _; exact ⟨hS, fun m' _ _ => by omega⟩
  | succ c ih =>
    intro m N h2 hS H
    simp only [walkC, Bool.and_eq_true] at H
    have h3 : L / (m + 1 + 3) ≤ L / (m + 3) := Nat.div_le_div_left (by omega) (by omega)
    obtain ⟨c1, c2⟩ := checkN_low H.2.1 hL
    have hS' := hS.step h1 h2 H.1 c1
    have := ih (m + 1) _ ((Nat.mul_le_mul_left _ (by omega)).trans h2) hS' H.2.2
    refine ⟨by rw [show m + (c + 1) = m + 1 + c by omega]; exact this.1, fun m' h4 h5 => ?_⟩
    by_cases hc : m' = m + 1
    · subst hc
      intro k hk hkL
      have := c2 k hk hkL
      rw [a, a, a, (hS'.2 (k - 1) (by omega)).1, (hS'.2 (k + 1) hkL).1, (hS'.2 k (by omega)).1]
      refine ⟨by exact_mod_cast this, ?_⟩
      have : 0 < D B (nxt B (B * L) m N) k := by
        rcases Nat.eq_zero_or_pos (D B (nxt B (B * L) m N) k) with h | h
        · rw [h] at this; simp at this
        · exact h
      exact_mod_cast this
    · exact this.2 m' (by omega) (by omega)

lemma St_zero {B L h0 : ℕ} (h : 1 ≤ h0) (hB : B ≠ 0) (hP : P 0 = 1) : St B L h0 0 1 := by
  have hd : ∀ k, D B 1 k = if k = 0 then 1 else 0 := by
    intro k
    have h2 : 1 < 2 ^ B := Nat.one_lt_two_pow hB
    split_ifs with hk
    · subst hk; rw [D_zero, Nat.mod_eq_of_lt h2]
    · rw [D, Nat.div_eq_of_lt (Nat.one_lt_pow hk h2), Nat.zero_mod]
  refine ⟨by simp [hP], fun k _ => ?_⟩
  rw [hP, hd, coeff_one]
  constructor
  · split_ifs <;> simp
  · split_ifs <;> omega

lemma P_zero : P 0 = 1 := by
  have := P_mul 0
  simpa [F] using this

end QCat
