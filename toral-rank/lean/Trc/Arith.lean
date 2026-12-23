import Mathlib

/-!
# F2 instance and the small-center arithmetic table
-/

namespace TRC

/-- **F2 instance.** `|(1 - i)^v (1 - i^2)^z| = (√2)^v 2^z`. -/
theorem F2_instance (v z : ℕ) :
    ‖(1 - Complex.I) ^ v * (1 - Complex.I ^ 2) ^ z‖ = Real.sqrt 2 ^ v * 2 ^ z := by
  have h1 : ‖(1 : ℂ) - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    norm_num
  have h2 : (1 : ℂ) - Complex.I ^ 2 = 2 := by
    rw [Complex.I_sq]; norm_num
  rw [norm_mul, norm_pow, norm_pow, h1, h2]
  norm_num

/-- Same, in the form `2^(v/2) * 2^z` with a real exponent. -/
theorem F2_instance_rpow (v z : ℕ) :
    ‖(1 - Complex.I) ^ v * (1 - Complex.I ^ 2) ^ z‖ = (2 : ℝ) ^ ((v : ℝ) / 2) * 2 ^ z := by
  rw [F2_instance, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 2
  ring

/-- **Small-center arithmetic table.** If `1 ≤ r ≤ 4` and `r ≤ C(m, 2)`, then
`2^r ≤ 2 (m + r)`. -/
theorem small_center_table (r m : ℕ) (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hrm : r ≤ m.choose 2) :
    2 ^ r ≤ 2 * (m + r) := by
  rcases lt_or_ge m 8 with hm | hm
  · interval_cases m <;> interval_cases r <;> simp_all [Nat.choose]
  · interval_cases r <;> omega

/-- The table stops at `r = 4`: for `r = 5`, `m = 4` we have `r ≤ C(m,2) = 6` but
`2(m + r) = 18 < 32 = 2^r`. -/
theorem small_center_table_fails_at_five :
    5 ≤ (4 : ℕ).choose 2 ∧ 2 * (4 + 5) < 2 ^ 5 := by decide

end TRC
