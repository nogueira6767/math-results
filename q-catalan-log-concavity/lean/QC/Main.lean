import QC.Final
import QC.Cutoff

/-!
# Conjecture 4.2 of Chen, Wang and Wang on q-Catalan numbers, with the best cut-off

`QCat.IsQCatalan n C` says that the power series `C` with integer coefficients satisfies
`C * ∏_{j=2}^n (1 - X^j) = ∏_{j=2}^n (1 - X^(n+j))`.
This is the usual formula `C_n(q) = ∏_{j=2}^n (1-q^(n+j))/(1-q^j)` for MacMahon's q-Catalan number,
with the denominators cleared. Exactly one `C` satisfies it.
-/

open PowerSeries

namespace QCat

/-- There is exactly one such `C`, so the theorem below is about a definite object. -/
theorem existsUnique_isQCatalan {n : ℕ} (hn : 1 ≤ n) : ∃! C, IsQCatalan n C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨_, (isQCatalan_iff m _).2 rfl, fun C hC => (isQCatalan_iff m C).1 hC⟩

/-- **Main theorem.** Let `c_k` be the coefficients of the q-Catalan number `C_n(q)`.
* If `n ≥ 21`, then `c_{k-1} c_{k+1} < c_k ^ 2` for all `72 ≤ k ≤ n(n-1) - 72`.
* If `n ≥ 72`, then `c_71 ^ 2 < c_70 c_72`, so the range cannot start any earlier. -/
theorem qCatalan_main :
    (∀ n : ℕ, 21 ≤ n → ∀ C : ℤ⟦X⟧, IsQCatalan n C → ∀ k : ℕ, 72 ≤ k → k + 72 ≤ n * (n - 1) →
      coeff (k - 1) C * coeff (k + 1) C < coeff k C ^ 2) ∧
    (∀ n : ℕ, 72 ≤ n → ∀ C : ℤ⟦X⟧, IsQCatalan n C → coeff 71 C ^ 2 < coeff 70 C * coeff 72 C) :=
  ⟨fun _ hn _ hC _ h1 h2 => qCatalan_logConcave hn hC h1 h2, fun _ hn _ hC => QCatalan.cutoff_lower_bound hn hC⟩

end QCat

#print axioms QCat.existsUnique_isQCatalan
#print axioms QCat.qCatalan_main
