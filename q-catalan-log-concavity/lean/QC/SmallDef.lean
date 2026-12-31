import QC.Small

namespace QCat
/-- the claim for one `n`, up to the middle -/
def Good (n : ℕ) : Prop :=
  ∀ k, 72 ≤ k → k ≤ n * (n - 1) / 2 → a (n - 1) (k - 1) * a (n - 1) (k + 1) < a (n - 1) k ^ 2

lemma good_of_ck {n : ℕ} (f d : ℕ) (H : ck n f d = true) (h0 : 0 < n) (h1 : n < 513)
    (hf : n * (n - 1) / 2 ≤ f * 2 ^ d + 71) : Good n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := ck_spec (m := m) (by omega) H (by rwa [mul_comm m])
  intro k h2 h3
  exact this k h2 (by rwa [mul_comm m])
end QCat
