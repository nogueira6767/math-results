import Mathlib

/-!
# F1: Euler characteristic bounds for bounded complexes of finite-dimensional spaces

A bounded cochain complex `X 0 → X 1 → X 2 → ...` of finite-dimensional `K`-vector spaces,
with `X k = 0` for `k ≥ len`. Its cohomology `H k = ker d_k / im d_{k-1}` is defined as an actual
quotient module. We prove `χ = Σ (-1)^k dim H^k` and `|χ| ≤ Σ dim H^k`, and the weighted
version for a finite family of complexes (the abstract core F1).
-/

open Module Finset

universe u v

namespace TRC

/-- A bounded cochain complex of finite-dimensional vector spaces, concentrated in degrees
`0, ..., len - 1`. -/
structure BCC (K : Type u) [Field K] where
  X : ℕ → Type v
  [acg : ∀ k, AddCommGroup (X k)]
  [mod : ∀ k, Module K (X k)]
  [fd : ∀ k, FiniteDimensional K (X k)]
  d : ∀ k, X k →ₗ[K] X (k + 1)
  d_comp_d : ∀ k, (d (k + 1)).comp (d k) = 0
  len : ℕ
  vanish : ∀ k, len ≤ k → finrank K (X k) = 0

attribute [instance] BCC.acg BCC.mod BCC.fd

namespace BCC

variable {K : Type u} [Field K] (C : BCC.{u, v} K)

/-- Coboundaries in degree `k`: `0` in degree `0`, `im d_{k-1}` otherwise. -/
def bdry : ∀ k, Submodule K (C.X k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (C.d k)

theorem bdry_le_ker : ∀ k, C.bdry k ≤ LinearMap.ker (C.d k)
  | 0 => bot_le
  | k + 1 => by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have := LinearMap.congr_fun (C.d_comp_d k) x
      simpa using this

/-- The `k`-th cohomology `ker d_k / im d_{k-1}`, as a quotient module. -/
abbrev H (k : ℕ) : Type v :=
  LinearMap.ker (C.d k) ⧸ (C.bdry k).comap (LinearMap.ker (C.d k)).subtype

theorem finrank_H_add (k : ℕ) :
    finrank K (C.H k) + finrank K (C.bdry k) = finrank K (LinearMap.ker (C.d k)) := by
  rw [← Submodule.finrank_quotient_add_finrank ((C.bdry k).comap (LinearMap.ker (C.d k)).subtype)]
  congr 1
  exact (Submodule.comapSubtypeEquivOfLe (C.bdry_le_ker k)).finrank_eq.symm

/-- Cohomology vanishes above the top degree, so `totalH` below is the whole cohomology. -/
theorem finrank_H_eq_zero (k : ℕ) (hk : C.len ≤ k) : finrank K (C.H k) = 0 := by
  have h1 := C.finrank_H_add k
  have h2 := Submodule.finrank_le (LinearMap.ker (C.d k))
  rw [C.vanish k hk] at h2
  omega

/-- Euler characteristic. -/
noncomputable def euler : ℤ := ∑ k ∈ range C.len, (-1) ^ k * (finrank K (C.X k) : ℤ)

/-- Total dimension of the cohomology. -/
noncomputable def totalH : ℕ := ∑ k ∈ range C.len, finrank K (C.H k)

/-- Telescoping identity behind `χ = Σ (-1)^k dim H^k`. -/
theorem partial_sum (m : ℕ) :
    ∑ k ∈ range m, (-1) ^ k * ((finrank K (C.X k) : ℤ) - finrank K (C.H k)) =
      -(-1) ^ m * (finrank K (C.bdry m) : ℤ) := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, neg_mul, one_mul]
    show (0 : ℤ) = -((finrank K (⊥ : Submodule K (C.X 0)) : ℕ) : ℤ)
    rw [finrank_bot K (C.X 0)]; simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hrn := LinearMap.finrank_range_add_finrank_ker (C.d m)
    have hH := C.finrank_H_add m
    have hb : C.bdry (m + 1) = LinearMap.range (C.d m) := rfl
    rw [hb]
    have e1 : (finrank K (C.X m) : ℤ) =
        finrank K (LinearMap.range (C.d m)) + finrank K (LinearMap.ker (C.d m)) := by
      exact_mod_cast hrn.symm
    have e2 : (finrank K (C.H m) : ℤ) =
        finrank K (LinearMap.ker (C.d m)) - finrank K (C.bdry m) := by
      have : (finrank K (C.H m) : ℤ) + finrank K (C.bdry m) =
          finrank K (LinearMap.ker (C.d m)) := by exact_mod_cast hH
      linarith
    rw [e1, e2, pow_succ]
    ring

/-- **Euler-Poincare**: `χ(C) = Σ (-1)^k dim H^k(C)`. -/
theorem euler_eq_sum_H :
    C.euler = ∑ k ∈ range C.len, (-1) ^ k * (finrank K (C.H k) : ℤ) := by
  have h := C.partial_sum C.len
  have hb : finrank K (C.bdry C.len) = 0 := by
    have := Submodule.finrank_le (C.bdry C.len)
    rw [C.vanish C.len le_rfl] at this
    omega
  rw [hb, Nat.cast_zero, mul_zero] at h
  unfold euler
  have : ∑ k ∈ range C.len, (-1) ^ k * ((finrank K (C.X k) : ℤ) - finrank K (C.H k)) =
      ∑ k ∈ range C.len, (-1) ^ k * (finrank K (C.X k) : ℤ) -
        ∑ k ∈ range C.len, (-1) ^ k * (finrank K (C.H k) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

/-- `|χ(C)| ≤ dim H(C)`. -/
theorem abs_euler_le : |C.euler| ≤ (C.totalH : ℤ) := by
  rw [euler_eq_sum_H, totalH, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]

end BCC

/-- **F1 (abstract core).** For a finite family of bounded complexes `C i` carrying weights
`w i`, and `ζ ∈ ℂ` with `‖ζ‖ = 1`:
`‖Σ_i ζ^(w i) χ(C i)‖ ≤ Σ_i |χ(C i)| ≤ Σ_i dim H(C i)`. -/
theorem F1 {K : Type u} [Field K] {ι : Type*} (s : Finset ι) (C : ι → BCC.{u, v} K)
    (w : ι → ℕ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖∑ i ∈ s, ζ ^ (w i) * ((C i).euler : ℂ)‖ ≤ ∑ i ∈ s, (|(C i).euler| : ℝ) ∧
      ∑ i ∈ s, (|(C i).euler| : ℝ) ≤ ∑ i ∈ s, ((C i).totalH : ℝ) := by
  constructor
  · refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, norm_pow, hζ, one_pow, one_mul, Complex.norm_intCast]
  · refine Finset.sum_le_sum fun i _ => ?_
    exact_mod_cast (C i).abs_euler_le

end TRC

/-! ## Direct sums: `dim H(⊕ C_w) = Σ dim H(C_w)` -/

namespace TRC

section Pi

variable {K : Type u} [Field K]

theorem finrank_submodule_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (p : ∀ i, Submodule K (M i)) :
    finrank K (Submodule.pi Set.univ p) = ∑ i, finrank K (p i) := by
  have h1 := Submodule.finrank_quotient_add_finrank (Submodule.pi Set.univ p)
  rw [(Submodule.quotientPi p).finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    at h1
  have h2 : ∀ i, finrank K (M i ⧸ p i) + finrank K (p i) = finrank K (M i) := fun i =>
    Submodule.finrank_quotient_add_finrank (p i)
  have h3 : ∑ i, finrank K (M i ⧸ p i) + ∑ i, finrank K (p i) = ∑ i, finrank K (M i) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h2 i
  omega

theorem ker_piMap {ι : Type*} {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] (f : ∀ i, M i →ₗ[K] N i) :
    LinearMap.ker (LinearMap.piMap f) = Submodule.pi Set.univ fun i => LinearMap.ker (f i) := by
  ext x
  simp [funext_iff]

theorem range_piMap {ι : Type*} {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] (f : ∀ i, M i →ₗ[K] N i) :
    LinearMap.range (LinearMap.piMap f) = Submodule.pi Set.univ fun i => LinearMap.range (f i) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- The direct sum (finite product) of a finite family of bounded complexes. -/
noncomputable def BCC.pi {ι : Type v} [Fintype ι] (C : ι → BCC.{u, v} K) : BCC.{u, v} K where
  X k := ∀ i, (C i).X k
  d k := LinearMap.piMap fun i => (C i).d k
  d_comp_d k := by
    ext x i
    simpa using LinearMap.congr_fun ((C i).d_comp_d k) (x i)
  len := Finset.univ.sup fun i => (C i).len
  vanish k hk := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_eq_zero fun i _ => (C i).vanish k ?_
    exact le_trans (Finset.le_sup (f := fun i => (C i).len) (Finset.mem_univ i)) hk

theorem BCC.sum_range_finrank_H (C : BCC.{u, v} K) (m : ℕ) (hm : C.len ≤ m) :
    ∑ k ∈ range m, finrank K (C.H k) = C.totalH := by
  unfold BCC.totalH
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 hm) fun k _ hk => ?_
  exact C.finrank_H_eq_zero k (by simpa using hk)

theorem BCC.finrank_bdry_pi {ι : Type v} [Fintype ι] [DecidableEq ι] (C : ι → BCC.{u, v} K) :
    ∀ k, finrank K ((BCC.pi C).bdry k) = ∑ i, finrank K ((C i).bdry k)
  | 0 => by
      show finrank K (⊥ : Submodule K ((BCC.pi C).X 0)) = ∑ i, finrank K (⊥ : Submodule K ((C i).X 0))
      simp only [finrank_bot, Finset.sum_const_zero]
  | k + 1 => by
      show finrank K (LinearMap.range (LinearMap.piMap fun i => (C i).d k)) =
        ∑ i, finrank K (LinearMap.range ((C i).d k))
      rw [range_piMap, finrank_submodule_pi]

theorem BCC.finrank_H_pi {ι : Type v} [Fintype ι] [DecidableEq ι] (C : ι → BCC.{u, v} K)
    (k : ℕ) : finrank K ((BCC.pi C).H k) = ∑ i, finrank K ((C i).H k) := by
  have h1 := (BCC.pi C).finrank_H_add k
  have h2 : finrank K (LinearMap.ker ((BCC.pi C).d k)) =
      ∑ i, finrank K (LinearMap.ker ((C i).d k)) := by
    show finrank K (LinearMap.ker (LinearMap.piMap fun i => (C i).d k)) = _
    rw [ker_piMap, finrank_submodule_pi]
  have h3 : ∑ i, finrank K (LinearMap.ker ((C i).d k)) =
      ∑ i, finrank K ((C i).H k) + ∑ i, finrank K ((C i).bdry k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => ((C i).finrank_H_add k).symm
  rw [BCC.finrank_bdry_pi C k] at h1
  omega

/-- `dim H(⊕_i C_i) = Σ_i dim H(C_i)`. -/
theorem BCC.totalH_pi {ι : Type v} [Fintype ι] [DecidableEq ι] (C : ι → BCC.{u, v} K) :
    (BCC.pi C).totalH = ∑ i, (C i).totalH := by
  unfold BCC.totalH
  simp_rw [BCC.finrank_H_pi C]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (C i).sum_range_finrank_H _ (Finset.le_sup (f := fun i => (C i).len) (Finset.mem_univ i))

/-- **F1, full form.** Let `C = ⊕_{i} C_i` be a finite direct sum of bounded complexes of
finite-dimensional spaces, the summand `C_i` carrying weight `w i`. For `‖ζ‖ = 1`:
`‖Σ_i ζ^(w i) χ(C_i)‖ ≤ Σ_i |χ(C_i)| ≤ Σ_i dim H(C_i) = dim H(C)`. -/
theorem F1_full {ι : Type v} [Fintype ι] [DecidableEq ι] (C : ι → BCC.{u, v} K) (w : ι → ℕ)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    ‖∑ i, ζ ^ (w i) * ((C i).euler : ℂ)‖ ≤ ∑ i, (|(C i).euler| : ℝ) ∧
      ∑ i, (|(C i).euler| : ℝ) ≤ ∑ i, ((C i).totalH : ℝ) ∧
      ∑ i, ((C i).totalH : ℝ) = ((BCC.pi C).totalH : ℝ) := by
  obtain ⟨h1, h2⟩ := F1 Finset.univ C w ζ hζ
  refine ⟨h1, h2, ?_⟩
  rw [BCC.totalH_pi, Nat.cast_sum]

end Pi

end TRC
