module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem w764279 {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (w177084 τ).lattice, α * ω ∈ (w177084 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : w891620 X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have w632446 : α ∈ (w177084 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [w177084, hα]; ring⟩
  have w145499 : α * (τ : ℂ) ∈ (w177084 τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [w177084, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (w177084 τ).ω₁ + b * (w177084 τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [w177084]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ w632446) (Submodule.smul_mem _ _ w145499)
  have w754179 : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have w206190 : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, w754179] at this
    exact_mod_cast this
  rw [hn] at hc
  have w783849 : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have w254759 : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [w783849] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w783849, w254759, w754179, w206190]

end w387988
