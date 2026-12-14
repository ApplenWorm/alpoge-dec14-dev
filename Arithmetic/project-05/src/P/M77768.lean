import P.M82585
import P.M04040

noncomputable section

namespace w439130.v861911.v006515

open NumberField Height MvPolynomial Module

namespace w518830

theorem w444529 {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ w111896 q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem w477858 {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem w711346 (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : w111896 q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := w439130.V.v992012.w751256 (F := F)
    (fun μ : w111896 q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => w477858 μ.1
  simpa [map_monomial] using h

end w518830

theorem w177110 : w518830 := by
  intro F _ _ q D x
  have hhom : ∀ μ : w111896 q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (w518830.w444529 μ.2)
  have key := logHeight_eval_le hhom x
  rw [w518830.w711346, Real.log_one, zero_add] at key
  exact key

end w439130.v861911.v006515
