module
public import P.M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w966104

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w047857 w920300.Filter

theorem w215328 {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (X₀ : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁))
    (h : w369767 (fun o => (X₀ o, D o))) :
    ∃ B' : w131897 → w231710 (κ := κ) Q, w369767 (fun o => (X₀ o, D o, B' o)) := by
  obtain ⟨E, hE, hind⟩ := w264918 (w231710 (κ := κ) Q) h.1
  have hP : w369767 (v908891 (fun o => (X₀ o, D o)) E) := w250976.mpr ⟨h, hE, hind.symm⟩
  exact ⟨E, w523873 hP (Equiv.prodAssoc _ _ _)⟩

end w920300.Filter.w966104
