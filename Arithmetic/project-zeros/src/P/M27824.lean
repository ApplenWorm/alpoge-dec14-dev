module

public import P.M08298
public import P.M28627

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w605890

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w025055 {w : w883580.w178017} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt w189535 : ℤ × ℤ} (w167635 : w318935 ν pt) (w575759 : w318935 ν w189535) (t : ℝ≥0) (R : ℕ) (z : Fin k → w889322 w Γ)
    (X : w131897 → Γ) (hX : w369767 X) :
    w225675 ((w482450 hν pt t R z).Y X) = w225675 ((w482450 hν w189535 t R z).Y X) := by
  change w225675 (w358466 hν pt t R z X) = w225675 (w358466 hν w189535 t R z X)
  simp only [w358466]
  rw [w889675, w889675, w584371 hν w167635 w575759 t R z X]

end w920300.w502244.w605890
