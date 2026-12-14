module

public import P.M59447
import P.M30734
import P.M94378

@[expose] public section

noncomputable section
namespace w920300.w541013.w346616.w205903
open w357961 w357961.w080701

theorem w719364 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : w369767 Z' := by
  choose g hg using w512847.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact w352282.w879404 w512847 ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end w920300.w541013.w346616.w205903

end
