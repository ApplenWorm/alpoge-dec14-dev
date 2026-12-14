import P.M39767
noncomputable section
namespace w439130.w618655.w529554
open MvPolynomial w902588

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : w877358 ℂ K, P.v494659 1 u ∧ P.v494659 1 v

theorem w956036 {Γ : w289150} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : w431947 Γ W a)
    (f : ∀ π, V π → W π) : w431947 Γ V fun π x v => a π x (f π v) :=
  w431947.intro fun _ ρ j => h.v601682 ρ fun π => f _ (j π)

theorem w515006 (dl : w081967) (w344057 : w285275) (rel : v425403) (kl : w123192) {Γ : w289150}
    {C : ∀ π, Γ.X π → w523303} {u v : ∀ π x, (C π x).K} (hc : w628217 Γ C) (hu : w490344 Γ C u)
    (w573381 : w490344 Γ C v) : v282432 Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨w012213, w336744, w152904⟩ := hu.1
  obtain ⟨ev, w709974, w000881⟩ := w573381.1
  have w757562 : w733139 fun π => w012213 π + ev π + 1 := (w336744.add w709974).add (.const 1)
  refine v282432.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (w455305 (w012213 π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := w152904 π x; omega) (by have := w000881 π x; omega)).1
  refine dl.w416830 fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.w455305 (hc.pull ρ) (w757562.comp ρ.w050328) (hu.pull ρ) (w573381.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact w344057.eq (ha.v601682 (Hom.v419109 Γ') fun _ => ((0, 0) : ℕ × ℕ)) w344057.zero

end w439130.w618655.w529554
