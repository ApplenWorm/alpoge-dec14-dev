import P.M68923

noncomputable section

namespace w439130.v861911.w063824

open Height

namespace w707857

theorem w923438 {F τ : Type} [Field F] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F) (l : τ) :
    w544777 Λ z (Fin.cons z y) (fun _ => l) (fun _ => l) = z l := by
  classical
  unfold w544777
  erw [Matrix.det_fin_one]
  by_cases h : z l = 0 <;> simp [h]

end w707857

theorem w475247 : w707857 := by
  intro F τ _ _ _ Λ z y
  unfold w836256
  have hz : z = (fun p : (Fin (0 + 1) → τ) × (Fin (0 + 1) → τ) => w544777 Λ z (Fin.cons z y) p.1 p.2) ∘
      fun l => ((fun _ => l), (fun _ => l)) := by
    funext l
    exact (w707857.w923438 Λ z y l).symm
  conv_lhs => rw [hz]
  exact logHeight_comp_le _ _

end w439130.v861911.w063824
