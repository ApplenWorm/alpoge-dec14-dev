import P.M35703
import P.M41668

noncomputable section
namespace w439130.w056610.w325143
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem w381704 {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    v861911.w913095 (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * v861911.w913095 f := by
  have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
  let e : (Σ i, (map (algebraMap k F) (f i)).support) ≃ Σ i, (f i).support :=
    Equiv.sigmaCongrRight fun i =>
      Equiv.subtypeEquivRight fun m => by rw [support_map_of_injective _ hinj]
  have h : (fun p : Σ i, (map (algebraMap k F) (f i)).support =>
      (map (algebraMap k F) (f p.1)).coeff p.2) =
      (fun p : Σ i, (f i).support => algebraMap k F ((f p.1).coeff p.2)) ∘ e := by
    ext ⟨i, m⟩
    simp only [Function.comp_apply, coeff_map]
    rfl
  rw [v861911.w913095, v861911.w913095, h, Height.logHeight_comp_equiv, w469177]

end w439130.w056610.w325143
