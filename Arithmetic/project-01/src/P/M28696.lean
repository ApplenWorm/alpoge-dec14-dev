import P.M96865
import P.M42386

noncomputable section
namespace w439130.v262029.v819083.w891367
open MvPolynomial w439130.V w439130.V.v817492

namespace w773325

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem w467988 (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.w481404 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.w481404 c t ϑ (π ∘ w) l := by
  rw [w382503.w059715, w382503.w059715 (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, w382503.w182513, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem w510982 (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.w679957 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.w679957 ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.v724479 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.v724479 c t ϑ l) :=
    funext fun l => w382503.w561848 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.v724479 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.v724479 c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.w481404 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.w481404 c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [w467988, hw]
  rw [hA, w382503.w561848, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end w773325

theorem w448600 : w773325 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => w773325.w467988 𝒮 π c t ϑ w l, fun w h => w773325.w510982 𝒮 π ρ w h⟩

end w439130.v262029.v819083.w891367
