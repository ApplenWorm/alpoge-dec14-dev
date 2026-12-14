module
public import P.M01468
public import P.M78302

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial TensorProduct
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

namespace w883088

theorem w116598 {E A L n : Type} [Field E] [CommRing A] [CommRing L] [Algebra E A] [Algebra E L]
    (ξ : n → A) (x : n → L) (h : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0) :
    ∃ φ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range →ₐ[E] L,
      ∀ l, φ ⟨ξ l, X l, aeval_X ξ l⟩ = x l := by
  let f := (aeval ξ : MvPolynomial n E →ₐ[E] A).rangeRestrict
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have w441061 : ∀ q ∈ RingHom.ker f, (aeval x : MvPolynomial n E →ₐ[E] L) q = 0 := fun q hq =>
    h q (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hq))
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval x) w441061).comp (Ideal.quotientKerAlgEquivOfSurjective hf).symm.toAlgHom,
    fun l => ?_⟩
  have e : (⟨ξ l, X l, aeval_X ξ l⟩ : (aeval ξ : MvPolynomial n E →ₐ[E] A).range) = f (X l) :=
    Subtype.ext (by simp [f])
  have e2 : (Ideal.quotientKerAlgEquivOfSurjective hf).symm (f (X l)) = Ideal.Quotient.mk _ (X l) := by
    rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [AlgHom.comp_apply, e]
  erw [e2]
  rw [Ideal.Quotient.liftₐ_apply]
  erw [Ideal.Quotient.lift_mk]
  simp

theorem w384627 (k E K K' : Type) [Field k] [Field E] [IsAlgClosed E] [Field K] [Field K']
    [Algebra k E] [Algebra E K] [Algebra E K'] :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂), Function.Injective (Algebra.TensorProduct.productMap i i') := by
  haveI := w650454 (E := E) (A := K) (B := K')
  letI : Algebra k (FractionRing (K ⊗[E] K')) :=
    ((algebraMap E (FractionRing (K ⊗[E] K'))).comp (algebraMap k E)).toAlgebra
  refine ⟨FractionRing (K ⊗[E] K'), inferInstance, this, inferInstance, .of_algebraMap_eq fun _ => rfl,
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K'),
    (IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K'), ?_⟩
  have : Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K'))).comp
      (Algebra.TensorProduct.includeLeft : K →ₐ[E] K ⊗[E] K')) ((IsScalarTower.toAlgHom E _ _).comp (Algebra.TensorProduct.includeRight : K' →ₐ[E] K ⊗[E] K')) =
      IsScalarTower.toAlgHom E (K ⊗[E] K') (FractionRing (K ⊗[E] K')) := by
    apply Algebra.TensorProduct.ext' fun a b => ?_
    simp [← map_mul]
  rw [this]
  exact IsFractionRing.injective _ _

end w883088

namespace w473788.w606158
variable {E K K' K₂ L : Type} [Field E] [Field K] [Field K'] [Field K₂] [Field L] [Algebra k E] [Algebra k K]
  [Algebra k K'] [Algebra k K₂] [Algebra k L] [Algebra E K] [Algebra E K'] [Algebra E K₂] [Algebra E L]
  [IsScalarTower k E K] [IsScalarTower k E K'] [IsScalarTower k E K₂] [IsScalarTower k E L]

theorem w897823 (G : ω.w606158) (hρ : v178736 ρ) (i : K →ₐ[E] K₂) (i' : K' →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : G.v294081 K} {P' : G.v294081 K'}
    {p p' : G.v294081 L} (hp : P.w440010 E p) (hp' : P'.w440010 E p') :
    (G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) P').w440010 E (p - p') := by
  obtain ⟨b, ξ, x, w704338, hpx, -, -, hs⟩ := hp.w196662 hρ
  obtain ⟨b', w005195, x', w966634, w031730, -, -, hs'⟩ := hp'.w196662 hρ
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := E) ξ x hs
  obtain ⟨φ', hφ'⟩ := w883088.w116598 (E := E) w005195 x' hs'
  let A := (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K).range
  let A' := (aeval w005195 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K').range
  let iR : A ⊗[E] A' →ₐ[E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have w911876 : Function.Injective iR := by
    have : iR = (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
      Algebra.TensorProduct.ext' fun a b => by simp [iR]
    rw [this]
    exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
      Subtype.val_injective Subtype.val_injective)
  let w787475 : A ⊗[E] A' →ₐ[E] L := Algebra.TensorProduct.productMap φ φ'
  let z : Fin (r + 1) → A ⊗[E] A' := fun l => (⟨ξ l, X l, aeval_X ξ l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (r + 1) → A ⊗[E] A' := fun l => (1 : A) ⊗ₜ (⟨w005195 l, X l, aeval_X w005195 l⟩ : A')
  have e1 : (fun l => iR.restrictScalars k (z l)) = fun l => i.restrictScalars k (ξ l) := by
    funext l; simp [iR, z]
  have e2 : (fun l => iR.restrictScalars k (z' l)) = fun l => i'.restrictScalars k (w005195 l) := by
    funext l; simp [iR, z']
  have w694113 : (fun l => w787475.restrictScalars k (z l)) = x := by funext l; simp [w787475, z, hφ]
  have w033666 : (fun l => w787475.restrictScalars k (z' l)) = x' := by funext l; simp [w787475, z', hφ']
  have hQ := G.w508735 hρ (i.restrictScalars k) w704338
  have hQ' := G.w508735 hρ (i'.restrictScalars k) w966634
  rw [← e1] at hQ
  rw [← e2] at hQ'
  rw [← w694113] at hpx
  rw [← w033666] at w031730
  obtain ⟨w, hw1, w503105⟩ := G.w518514 (iR.restrictScalars k) w911876 (w787475.restrictScalars k) z z' hQ hQ' hpx w031730
  exact v294081.w068481 iR w911876 w787475 w hw1 w503105

end w473788.w606158
end w387988.w430892
