module
public import P.M22421
import P.M25966
import P.M53852
import P.M97793

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem w428505 {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem w797186 {G : Type} [AddCommGroup G] {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ G) (he : Function.Injective e) (φ : G →+ G)
    (M J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : ∀ v, φ (e v) = e (M *ᵥ v)) (s : ℤˣ)
    (hs : ∀ a b, φ (e a) = e b → φ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)) :
    M * Jᵀ = ((s : ℤ) : ZMod p) • (Jᵀ * M) := by
  have key : ∀ a, (M * Jᵀ) *ᵥ a = (((s : ℤ) : ZMod p) • (Jᵀ * M)) *ᵥ a := by
    intro a
    have h1 := hs a (M *ᵥ a) (hM a)
    rw [hM, ← map_zsmul] at h1
    have h2 := he h1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, h2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Int.cast_smul_eq_zsmul]
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa only [Matrix.toLin'_apply] using key a)

private theorem v629571 {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem w761427 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : w158996 W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (w264725 : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → w709496 k p v τ = w365341 k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), w903213 J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ w317549 σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, w524395⟩, ⟨w592256, w557112⟩, w997474⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : w316265 W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have w827762 : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := w428505 W f
  obtain ⟨P, w331359, hP⟩ := w451294 p (φ.comp e₀) e (hφ.comp he₀) he w264725
  have w577635 : IsUnit P.det := isUnit_iff_ne_zero.mpr w331359
  have w654338 : IsUnit P := P.isUnit_iff_isUnit_det.mpr w577635
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ w577635]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P w577635, Matrix.one_mul, Matrix.trace_transpose, w592256]
  · rw [Matrix.det_conj w654338, Matrix.det_transpose]
    exact w557112
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := w254233 σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (w465311 W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    w451294 p ((w465311 W g).comp e₀) e₀ (hgi.comp he₀) he₀ w524395
  obtain ⟨s, hs⟩ := w997474 g
  have w354958 := w797186 e₀ he₀ (w465311 W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj w654338]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P w577635, Matrix.one_mulVec]⟩
    have w970961 : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ w577635, Matrix.mulVec_mulVec]
    rw [w970961]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, w936095, map_zero]
    have w573381 : P *ᵥ w ≠ 0 := fun h => hw (v629571 w331359 h)
    have w231849 : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (v629571 hMdet (v629571 w331359 h))
    rw [hτ k _ w573381, hτ k _ w231849, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, w827762,
      w827762]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (w428505 W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (w200130 (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have w911673 : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, w911673, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, w354958, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, w354958, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end w387988.v622112
