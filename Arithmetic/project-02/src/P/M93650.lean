module
public import P.M66245

@[expose] public section

namespace w439130.V.w618655.Field
open Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def v882934 (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma w240264 {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (v882934 T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, v882934, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma w283070 {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) →
      (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (v882934 T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [not_exists, not_and]
  have key := w240264 T ρ x
  exact ⟨fun h v w573381 hM => w573381 (h v ((key v).1 hM).1 ((key v).1 hM).2),
    fun h v h₁ h₂ => by_contra fun w573381 => h v w573381 ((key v).2 ⟨h₁, h₂⟩)⟩

theorem w615318 : w955944 := by
  classical
  intro ι K F _ _ _ T ρ w x hwx hw hx
  refine ⟨hw, (w283070 T ρ w).2 fun h => ?_⟩
  exact (w283070 T ρ x).1 hx.2 (hwx _ h)

end w439130.V.w618655.Field
