module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial

namespace w955944

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def w294856 (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem w645532 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (w294856 T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [w294856, AlgHom.map_det]
  rfl

theorem w459268 {F : Type} [Field F] (v a : ι → F) (w573381 : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [w573381 _ (Subtype.prop _)]

theorem w971678 {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (w294856 T ρ) ≠ 0 := by
  rw [w645532]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h w557112
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have w674706 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have w573381 := h v w674706 fun i hi => by
      rw [w459268 T v _ w674706]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun w573381 l.1
    simpa [v, l.2] using this
  · intro w557112 v w674706 w573381
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := w573381 i.1 i.2
      rw [w459268 T v _ w674706] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero w557112 hu
    funext l
    by_cases hl : l ∈ T
    · exact w674706 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end w955944

open w955944 in
theorem w615318 : w955944 := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (w971678 T ρ w).mpr fun h => ?_⟩
  exact (w971678 T ρ x).mp hx.2 (hwx _ h)

end w439130.V.w618655.Field
