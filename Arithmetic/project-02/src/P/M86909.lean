import P.M45104
import P.M09759
import P.M70605

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w569116)
open w742786 (w475692 shift w531101)

private def w247385 {g : ℕ} (C : w569116 ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem w975493 {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : x ≠ x') : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have w441061 : Subalgebra.toSubmodule (AlgHom.equalizer x x') =
      LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have w713276 : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e =>
    h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [w441061, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective w713276)).rank_eq]
  simp

private theorem w523134 (cl : w742786.w325526) (w733344 : w742786.w223670) {g k : ℕ} {C : w569116 ℂ g}
    (hC : C.v225906) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ}
    (h : ∀ j : Fin k, x (w247385 C j) = x' (w247385 C j)) : x = x' := by
  by_contra w713276
  refine w713276 (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := w742786.w722133 cl w733344 hC _ (w975493 w713276) (k := k)
    (by omega) (by omega) y
  have e' : y = y' + ∑ j, a j • w247385 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, w742786.v419449, w247385] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def w092059 {g : ℕ} (C : w569116 ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (w247385 C k) - x' (w247385 C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (w247385 C j) - x' (w247385 C j)) * MvPolynomial.X j

private theorem w773258 {g k : ℕ} {C : w569116 ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (w092059 C k x x') = x (w247385 C k) - x' (w247385 C k) +
      ∑ j : Fin k, (x (w247385 C j) - x' (w247385 C j)) * a j := by
  simp only [w092059, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem w615739 (cl : w742786.w325526) (w733344 : w742786.w223670) {g k : ℕ} {C : w569116 ℂ g}
    (hC : C.v225906) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') :
    w092059 C k x x' ≠ 0 := fun e =>
  h (w523134 cl w733344 hC hk fun j => by
    have h0 := w773258 x x' (0 : Fin k → ℂ)
    have h1 := w773258 x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem w249073 : w878989 := by
  classical
  intro e g k C hC hk
  refine ⟨fun x x' h => w523134 e.w357698 e.w340082 hC hk fun j => h j _ rfl, fun B Z hB w512847 => ?_⟩
  have hfin : (w531101 C.ring B ∪ Z).Finite :=
    (w742786.w558210 e.w340082 e.w474180 e.w670793 (e.w340082.1 g C hC) hB).union w512847
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, w092059 C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    w615739 e.w357698 e.w340082 hC hk (Finset.mem_offDiag.1 hp).2.2,
    fun a φ hQ hφ x hx x' hx' hxx => ?_⟩
  by_contra w713276
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', w713276⟩) ?_
  have e' : φ = w247385 C k + ∑ j, a j • w247385 C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, w742786.v419449, w247385, shift]
      using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at hxx
  simp only [w773258, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination hxx

end w439130.w705092.w494574.w570755
