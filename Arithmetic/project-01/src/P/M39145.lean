module
public import P.M50270
import P.M67321

public section

noncomputable section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 w439130.w611278 TensorProduct

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private def w729411 (y : ι → K) (m : ℕ) : MvPolynomial ι B →ₗ[B] w189907 B y m :=
  LinearMap.codRestrict _ ((aeval y).toLinearMap ∘ₗ homogeneousComponent m) fun G =>
    w771575.2 ⟨_, homogeneousComponent_isHomogeneous m G, rfl⟩

variable (B) (T : Type) [CommRing T] [Algebra B T]

private def w011551 (y : ι → K) (m : ℕ) : MvPolynomial ι T →ₗ[T] T ⊗[B] w189907 B y m :=
  (w729411 y m).baseChange T ∘ₗ (algebraTensorAlgEquiv B T).symm.toLinearMap

variable {B T}

private theorem w845406 (y : ι → K) (m : ℕ) (H : MvPolynomial ι B) :
    w011551 B T y m (map (algebraMap B T) H) = 1 ⊗ₜ w729411 y m H := by
  simp [w011551, algebraTensorAlgEquiv_symm_map]

private theorem w845465 {y : ι → K} (hg : w371276 B y) (m : ℕ)
    {G : MvPolynomial ι T} (hG : G ∈ w688765 B T y) : w011551 B T y m G = 0 := by
  suffices ∀ P, w011551 B T y m (P * G) = 0 by simpa using this 1
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨H, hH, rfl⟩ := hx
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial d t =>
      have h0 : w729411 y m (monomial d 1 * H) = 0 :=
        Subtype.ext (hg _ (by rw [map_mul, RingHom.mem_ker.1 hH, mul_zero]) m)
      rw [show monomial d t * map (algebraMap B T) H =
          t • map (algebraMap B T) (monomial d 1 * H) by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one],
        map_smul, w845406, h0, tmul_zero, smul_zero]
    | add P Q hP hQ => rw [add_mul, map_add, hP, hQ, add_zero]
  | zero => simp
  | add x z _ _ hx hz => exact fun P => by rw [mul_add, map_add, hx, hz, add_zero]
  | smul a x _ hx => exact fun P => by rw [smul_eq_mul, ← mul_assoc]; exact hx _

private theorem w356143 (y : ι → K) (m : ℕ) (z : T ⊗[B] w189907 B y m) :
    ∃ G : MvPolynomial ι T, G.IsHomogeneous m ∧ w011551 B T y m G = z := by
  induction z using TensorProduct.inductionOn with
  | tmul t s =>
    obtain ⟨H, hH, hs⟩ := w771575.1 s.2
    refine ⟨t • map (algebraMap B T) H, ?_, ?_⟩
    · rw [smul_eq_C_mul]
      exact (hH.map _).C_mul t
    · rw [map_smul, w845406, smul_tmul', smul_eq_mul, mul_one]
      congr 1
      exact Subtype.ext (by simp [w729411, homogeneousComponent_eq_self hH, hs])
  | add z w hz hw =>
    obtain ⟨G, hG, rfl⟩ := hz
    obtain ⟨H, hH, rfl⟩ := hw
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩

private theorem w632819 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ)
    (G : MvPolynomial ι T) : (w342159 B y o m).baseChange T (w011551 B T y m G) =
      aeval (fun a => (w270602 B T hy o a : T ⊗[B] w208618 B y))
        (homogeneousComponent m G) := by
  obtain ⟨x, rfl⟩ := (algebraTensorAlgEquiv (σ := ι) B T).surjective G
  induction x using TensorProduct.inductionOn with
  | tmul t H =>
    have hc : homogeneousComponent m (map (algebraMap B T) H) =
        map (algebraMap B T) (homogeneousComponent m H) := by
      ext d
      simp only [coeff_homogeneousComponent, coeff_map]
      split_ifs <;> simp
    have w573381 : aeval (R := B) (fun a => (w475831 B hy o a : w208618 B y))
        (homogeneousComponent m H) = w342159 B y o m (w729411 y m H) := by
      refine Subtype.ext ?_
      have h := comp_aeval_apply (R := B) (f := fun a => (w475831 B hy o a : w208618 B y))
        (w208618 B y).val (homogeneousComponent m H)
      simp only [Subalgebra.coe_val] at h
      rw [h]
      simp only [w342159, w729411, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, w475831, div_eq_inv_mul (y _)]
      rw [w306198 (homogeneousComponent_isHomogeneous m H), inv_pow,
        inv_mul_eq_div]
    rw [algebraTensorAlgEquiv_tmul]
    simp only [map_smul]
    rw [hc, w845406, aeval_map_algebraMap, LinearMap.baseChange_tmul, ← w573381,
      ← Algebra.TensorProduct.includeRight_apply, comp_aeval_apply]
    rfl
  | add x w hx hw => simp only [map_add, hx, hw]

theorem w663013 : w929471 := by
  intro B K ι T _ _ _ _ _ y hy o m hg hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨G, w723505, rfl⟩ := w356143 y m z
  refine w845465 hg m (hG G w723505 ?_)
  rwa [w632819 hy, homogeneousComponent_eq_self w723505] at hz

end w439130.w611278.w141474
