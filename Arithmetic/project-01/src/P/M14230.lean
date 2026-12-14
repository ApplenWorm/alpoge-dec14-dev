import P.M47764

noncomputable section
namespace w439130.w078010
open NumberField Matrix
open scoped Classical

namespace w433932
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def w798991 (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def w759375 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (w798991 w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma w899103 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (w798991 w).subtype.mapMatrix (w759375 w M hM) = M := by
  ext i k; rfl

lemma w243140 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← w899103 w M hM, ← RingHom.map_adjugate]
  exact ((w759375 w M hM).adjugate i k).2

lemma v121621 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : w568947 w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma v378208 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : w568947 w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact w243140 w U hU.1 i k

lemma w680865 {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ w094627 n w) :
    M *ᵥ y ∈ w094627 n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (w798991 w).sum_mem fun j _ => (w798991 w).mul_mem (hM i j) (hy j)

lemma w266296 {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : w568947 w U) {y : Fin n → F} : U *ᵥ y ∈ w094627 n w ↔ y ∈ w094627 n w := by
  refine ⟨fun h => ?_, w680865 hU.1⟩
  have := w680865 (v378208 hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (v121621 hU)),
    one_mulVec] at this

end w433932

open w433932 in
theorem w954757 : w433932 := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (v121621 hU)
  constructor
  · have hpre : w277190 w (U * B) = w277190 w B := by
      ext a
      simp only [w277190, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact w266296 hU
    show (w094627 n w).relIndex (w277190 w (U * B)) = (w094627 n w).relIndex (w277190 w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : w277190 w (B * U) = (w277190 w B).comap f := by
      ext a
      simp [w277190, f, mulVec_mulVec]
    have hint : w094627 n w = (w094627 n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (w266296 hU).symm
    show (w094627 n w).relIndex (w277190 w (B * U)) = (w094627 n w).relIndex (w277190 w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end w439130.w078010
