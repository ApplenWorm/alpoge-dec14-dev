import P.M82316
import P.M32220

namespace w439130.w902588.w984841

open Module
open scoped NNReal Classical

private theorem v767216 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (cl : w325526)
    (P : w877358 k F) : P.val 0 = 0 := (P.v089108 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem w481346 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {P : w877358 k F} {a : F} (h : P.v121985 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.v511322

theorem w669969 : w021194 := by
  intro cl k F _ _ _ hc X P
  have : CharZero k := hc.w734117
  have hz := P.w768506 cl.w477299
  set z := P.v901826
  have w333658 : z ≠ 0 := w481346 (P := P) (by omega)
  obtain ⟨hD, hK⟩ := X.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 P hz
  have keep : ∀ f, P.v494659 0 f → P.v494659 0 ((X.D z)⁻¹ * X.D f) := fun f hf =>
    (cl.w130204 k F P _).1 ((cl.w078483 k F P z (((X.D z)⁻¹ • X.D).restrictScalars ℤ) 0 hz fun c => by simp).1.2
      (by simp [hD]) f ((cl.w130204 k F P _).2 hf))
  have hinv : P.v121985 (X.D z)⁻¹ = X.K P := by rw [P.w926864 cl.w633397 hD, hK]
  refine ⟨fun c h => ?_, fun h => ?_, fun u c hu hn => ?_⟩
  · have := X.hD
    rw [h] at this
    simp at this
  · have := keep _ h
    rwa [X.hD, mul_one, P.w428718 (inv_ne_zero hD), hinv] at this
  · have w378312 : X.D (u • X.x + algebraMap k F c) = algebraMap k F u := by
      simp [X.hD, Algebra.algebraMap_eq_smul_one]
    generalize u • X.x + algebraMap k F c = t at hn w378312
    have ht : t ≠ 0 := w481346 hn
    obtain ⟨s, hs0, hs, w082701⟩ : ∃ s, s ≠ 0 ∧ P.v121985 s = 0 ∧ t = z ^ P.v121985 t * s := by
      refine ⟨t / z ^ P.v121985 t, div_ne_zero ht (zpow_ne_zero _ w333658), ?_, (mul_div_cancel₀ _ (zpow_ne_zero _ w333658)).symm⟩
      rw [P.w620740 cl.w633397 ht (zpow_ne_zero _ w333658), P.w674486 cl.w633397 w333658, hz]
      ring
    generalize P.v121985 t = n at hn w082701
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn
    have e : algebraMap k F u * (X.D z)⁻¹ =
        algebraMap k F n * (z ^ (n - 1) * s) + z ^ n * ((X.D z)⁻¹ * X.D s) := by
      rw [← w378312, w082701, Derivation.leibniz, Derivation.leibniz_zpow]
      simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
      field_simp
      ring
    have h1 : P.v121985 (algebraMap k F n * (z ^ (n - 1) * s)) = n - 1 := by
      rw [P.w107207 cl.w633397 cl.w041664 hn', cl.w633397 k F P _ _ (zpow_ne_zero _ w333658) hs0,
        P.w674486 cl.w633397 w333658, hz, hs]
      ring
    rw [← hinv, ← P.w107207 cl.w633397 cl.w041664 hu, e]
    rcases P.w058150 cl.w633397 (Or.inr (le_refl (P.v121985 (z ^ n)))) (keep s (Or.inr hs.ge)) with h | h
    · rw [h, add_zero, h1]
    · rw [P.w674486 cl.w633397 w333658, hz] at h
      rw [P.w762136 cl (mul_ne_zero ((map_ne_zero _).2 hn') (mul_ne_zero (zpow_ne_zero _ w333658) hs0)) (by omega), h1]

end w439130.w902588.w984841
