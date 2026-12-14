import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

namespace w905938

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem v722547 (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem v187407 (hC : w325526) [w030724 L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.w302471 L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, v722547, v722547] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem v164908 (hC : w325526) [w030724 L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := v187407 hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem v159054 (hC : w325526) [w030724 L K] (φ : K ≃ₐ[L] K') (P : w877358 L K) (f : K) :
    (P.v412612 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).v121985 (φ f) = P.v121985 f ∧
    (P.v412612 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.w716734 L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem v485645 (hC : w325526) [w030724 L K] [w030724 L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : w877358 L K) (P' : w877358 L K')
    (w592256 : ∀ f, P'.v121985 (φ f) = P.v121985 f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.v121985 (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.v121985 q + 2 * X.K P) ∧
    ∀ q, P.v494659 (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.v901826 / X'.D P'.v901826) ^ 2) =
        P.val (q * (P.v901826 / X.D P.v901826) ^ 2) := by
  have hM := hC.w633397
  have hc := v164908 hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.w768506 hC.w477299
  have w333658 := P.w211839 hC.w477299
  obtain ⟨hDz, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  have hu : P'.v121985 (φ P.v901826) = 1 := (w592256 _).1.trans hz
  obtain ⟨w575570, hK'⟩ := X'.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P' hu
  have w241417 := v187407 hC X X' φ P.v901826
  have w258079 : P'.v121985 (X'.D (φ P.v901826)) = P.v121985 (X.D P.v901826) + P'.v121985 (X'.D (φ X.x)) := by
    rw [w241417, hM L K' P' _ _ (hinj _ hDz) hc, (w592256 _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.v182947 hM hc, (w592256 q).1, hK', w258079, hK]
    push_cast; ring
  · by_cases w190203 : q = 0
    · subst w190203
      simp only [map_zero, zero_mul]
      have := (w592256 0).2
      rwa [map_zero] at this
    have hz' := P'.w768506 hC.w477299
    have w646018 := P'.w211839 hC.w477299
    obtain ⟨w437432, w574167⟩ := X'.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P' hz'
    have hu0 : φ P.v901826 ≠ 0 := hinj _ w333658
    have w050652 : φ (X.D P.v901826) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.v901826 / P'.v901826 ≠ 0 := div_ne_zero w437432 w646018
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.v901826 / P'.v901826 * φ P.v901826 / X'.D (φ P.v901826) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) w575570
    have w574403 : P'.v121985 r = 0 := by
      rw [hr, P'.w620740 hM (mul_ne_zero ha0 hu0) w575570, hM L K' P' _ _ ha0 hu0,
        P'.w620740 hM w437432 w646018, hz', hu]
      linarith [hK', w574167]
    have w855972 := hC.w353015 L K' X' P' P'.v901826 w646018
    rw [hz', Int.cast_one] at w855972
    have w112245 : P'.v494659 (-(X'.K P') - 1) (X'.D P'.v901826 / P'.v901826) := by
      rw [P'.w428718 ha0, P'.w620740 hM w437432 w646018, hz', w574167]
      linarith
    have w460915 := hC.w359461 L K' X' P' (φ P.v901826) _ hu w112245
    have w012822 : P'.val r = 1 := by rw [hr, ← w460915, w855972]
    have w759487 : φ q * X'.D (φ X.x) ^ 2 * (P'.v901826 / X'.D P'.v901826) ^ 2 =
        φ (q * (P.v901826 / X.D P.v901826) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, w241417]
      field_simp
    have hw : P.v494659 0 (q * (P.v901826 / X.D P.v901826) ^ 2) := by
      have h1 : (P.v901826 / X.D P.v901826) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero w333658 hDz)
      rw [P.w428718 (mul_ne_zero w190203 h1), hM L K P _ _ w190203 h1, P.v182947 hM (div_ne_zero w333658 hDz),
        P.w620740 hM w333658 hDz, hz]
      rw [P.w428718 w190203] at hq
      push_cast
      linarith [hK]
    have hw' : P'.v494659 0 (φ (q * (P.v901826 / X.D P.v901826) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(w592256 _).1]; exact h
    have w291177 : P'.v494659 0 r⁻¹ := Or.inr (by rw [P'.w926864 hM hr0, w574403]; simp)
    have hri : P'.v494659 0 (r⁻¹ ^ 2) := by
      right; rw [P'.v182947 hM (inv_ne_zero hr0), P'.w926864 hM hr0, w574403]; simp
    rw [w759487, P'.v939105 hM hC.w252861 hC.w041664 hC.w701526 hw' hri, (w592256 _).2,
      P'.v855644 hC w291177 2, P'.v122144 hC hr0 w574403, w012822]
    simp

end w905938

theorem w344925 : w404743 := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨w905938.v164908 hC X X' φ, w905938.v187407 hC X X' φ, fun P P' hP =>
    w905938.v485645 hC X X' φ P P' (by subst hP; exact w905938.v159054 hC φ P)⟩

end w439130.w902588.w526801
