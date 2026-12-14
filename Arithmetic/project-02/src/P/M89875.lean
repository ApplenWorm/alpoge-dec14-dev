import P.M32220

namespace w439130.w902588.w048781.w314455

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (P : w877358 k F)

omit [w030724 k F] in
private theorem w604381 {z x : F} {i : ℤ} (hi : i < P.v121985 x) : P.v010477 z i x = 0 := by
  unfold w877358.v010477
  simp [hi]

omit [w030724 k F] in
theorem w211063 {z : F} (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.v891008 z f)
    (x : F) (i : ℤ) : (φ x).coeff i = P.v010477 z i x := by
  have hb : BddBelow (Function.support fun j => P.v010477 z j x) := by
    refine ⟨P.v121985 x, fun j hj => ?_⟩
    by_contra h
    exact hj (w604381 P (not_le.mp h))
  have w628890 : (Function.support fun j => P.v010477 z j x).IsPWO := hb.isWF.isPWO
  rw [hφ x]
  unfold w877358.v891008
  simp [w628890]

theorem v674953 (hO : w402676) (w126389 : w420554) {z : F} (hz : P.v121985 z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.v891008 z f) (x : F) :
    x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0 := by
  rw [w126389 k F P x]
  constructor
  · rintro (h | h) i hi
    · rw [h, map_zero, HahnSeries.coeff_zero]
    · rw [w211063 P φ hφ]
      exact w604381 P (by omega)
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · refine Or.inr (not_lt.mp fun hlt => (hO k F P z x hz hx).2 ?_)
      rw [← w211063 P φ hφ]
      exact h _ hlt

private noncomputable def w385991 (D : Derivation k F F) : Derivation ℤ F F :=
  Derivation.mk' D.toLinearMap.toAddMonoidHom.toIntLinearMap fun a b => D.leibniz a b

omit [w030724 k F] in
private theorem w270359 (D : Derivation k F F) (x : F) :
    w385991 D x = D x := rfl

theorem w635454 (hD : w491458) {z : F} (hz : P.v121985 z = 1)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.v891008 z f) (Φ : Frame k F) :
    ∃ δ : Derivation k F F, δ z = 1 ∧ (∀ w ∈ P.R, δ w ∈ P.R) ∧ ∀ h, Φ.D h / Φ.D z = δ h := by
  have w149737 : ∀ j : ℤ, P.v010477 z j (0 : F) = 0 := fun j => by
    rw [← w211063 P φ hφ, map_zero, HahnSeries.coeff_zero]
  have hDz : Φ.D z ≠ 0 := by
    intro h0
    have hb : ∀ c : k, w385991 Φ.D (algebraMap k F c) =
        algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
      rw [w270359, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
    have h := (hD k F P z (w385991 Φ.D) 0 hz hb).2 Φ.x 0
    rw [w270359, Φ.hD, w270359, h0] at h
    simp only [w149737, zero_mul, Finset.sum_const_zero, Derivation.zero_apply, add_zero] at h
    rw [← w211063 P φ hφ, map_one, HahnSeries.coeff_one] at h
    simp at h
  let δ : Derivation k F F := Derivation.mk' (LinearMap.mulLeft k (Φ.D z)⁻¹ ∘ₗ Φ.D.toLinearMap)
    fun a b => by
      change (Φ.D z)⁻¹ * Φ.D (a * b) = a • ((Φ.D z)⁻¹ * Φ.D b) + b • ((Φ.D z)⁻¹ * Φ.D a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
  have hδ : ∀ h, δ h = (Φ.D z)⁻¹ * Φ.D h := fun h => rfl
  refine ⟨δ, by rw [hδ, inv_mul_cancel₀ hDz], ?_, fun h => by rw [hδ, div_eq_inv_mul]⟩
  have hb : ∀ c : k, w385991 δ (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun c => by
    rw [w270359, Derivation.map_algebraMap, Derivation.zero_apply, map_zero]
  have h1 := (hD k F P z (w385991 δ) 0 hz hb).1
  intro w hw
  have w922698 : w385991 δ z ∈ P.R := by
    rw [w270359, hδ, inv_mul_cancel₀ hDz]
    exact P.R.one_mem
  exact h1.2 w922698 w hw

end w439130.w902588.w048781.w314455
