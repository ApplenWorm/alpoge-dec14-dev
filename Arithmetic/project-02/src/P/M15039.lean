import P.M32220

namespace w439130.w902588.w647378.w671421

open w439130.w902588

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

def w801046 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [w030724 Ω F] in
theorem w429126 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    w801046 D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem w536295 (L : w325526) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : w801046 X.D σ τ hτ (τ X.x) = 1 := by simp [w429126, X.hD]
  have w313712 := L.w302471 Ω F (w801046 X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [w313712]
    rfl
  have w579870 : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨w579870, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : w205338 Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : w877358 Ω F), ((3 : ℤ) • X.K + 0 : v211053 Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.w335429 Ω F _ q).mp hq
  refine (L.w335429 Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases w190203 : q = 0
  · rw [w190203, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.v412612 φ
  have w472461 : ∀ g : F, P'.v121985 (τ g) = P.v121985 g := fun g => by
    have := (L.w716734 Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.w477299 Ω F P
  have hz' : P'.v121985 (τ z) = 1 := by rw [w472461, hz]
  obtain ⟨hDz, hKP⟩ := X.w992032 L.w041664 L.w348956 L.w302471 L.w381394 P hz
  obtain ⟨-, w071952⟩ := X.w992032 L.w041664 L.w348956 L.w302471 L.w381394 P' hz'
  have w437432 : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have w041255 : τ (X.D z) ≠ 0 := by simpa using hDz
  have w710847 : τ q ≠ 0 := by simpa using w190203
  have h1 : P'.v121985 (X.D (τ z)) = P'.v121985 d + P.v121985 (X.D z) := by
    rw [w437432, L.w633397 Ω F P' _ _ w579870 w041255, w472461]
  have h2 : P'.v121985 (τ q * d ^ 3) = P.v121985 q + 3 * P'.v121985 d := by
    rw [L.w633397 Ω F P' _ _ w710847 (pow_ne_zero 3 w579870), w472461, P'.v182947 L.w633397 w579870]
    push_cast; ring
  have h3 := ((hq' P).resolve_left w190203)
  rw [hE, hKP] at h3
  right
  rw [w071952, h1, h2]
  linarith

end w439130.w902588.w647378.w671421
