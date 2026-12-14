import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
private theorem w836184 (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem w276153 (hO : w259040) (Φ : Frame k F) :
    Function.Injective Φ.D.liftKaehlerDifferential := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  rw [← Module.forall_dual_apply_eq_zero_iff F ω]
  intro ψ
  have hD := hO k F Φ.D (ψ.compDer (KaehlerDifferential.D k F)) Φ.x Φ.hD
  have hψ : ψ = (ψ.compDer (KaehlerDifferential.D k F) Φ.x) • Φ.D.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation k F)
    intro s
    have hs := congrArg (fun d : Derivation k F F => d s) hD
    simp only [Derivation.smul_apply, smul_eq_mul] at hs
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, ← hs]
    rfl
  rw [hψ, LinearMap.smul_apply, hω, smul_zero]

private theorem w433783 (hE : w540610) (hO : w259040) (hX : w491458)
    (hC : w620385) (Φ : Frame k F) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.w489988 hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem v816072 (hE : w540610) (hO : w259040) (hX : w491458)
    (hC : w620385) (hR : w420554) (Φ : Frame k F) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.w489988 hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [w836184, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (w433783 hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply w276153 hO Φ
    rw [w836184, div_mul_cancel₀ _ hDz]

private theorem w918541 (hE : w540610) (hO : w259040) (hK : w742985) (hM : w458836)
    (hC : w620385) (hR : w420554) (Φ : Frame k F) (P : w877358 k F) {z : F} (hz : P.v121985 z = 1)
    (f : F) : P.v494659 (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.w489988 hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, w877358.v494659]
  · rw [P.w428718 hf, P.w428718 (div_ne_zero hf hDz), P.w620740 hM hf hDz]
    omega

private theorem w507166 (hE : w540610) (hO : w259040) (hK : w742985) (hX : w491458)
    (hM : w458836) (hC : w620385) (hR : w420554) (hP : w478370) (Φ : Frame k F) :
    (w139783 k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = w169090 k Φ.K := by
  unfold w139783 w169090
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.w768506 hP
    rw [w918541 hE hO hK hM hC hR Φ P hz]
    exact (v816072 hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.w768506 hP
      rw [v816072 hE hO hX hC hR Φ P hz, w836184, Φ.hD, mul_one,
        ← w918541 hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [w836184, Φ.hD, mul_one]

theorem w210399 : w303699 := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← w507166 hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (w276153 hO Φ) (w139783 k F)))

end w439130.w902588
