module
public import P.M38405
public import P.M79014
public import P.M59310

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace w130849
open NumberField IsDedekindDomain FractionalIdeal w681870 w681870.w901816

theorem v837297 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : v359387 L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem w271209 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    v489398 L (-φ) x = -v489398 L φ x := by
  unfold v489398
  exact neg_smul _ _

theorem w686709 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ w316878 w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have w547309 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have w458667 : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have w713276 : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI w547309, count_self] at this
    omega
  obtain ⟨c, w906234, w499440⟩ := SetLike.exists_of_lt (lt_of_le_of_ne w458667 w713276)
  have hc0 : c ≠ 0 := fun h => w499440 (h ▸ zero_mem _)
  refine ⟨c, w906234, hc0, not_lt.1 fun hlt => w499440 ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 w906234)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, w513829⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have w173942 : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [w513829]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have w632629 : J ≠ 0 := fun h => w173942 (by rw [h]; simp)
  have w725415 : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = w316878 w c - count L w I := by
    rw [w513829, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), w382936 w hc0,
      count_inv]
    ring
  rw [count_coe L w w632629] at w725415
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd w632629 w.irreducible).1 (by omega)
  have w217862 : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [w513829, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, w217862, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end w130849

open w130849 NumberField IsDedekindDomain FractionalIdeal w681870 w681870.w901816 in
public theorem w258085 : w228086 := by
  intro w768197 w630093 w862524 w654338 L K F _ _ _ _ _ _ a ψ w005232 g φ x I hx hI0 w307105 s
  classical
  obtain ⟨w, hw⟩ := (w862524 L a).2.1 s
  obtain ⟨O, w842476, w318462, w342299⟩ := w136065 L K g (v489398 L φ x) I hI0 w307105 w
  obtain ⟨T, hT⟩ := w798887 L K g w O x (v837297 hx) w842476 w318462
  have w703352 : v359387 L T := ((w768197 L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, w940719, w498977, w772319⟩ := w654338 L K F a ψ w005232 g s w O T hw hT w703352
  obtain ⟨f₀, hf₀, -⟩ := ((w768197 L K g T).2.2 w703352).1 (v489398 L φ x)
  have w365541 : v489398 w687479 (ψ φ) (ψ ∘ x) = v489398 w687479 (ψ f₀) (ψ ∘ T) := by
    have h := (w630093 L K w687479 F a ψ g 2 ![φ, -f₀] ![x, T] w005232.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, w271209, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [w271209, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ w922246 s (ψ φ) (ψ ∘ x) := by
    unfold w922246
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨w940719, ψ ∘ T, ψ f₀, w498977, w365541, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), w005232.1, RingHom.comp_apply, w940719.const]
  obtain ⟨c₁, w213734, w323533, hc₁⟩ := w686709 w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have w595136 := v830223 w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero w323533 (inv_ne_zero w595136)
    have hreg : w620455 L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • v489398 L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [v489398]
    have h := w342299 _ hc0 hreg
    rw [w273439 w w323533 (inv_ne_zero w595136), w821658] at h
    have := w271583 w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := w621368 L K w O w842476 w318462 f₀ hf
  have hreg : w620455 L O (algebraMap L K e⁻¹ • v489398 L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, v489398, smul_smul]
  have hle := w342299 e⁻¹ (inv_ne_zero he0) hreg
  rw [w821658] at hle
  refine ⟨c₁, w213734, ?_⟩
  have w278894 : c₁ * e ≠ 0 := mul_ne_zero w323533 he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (w318462 _).2 ((v559863 w (inv_ne_zero w278894)).2
    (by rw [w821658, w273439 w w323533 he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 w323533
  have w681963 : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have w259825 : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (w772319 _).1 w259825
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * w922246 s (ψ φ) (ψ ∘ x) := by gcongr

end w439130.w611278.Dual
