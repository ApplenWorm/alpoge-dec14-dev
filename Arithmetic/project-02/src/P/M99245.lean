import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w476775

theorem v728609 {K : Type} [Field K] [Algebra w687479 K] (σ : w687479 →+* ℂ) (x : K)
    [FiniteDimensional w687479⟮x⟯ K] (T : ℂ) :
    ENat.card {χ : w285463.v106995 K σ // χ.1 x = T} ≤ finrank w687479⟮x⟯ K := by
  rcases isEmpty_or_nonempty {χ : w285463.v106995 K σ // χ.1 x = T} with h | h
  · rw [(ENat.card_eq_zero_iff_empty _).mpr h]; exact zero_le
  obtain ⟨χ₀⟩ := h
  let L := w687479⟮x⟯
  let τ : L →+* ℂ := χ₀.1.1.comp (algebraMap L K)
  letI : Algebra L ℂ := τ.toAlgebra
  letI : Algebra w687479 ℂ := σ.toAlgebra
  have key : ∀ χ : {χ : w285463.v106995 K σ // χ.1 x = T}, ∀ l : L,
      χ.1.1 (algebraMap L K l) = τ l := by
    intro χ l
    let f : ∀ _ : {χ : w285463.v106995 K σ // χ.1 x = T}, L →ₐ[w687479] ℂ := fun χ =>
      { toRingHom := χ.1.1.comp (algebraMap L K)
        commutes' := fun a => by
          have := congrArg (fun g => g a) χ.1.2
          simpa [RingHom.algebraMap_toAlgebra] using this }
    have : f χ = f χ₀ := by
      apply IntermediateField.adjoin_algHom_ext
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      simp [f, χ.2, χ₀.2]
    exact congrArg (fun g => g l) this
  let F : {χ : w285463.v106995 K σ // χ.1 x = T} → (K →ₐ[L] ℂ) := fun χ =>
    { toRingHom := χ.1.1, commutes' := fun l => key χ l }
  have hF : Function.Injective F := by
    intro a b h
    apply Subtype.ext; apply Subtype.ext
    exact congrArg AlgHom.toRingHom h
  calc ENat.card _ ≤ ENat.card (K →ₐ[L] ℂ) := ENat.card_le_card_of_injective hF
    _ = Nat.card (K →ₐ[L] ℂ) := by simp
    _ ≤ _ := by exact_mod_cast card_algHom_le_finrank L K ℂ

theorem v749107 {a ρ r R B c e d : ℝ} {w : ℕ} (hw : 0 < w) (ha : 0 ≤ a) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 < R) (hB : 0 ≤ B) (hc : 0 ≤ c) (w579870 : 0 ≤ d) (hd : d ≤ e * (2 / w))
    (h : a * ρ ^ w ≤ B * min 1 (min (ρ / r) (R / ρ)) ^ e) :
    (c * a) ^ (2 / w : ℝ) ≤ (c * B) ^ (2 / w : ℝ) * (min (ρ / r) (R / ρ) ^ d / ρ ^ 2) := by
  set m := min 1 (min (ρ / r) (R / ρ)) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min (div_pos hρ hr) (div_pos hR hρ))
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmm : m ≤ min (ρ / r) (R / ρ) := min_le_right _ _
  have w013895 : 0 < ρ ^ w := pow_pos hρ w
  have h1 : c * a ≤ c * B * m ^ e / ρ ^ w := by
    rw [le_div_iff₀ w013895]
    calc c * a * ρ ^ w = c * (a * ρ ^ w) := by ring
      _ ≤ c * (B * m ^ e) := mul_le_mul_of_nonneg_left h hc
      _ = c * B * m ^ e := by ring
  have hp : (0 : ℝ) ≤ 2 / w := by positivity
  have w503105 : (w : ℝ) * (2 / w) = ((2 : ℕ) : ℝ) := by
    have : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp; norm_num
  calc (c * a) ^ (2 / w : ℝ) ≤ (c * B * m ^ e / ρ ^ w) ^ (2 / w : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 hp
    _ = (c * B) ^ (2 / w : ℝ) * m ^ (e * (2 / w)) / ρ ^ 2 := by
        rw [Real.div_rpow (by positivity) w013895.le, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hm0.le, ← Real.rpow_natCast ρ w, ← Real.rpow_mul hρ.le, w503105,
          Real.rpow_natCast]
    _ ≤ (c * B) ^ (2 / w : ℝ) * m ^ d / ρ ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_ge hm0 hm1 hd
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ ≤ (c * B) ^ (2 / w : ℝ) * min (ρ / r) (R / ρ) ^ d / ρ ^ 2 := by
        gcongr
    _ = _ := by ring

end w476775

theorem w476775 : w631019 := by
  intro hV hIP w489504 N₀ N w δ hδ
  obtain ⟨A₁, hA₁⟩ := hIP N₀ N w
  by_cases w627839 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨0, ?_⟩
    intro K _ _ _ X s b hB w795580 hN hw
    exfalso
    apply w627839
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, w595136⟩ := w627839
  have w447218 : (0 : ℝ) < w := by exact_mod_cast hw0
  have w751008 : (0 : ℝ) < N₀ := by exact_mod_cast w595136
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have w579870 : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, hA₂⟩ := w489504 d w579870
  set A₁' := max A₁ 0 with w664805
  set A₂' := max A₂ 0 with w196344
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with w332491
  have w009050 : 0 ≤ A₁' := le_max_right _ _
  have w126679 : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), ?_⟩
  intro K _ _ _ X s b hB w795580 hN hw σ r R φ hφ w462405 w626069 q hq
  have hfin : FiniteDimensional w687479⟮X.x⟯ K := (hV.w308158 w687479 K X s b hB).2.1
  have w344415 := hB.two
  have hrR : r ≤ R := by
    have w713276 : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (w626069.2 ⟨0, by omega⟩ ⟨1, by omega⟩ w713276).1.trans (w626069.2 _ _ w713276).2
  have hr : 0 < r := w626069.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set w153377 : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with w084730
  have w195586 : 0 ≤ w153377 := by positivity
  have w167635 : ∀ T : ℂ, ∀ χ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : w687479) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (w153377 * ∑ i, g i T) := by
    intro T χ
    have w573381 : (fun a => ‖χ.1.1 (algebraMap w687479 K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB w795580 hN hw χ.1.1 r R φ hφ (w573381 ▸ w462405) (w573381 ▸ w626069)
    have hρ : ‖χ.1.1 (X.x - algebraMap w687479 K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨w401770, w700477⟩ := hi _ rfl
    rw [hρ] at w401770 w700477
    have w387345 : ‖χ.1.1 ((q : w687479) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [w387345]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ w153377 * g i T := by
          have hbd' := w700477.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact w476775.v749107 hw (norm_nonneg _) w401770 hr hR w009050 (abs_nonneg _)
            w579870.le (min_le_right _ _) hbd'
      _ ≤ w153377 * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) w195586
  have w617716 : v957260 X ≤ N₀ := by omega
  have w725415 : ∀ T : ℂ, (∑' χ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : w687479) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (w153377 * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
          ENNReal.ofReal (w153377 * ∑ i, g i T) := ENNReal.tsum_le_tsum (w167635 T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := w476775.v728609 σ X.x T
          have h2 : (finrank w687479⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast w617716
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (w153377 * ∑ i, g i T) =
      ENNReal.ofReal w153377 * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul w195586, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have w766448 : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have w688553 : (N₀ : ℝ) * w153377 * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have w599816 : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have w190203 : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have w462571 := Real.rpow_le_one w190203 hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        w153377 * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have w484462 : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le w599816
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * w153377 * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * w153377 * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = w153377 * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ w153377 * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [w332491]
          linarith
      _ ≤ 1 := hsplit ▸ w462571
  unfold w285463.w588337
  calc ∫⁻ T : ℂ, ∑' χ : {χ : w285463.v106995 K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : w687479) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (w153377 * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono w725415
    _ = (N₀ : ENNReal) * ENNReal.ofReal w153377 * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => w766448 i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal w153377 * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * w153377 * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * w153377) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal w688553
    _ = 1 := ENNReal.ofReal_one

end w439130.w893729.w303889
