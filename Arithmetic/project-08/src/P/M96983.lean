module

public import P.M05031
public import P.M41501

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve

open Classical in
private def w334912 {K : Type} [Field K] (j₀ : ℤ) (θ : K) : K :=
  if j₀ = 1728 then -1 else θ

open Classical in
private noncomputable def w159246 {K : Type} [Field K] (j₀ : ℤ) (θ : K) : LaurentSeries K :=
  if j₀ = 1728 then -1 else HahnSeries.ofPowerSeries ℤ K (C θ)

open Classical in
private noncomputable def w024748 {K : Type} [Field K] (j₀ : ℤ) (θ : K) : LaurentSeries K :=
  if j₀ = 1728 then HahnSeries.ofPowerSeries ℤ K (C θ) else 1

open Classical in
private lemma w706592 {K : Type} [Field K] {c : K} (hc : c ≠ 0) :
    Function.Injective (rescale c : K⟦X⟧ →+* K⟦X⟧) := by
  intro f g h
  ext n
  have h' := congrArg (coeff n) h
  rw [coeff_rescale, coeff_rescale] at h'
  exact mul_left_cancel₀ (pow_ne_zero n hc) h'

open Classical in
private lemma w606108 {K : Type} [Field K] (c : K) (hc : c ≠ 0) :
    ∃ σ : LaurentSeries K →+* LaurentSeries K, ∀ f : K⟦X⟧,
      σ (HahnSeries.ofPowerSeries ℤ K f) = HahnSeries.ofPowerSeries ℤ K (rescale c f) := by
  have hinj : Function.Injective ((algebraMap K⟦X⟧ (LaurentSeries K)).comp (rescale c)) := by
    rw [RingHom.coe_comp, LaurentSeries.coe_algebraMap]
    exact HahnSeries.ofPowerSeries_injective.comp (w706592 hc)
  refine ⟨IsFractionRing.lift (K := LaurentSeries K) hinj, fun f => ?_⟩
  have h := IsFractionRing.lift_algebraMap (K := LaurentSeries K) hinj f
  rw [LaurentSeries.coe_algebraMap] at h
  rw [h, RingHom.comp_apply, LaurentSeries.coe_algebraMap]

open Classical in
private lemma w122052 {K : Type} [Field K] (j₀ : ℤ) (θ : K)
    (hj : (j₀ = 1728 ∧ θ ^ 2 + 1 = 0) ∨ (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0))
    (σ : LaurentSeries K →+* LaurentSeries K)
    (hσ : ∀ f : K⟦X⟧, σ (HahnSeries.ofPowerSeries ℤ K f) =
      HahnSeries.ofPowerSeries ℤ K (rescale (w334912 j₀ θ) f)) :
    (w529820 K j₀).a₁ = 0 ∧ (w529820 K j₀).a₂ = 0 ∧
      (w529820 K j₀).a₃ = 0 ∧ w159246 j₀ θ ≠ 0 ∧
      w024748 j₀ θ ^ 2 = w159246 j₀ θ ^ 3 ∧ w159246 j₀ θ ^ 6 = 1 ∧
      (w529820 K j₀).a₄ = w159246 j₀ θ ^ 2 * σ (w529820 K j₀).a₄ ∧
      (w529820 K j₀).a₆ = w159246 j₀ θ ^ 3 * σ (w529820 K j₀).a₆ := by
  have hX : σ (HahnSeries.single 1 1 : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K (C (w334912 j₀ θ)) * HahnSeries.single 1 1 := by
    rw [← HahnSeries.ofPowerSeries_X, hσ, rescale_X, map_mul]
  rcases hj with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have hC : (HahnSeries.ofPowerSeries ℤ K (C θ)) ^ 2 = -1 := by
      rw [← map_pow, ← map_pow, show θ ^ 2 = -1 by linear_combination hθ, map_neg, map_one,
        map_neg, map_one]
    have hm : HahnSeries.ofPowerSeries ℤ K (C (-1 : K)) = -1 := by
      rw [map_neg, map_one, map_neg, map_one]
    simp only [w334912, w159246, w024748, ite_true] at hX ⊢
    rw [hm] at hX
    refine ⟨by simp [w529820, w362772], by simp [w529820, w362772],
      by simp [w529820, w362772], by norm_num, by rw [hC]; norm_num, by norm_num,
      ?_, ?_⟩
    · simp only [w529820, w362772, ite_true, map_neg, map_ofNat]
      ring
    · simp only [w529820, w362772, ite_true, map_mul, map_neg, map_ofNat, hX]
      ring
  · have w311785 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have w965683 : θ ≠ 0 := by
      rintro rfl
      norm_num at hθ
    have w166399 : (HahnSeries.ofPowerSeries ℤ K (C θ)) ^ 3 = 1 := by
      rw [← map_pow, ← map_pow,     w311785, map_one, map_one]
    have he0 : HahnSeries.ofPowerSeries ℤ K (C θ) ≠ 0 := by
      intro h
      have h3 := w166399
      rw [h] at h3
      norm_num at h3
    have h0 : ¬ ((0 : ℤ) = 1728)    := by norm_num
    simp only [w334912,             w159246, w024748, h0, ite_false] at hX ⊢
    refine ⟨by simp [w529820,       w362772], by simp [w529820, w362772],
      by simp [w529820,             w362772], he0, by rw [w166399]; norm_num,
      by rw [show (6 : ℕ) = 3 *     2 by norm_num, pow_mul, w166399, one_pow], ?_, ?_⟩
    · simp only [w529820,           w362772, h0, ite_false, map_mul, map_neg, map_ofNat, hX]
      linear_combination (27 * HahnSeries.single 1 1) * w166399
    · simp only [w529820,           w362772, h0, ite_false, map_neg, map_ofNat]
      linear_combination (54 : LaurentSeries K) * w166399

open Classical in
private lemma w041980 {K : Type} [Field K] (j₀ : ℤ) :
    w529820 K j₀ = (w362772 j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  unfold w529820 w362772
  split_ifs <;> refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp [HahnSeries.ofPowerSeries_X, map_ofNat]

open Classical in
private lemma w780048 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    constantCoeff (w362772 j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  have h : constantCoeff (w362772 j₀ (X : K⟦X⟧)).Δ = (w362772 j₀ (0 : K)).Δ := by
    rw [← WeierstrassCurve.map_Δ]
    congr 1
    unfold w362772
    split_ifs <;> refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> simp [map_ofNat]
  rw [h]
  unfold w362772
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open Classical in
private lemma w216779 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (T : (w529820 K j₀).toAffine.Point)
    (w264725 : ∀ k : ℕ, 0 < k → k < p → ∃ x : K⟦X⟧,
      (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K x) :
    ∃ J : K⟦X⟧, w213862 (w529820 K j₀) p T = HahnSeries.ofPowerSeries ℤ K J := by
  set W₀ := w362772 j₀ (X : K⟦X⟧)
  have hW : w529820 K j₀ = W₀.map (HahnSeries.ofPowerSeries ℤ K) :=
    w041980 j₀
  let xs : ℕ → K⟦X⟧ := fun k =>
    if h : 0 < k ∧ k < p then Classical.choose (w264725 k h.1 h.2) else 0
  have hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h : 0 < k ∧ k < p := ⟨hk.1, hk.2⟩
    simp only [xs, h, and_self, ↓reduceDIte]
    exact Classical.choose_spec (w264725 k h.1 h.2)
  have hc₄ : (w529820 K j₀).c₄ = HahnSeries.ofPowerSeries ℤ K W₀.c₄ := by
    rw [hW, WeierstrassCurve.map_c₄]
  have hb₂ : (w529820 K j₀).b₂ = HahnSeries.ofPowerSeries ℤ K W₀.b₂ := by
    rw [hW, WeierstrassCurve.map_b₂]
  have w207071 : (w529820 K j₀).b₄ = HahnSeries.ofPowerSeries ℤ K W₀.b₄ := by
    rw [hW, WeierstrassCurve.map_b₄]
  have w788767 : (w529820 K j₀).b₆ = HahnSeries.ofPowerSeries ℤ K W₀.b₆ := by
    rw [hW, WeierstrassCurve.map_b₆]
  have hΔ : (w529820 K j₀).Δ = HahnSeries.ofPowerSeries ℤ K W₀.Δ := by
    rw [hW, WeierstrassCurve.map_Δ]
  have hsum : ∑ k ∈ Finset.Ico 1 p, (6 * (k • T).xRep 0 ^ 2 +
      (w529820 K j₀).b₂ * (k • T).xRep 0 + (w529820 K j₀).b₄) =
      HahnSeries.ofPowerSeries ℤ K
        (∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hxs k hk, hb₂, w207071]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have w728137 : ∏ k ∈ Finset.Ico 1 p, w526547 (w529820 K j₀) ((k • T).xRep 0) =
      HahnSeries.ofPowerSeries ℤ K (∏ k ∈ Finset.Ico 1 p, w526547 W₀ (xs k)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [hxs k hk]
    simp only [w526547, hb₂, w207071, w788767, map_add, map_mul, map_pow, map_ofNat]
  have hD : constantCoeff W₀.Δ ≠ 0 := w780048 j₀
  have w219030 : HahnSeries.ofPowerSeries ℤ K W₀.Δ * HahnSeries.ofPowerSeries ℤ K W₀.Δ⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel W₀.Δ hD, map_one]
  have hinv : (HahnSeries.ofPowerSeries ℤ K W₀.Δ)⁻¹ = HahnSeries.ofPowerSeries ℤ K W₀.Δ⁻¹ :=
    (eq_inv_of_mul_eq_one_right w219030).symm
  refine ⟨(W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
      (∏ k ∈ Finset.Ico 1 p, w526547 W₀ (xs k)) ^ 2 * W₀.Δ⁻¹ ^ (p - 1) * W₀.Δ⁻¹, ?_⟩
  unfold w213862 w546650
  rw [hsum, w728137, hc₄, hΔ, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
  simp only [map_mul, map_pow, map_add, map_ofNat]
  ring

open Classical in
private lemma w488425 {K : Type} [Field K] (j₀ : ℤ) :
    w529820 K j₀ =
      (w362772 j₀ (PowerSeries.X : K⟦X⟧)).map (algebraMap K⟦X⟧ (LaurentSeries K)) := by
  unfold w529820 w362772
  split_ifs <;> ext : 1 <;>
    simp [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, map_ofNat]

open Classical in
private lemma w810205 {K : Type} [Field K] (q : Polynomial K⟦X⟧)
    (hq : IsUnit q.leadingCoeff) (x : LaurentSeries K)
    (hx : (q.map (algebraMap K⟦X⟧ (LaurentSeries K))).eval x = 0) :
    ∃ f : K⟦X⟧, x = HahnSeries.ofPowerSeries ℤ K f := by
  obtain ⟨u, hu⟩ := hq
  have w295639 : (Polynomial.C (↑u⁻¹ : K⟦X⟧) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hint : IsIntegral K⟦X⟧ x := ⟨_, w295639, by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨f, by rw [← hf, LaurentSeries.coe_algebraMap]⟩

open Classical in
private lemma w102821 (hD : w231652) {K : Type} [Field K]
    [CharZero K] (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (w729210 : 5 ≤ p)
    (R : (w529820 K j₀).toAffine.Point) (hR : R ≠ 0) (w718960 : p • R = 0) :
    ∃ f : K⟦X⟧, R.xRep 0 = HahnSeries.ofPowerSeries ℤ K f := by
  have hW := w488425 (K := K) j₀
  have w859421 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpS : ((p : ℤ) : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg PowerSeries.constantCoeff h
    simp only [map_zero, Int.cast_natCast] at h'
    exact w859421 h'
  have w675870 : (p : LaurentSeries K) ≠ 0 := by
    intro h
    apply hpS
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa using h
  have w826227 : PowerSeries.constantCoeff (w362772 j₀ (PowerSeries.X : K⟦X⟧)).Δ ≠ 0 := by
    unfold w362772
    split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_ofNat]
  have hΔ : (w529820 K j₀).Δ ≠ 0 := by
    rw [hW, WeierstrassCurve.map_Δ, LaurentSeries.coe_algebraMap]
    intro h
    apply w826227
    rw [← map_zero (HahnSeries.ofPowerSeries ℤ K)] at h
    rw [HahnSeries.ofPowerSeries_injective h, map_zero]
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have w432456 := (hD (LaurentSeries K) (w529820 K j₀) R p hΔ hodd w675870 hR).mp w718960
  have w061242 : (w529820 K j₀).preΨ (p : ℤ) =
      ((w362772 j₀ (PowerSeries.X : K⟦X⟧)).preΨ (p : ℤ)).map
        (algebraMap K⟦X⟧ (LaurentSeries K)) := by
    rw [hW, WeierstrassCurve.map_preΨ]
  rw [w061242] at w432456
  refine w810205 _ ?_ _ w432456
  have w883238 : ¬ Even (p : ℤ) := Int.not_even_iff_odd.mpr (by exact_mod_cast hodd)
  rw [WeierstrassCurve.leadingCoeff_preΨ _ hpS]
  simp only [w883238, ↓reduceIte]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simpa using w859421

open Classical in
private lemma w209418 {K : Type} [Field K] {z : LaurentSeries K} {g : K⟦X⟧}
    (h : z ^ 2 = HahnSeries.ofPowerSeries ℤ K g) :
    ∃ f : K⟦X⟧, z = HahnSeries.ofPowerSeries ℤ K f := by
  have hint : IsIntegral K⟦X⟧ z := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C g, Polynomial.monic_X_pow_sub_C g two_ne_zero, ?_⟩
    simp [Polynomial.eval₂_sub, h, LaurentSeries.coe_algebraMap]
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨f, by rw [← hf, LaurentSeries.coe_algebraMap]⟩

open Classical in
private lemma w659184 {K : Type} [Field K] [CharZero K]
    (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0)
    (ha₃ : W.a₃ = 0) (w350645 : W.a₄ = HahnSeries.ofPowerSeries ℤ K A)
    (w720244 : W.a₆ = HahnSeries.ofPowerSeries ℤ K B) {x₁ y₁ x₂ y₂ : LaurentSeries K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂)
    (f₁ f₂ : K⟦X⟧) (hf₁ : x₁ = HahnSeries.ofPowerSeries ℤ K f₁)
    (hf₂ : x₂ = HahnSeries.ofPowerSeries ℤ K f₂) (hc : constantCoeff f₁ = constantCoeff f₂)
    (hs : ∃ g : K⟦X⟧, (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0 =
      HahnSeries.ofPowerSeries ℤ K g)
    (hd : ∃ g : K⟦X⟧, (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xRep 0 =
      HahnSeries.ofPowerSeries ℤ K g) :
    3 * constantCoeff f₁ ^ 2 + constantCoeff A = 0 ∧
      constantCoeff f₁ ^ 3 + constantCoeff A * constantCoeff f₁ + constantCoeff B = 0 := by
  obtain ⟨U, hU⟩ := hs
  obtain ⟨U', hU'⟩ := hd
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx] at hU
  rw [Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx] at hU'
  simp only [Matrix.cons_val_zero, ha₁, ha₂, ha₃] at hU hU'
  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [Affine.equation_iff, ha₁, ha₂, ha₃, w350645, w720244] at e₁ e₂
  have w579870 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  subst hf₁ hf₂
  set ι := HahnSeries.ofPowerSeries ℤ K with hι
  have hinj : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  have hy₁ : y₁ ^ 2 = ι (f₁ ^ 3 + A * f₁ + B) := by
    simp only [map_add, map_mul, map_pow]
    linear_combination e₁
  have hy₂ : y₂ ^ 2 = ι (f₂ ^ 3 + A * f₂ + B) := by
    simp only [map_add, map_mul, map_pow]
    linear_combination e₂
  obtain ⟨g₁, rfl⟩ := w209418 hy₁
  obtain ⟨g₂, rfl⟩ := w209418 hy₂
  have hℓ : ((ι g₁ - ι g₂) / (ι f₁ - ι f₂)) ^ 2 = ι (U + f₁ + f₂) := by
    rw [map_add, map_add, ← hU]
    field_simp
    ring
  have w534591 : ((ι g₁ + ι g₂) / (ι f₁ - ι f₂)) ^ 2 = ι (U' + f₁ + f₂) := by
    rw [map_add, map_add, ← hU']
    field_simp
    ring
  obtain ⟨L, hL⟩ := w209418 hℓ
  obtain ⟨L', hL'⟩ := w209418 w534591
  have w546845 : ι L * (ι f₁ - ι f₂) = ι g₁ - ι g₂ := by
    rw [← hL, div_mul_cancel₀ _ w579870]
  have w982747 : ι L' * (ι f₁ - ι f₂) = ι g₁ + ι g₂ := by
    rw [← hL', div_mul_cancel₀ _ w579870]
  have w728137 : (ι L * ι L' * (ι f₁ - ι f₂) -
      (ι f₁ ^ 2 + ι f₁ * ι f₂ + ι f₂ ^ 2 + ι A)) * (ι f₁ - ι f₂) = 0 := by
    linear_combination (ι L' * (ι f₁ - ι f₂)) * w546845 + (ι g₁ - ι g₂) * w982747 + e₁ - e₂
  have w689457 := (mul_eq_zero.mp w728137).resolve_right w579870
  have p₁ : L * (f₁ - f₂) = g₁ - g₂ := hinj (by simpa [map_mul, map_sub] using w546845)
  have p₂ : L' * (f₁ - f₂) = g₁ + g₂ := hinj (by simpa [map_mul, map_sub, map_add] using w982747)
  have p₃ : L * L' * (f₁ - f₂) = f₁ ^ 2 + f₁ * f₂ + f₂ ^ 2 + A := by
    apply hinj
    simp only [map_mul, map_sub, map_add, map_pow]
    linear_combination w689457
  have p₄ : g₁ ^ 2 = f₁ ^ 3 + A * f₁ + B := hinj (by rw [map_pow]; exact hy₁)
  have c₁ := congrArg constantCoeff p₁
  have c₂ := congrArg constantCoeff p₂
  have c₃ := congrArg constantCoeff p₃
  have c₄ := congrArg constantCoeff p₄
  simp only [map_mul, map_sub, map_add, map_pow, hc, sub_self, mul_zero] at c₁ c₂ c₃ c₄
  have hg : constantCoeff g₁ = 0 := by
    have h2 : (2 : K) * constantCoeff g₁ = 0 := by linear_combination -c₁ - c₂
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hg] at c₄
  constructor
  · rw [hc]
    linear_combination -c₃
  · rw [hc]
    linear_combination -c₄

open Classical in
private lemma w553602 {K : Type} [Field K] [CharZero K] (j₀ : ℤ)
    (hj : j₀ = 1728 ∨ j₀ = 0) {x₁ y₁ x₂ y₂ : LaurentSeries K}
    (h₁ : (w529820 K j₀).toAffine.Nonsingular x₁ y₁)
    (h₂ : (w529820 K j₀).toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) (f₁ f₂ : K⟦X⟧)
    (hf₁ : x₁ = HahnSeries.ofPowerSeries ℤ K f₁) (hf₂ : x₂ = HahnSeries.ofPowerSeries ℤ K f₂)
    (hc : constantCoeff f₁ = constantCoeff f₂)
    (hs : ∃ g : K⟦X⟧, (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0 =
      HahnSeries.ofPowerSeries ℤ K g)
    (hd : ∃ g : K⟦X⟧, (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xRep 0 =
      HahnSeries.ofPowerSeries ℤ K g) : False := by
  rcases hj with rfl | rfl
  · obtain ⟨h3, h4⟩ := w659184 (w529820 K 1728) (-27) (-54 * X)
      (by simp [w529820, w362772]) (by simp [w529820, w362772])
      (by simp [w529820, w362772])
      (by simp only [w529820, w362772, ↓reduceIte, map_neg, map_ofNat])
      (by simp only [w529820, w362772, ↓reduceIte, map_neg, map_mul, map_ofNat,
        HahnSeries.ofPowerSeries_X]) h₁ h₂ hx f₁ f₂ hf₁ hf₂ hc hs hd
    simp only [map_neg, map_mul, map_ofNat, constantCoeff_X, mul_zero, add_zero] at h3 h4
    have h5 : constantCoeff f₁ * (-18 : K) = 0 := by
      linear_combination h4 - (constantCoeff f₁ / 3) * h3
    have w911673 : constantCoeff f₁ = 0 :=
      (mul_eq_zero.mp h5).resolve_right (by norm_num)
    rw [w911673] at h3
    norm_num at h3
  · obtain ⟨h3, h4⟩ := w659184 (w529820 K 0) (-27 * X) (-54)
      (by simp [w529820, w362772]) (by simp [w529820, w362772])
      (by simp [w529820, w362772])
      (by simp only [w529820, w362772, map_neg, map_mul, map_ofNat,
        HahnSeries.ofPowerSeries_X]; norm_num)
      (by simp only [w529820, w362772, map_neg, map_ofNat]; norm_num)
      h₁ h₂ hx f₁ f₂ hf₁ hf₂ hc hs hd
    simp only [map_neg, map_mul, map_ofNat, constantCoeff_X, mul_zero, add_zero,
      zero_mul] at h3 h4
    have w911673 : constantCoeff f₁ = 0 := by
      have h7 : constantCoeff f₁ ^ 2 = 0 := by
        have w376869 : (3 : K) * constantCoeff f₁ ^ 2 = 0 := by linear_combination h3
        exact (mul_eq_zero.mp w376869).resolve_left (by norm_num)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h7
    rw [w911673] at h4
    norm_num at h4

open Classical in
private lemma w362831 (hD : w231652) {K : Type} [Field K]
    [CharZero K] (j₀ : ℤ) (hj : j₀ = 1728 ∨ j₀ = 0) (p : ℕ) (hp : p.Prime) (w729210 : 5 ≤ p)
    (P Q : (w529820 K j₀).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (hpP : p • P = 0)
    (hpQ : p • Q = 0) (f g : K⟦X⟧) (hf : P.xRep 0 = HahnSeries.ofPowerSeries ℤ K f)
    (hg : Q.xRep 0 = HahnSeries.ofPowerSeries ℤ K g) (hfg : constantCoeff f = constantCoeff g) :
    P = Q ∨ P = -Q := by
  by_contra w713276
  rw [not_or] at w713276
  obtain ⟨hPQ, w768945⟩ := w713276
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · exact hP rfl
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact hQ rfl
  have hx : x₁ ≠ x₂ := by
    intro hx
    have hr : (Affine.Point.some x₁ y₁ h₁).xRep = (Affine.Point.some x₂ y₂ h₂).xRep := by
      rw [Affine.Point.xRep_some, Affine.Point.xRep_some, hx]
    rcases Affine.Point.xRep_eq_xRep_iff.mp hr with h | h
    exacts [hPQ h, w768945 h]
  have hf₁ : x₁ = HahnSeries.ofPowerSeries ℤ K f := by
    simpa [Affine.Point.xRep_some] using hf
  have hf₂ : x₂ = HahnSeries.ofPowerSeries ℤ K g := by
    simpa [Affine.Point.xRep_some] using hg
  refine w553602 j₀ hj h₁ h₂ hx f g hf₁ hf₂ hfg ?_ ?_
  · refine w102821 hD j₀ p hp w729210 _ (fun h0 => w768945 ?_) ?_
    · exact eq_neg_of_add_eq_zero_left h0
    · rw [smul_add, hpP, hpQ, add_zero]
  · refine w102821 hD j₀ p hp w729210 _ (fun h0 => hPQ (sub_eq_zero.mp h0)) ?_
    rw [smul_sub, hpP, hpQ, sub_zero]

open Classical in
theorem w797389 : w871115 := by
  intro _ hD K _ _ p j₀ a b l θ T x₁ w777010 hp w729210 w691869 hT hx₁ w250994 hcst w264725
  have hj : (j₀ = 1728 ∧ θ ^ 2 + 1 = 0) ∨ (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) := by
    rcases w691869.1 with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1⟩
  have hj' : j₀ = 1728 ∨ j₀ = 0 := hj.imp And.left And.left
  obtain ⟨J, w513829⟩ := w216779 j₀ p T w264725
  refine ⟨J, w513829, ?_⟩
  have hc0 : w334912 j₀ θ ≠ 0 := by
    unfold w334912
    rcases hj with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp [h1]
    · have h3 : j₀ ≠ 1728 := by rw [h1]; norm_num
      simp only [h3, ↓reduceIte]
      rintro rfl
      norm_num at h2
  obtain ⟨σ, hσ⟩ := w606108 _ hc0
  obtain ⟨h₁, h₂, h₃, hα, hαβ, w003421, h₄, h₆⟩ := w122052 j₀ θ hj σ hσ
  obtain ⟨ψ, hψ⟩ := w005441 _ σ _ _ h₁ h₂ h₃ hα hαβ h₄ h₆
  have w404670 : T ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hT
    exact hp.one_lt.ne hT
  have w532320 : ∀ k ∈ Finset.Ico 1 p, k • T ≠ 0 := by
    intro k hk h0
    rw [Finset.mem_Ico] at hk
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hT] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have w680781 : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero ψ).mpr fun P hP => ?_
    by_contra h
    exact (hψ P h).1 hP
  have w101686 : addOrderOf (ψ T) = p := by rw [addOrderOf_injective ψ w680781, hT]
  have w180663 : l • T ≠ 0 := by
    intro h0
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hT] at hd
    have hd' : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast hd
    have h2 : (p : ℤ) ∣ (l : ℤ) ^ 2 := dvd_pow hd' two_ne_zero
    have h1 : (p : ℤ) ∣ 1 := by
      rcases w691869.1 with h | h
      · exact (dvd_add_right h2).mp h.2.2.2
      · exact (dvd_add_right (dvd_add h2 hd')).mp h.2.2.2
    have hp1 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
    exact hp.one_lt.ne' (by exact_mod_cast hp1)
  have w618899 : p • (l • T) = 0 := by rw [smul_comm, ← hT, addOrderOf_nsmul_eq_zero, smul_zero]
  have w171116 : p • ψ T = 0 := by rw [← w101686, addOrderOf_nsmul_eq_zero]
  have hr : constantCoeff (rescale (w334912 j₀ θ) x₁) = constantCoeff x₁ := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      pow_zero, one_mul]
  have w571236 : (ψ T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (if j₀ = 1728 then
      -rescale (w334912 j₀ θ) x₁ else C θ * rescale (w334912 j₀ θ) x₁) := by
    rw [(hψ T w404670).2, hx₁, hσ]
    unfold w159246
    split_ifs <;> simp
  have w615540 : constantCoeff (if j₀ = 1728 then -rescale (w334912 j₀ θ) x₁ else
      C θ * rescale (w334912 j₀ θ) x₁) = constantCoeff w777010 := by
    rw [hcst]
    unfold w551388
    split_ifs <;> simp [hr]
  have hmem : ψ T ∈ AddSubgroup.zmultiples T := by
    rcases w362831 hD j₀ hj' p hp w729210 (ψ T) (l • T) (hψ T w404670).1 w180663 w171116
      w618899 _ w777010 w571236 w250994 w615540 with h | h
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨l, by rw [h, natCast_zsmul]⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(l : ℤ), by rw [h, neg_smul, natCast_zsmul]⟩
  have w094685 := w876149 _ hp hT w101686 hmem
  have w423175 : w213862 (w529820 K j₀) p (ψ T) =
      σ (w213862 (w529820 K j₀) p T) := by
    refine w509725 _ σ _ h₁ h₂ h₃ w003421 h₄ h₆ p T (ψ T) fun k hk => ?_
    rw [← map_nsmul, (hψ _ (w532320 k hk)).2]
  rw [w513829, hσ] at w423175
  rw [w513829] at w094685
  exact HahnSeries.ofPowerSeries_injective (w423175.symm.trans w094685)

end w387988
