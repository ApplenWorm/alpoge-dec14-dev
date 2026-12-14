import P.M16488

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial NumberField w820376.w552837

namespace w682096

theorem w248803 {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval γ f) =
      MvPolynomial.eval (fun l => PowerSeries.constantCoeff (γ l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem w230810 {d : ℕ} (γ : Fin d → PowerSeries ℚ) (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.eval (fun l => PowerSeries.constantCoeff (γ l)) (MvPolynomial.pderiv l f) *
        PowerSeries.coeff 1 (γ l) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero]
    simp [hp, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, mul_comm]
    simp only [mul_add, Finset.sum_add_distrib, apply_ite (MvPolynomial.eval _), map_zero, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

theorem w538215 (hS : w874400) {L : Type} [Field L] [CharZero L] {d : ℕ} {t u : Fin d → ℚ}
    {γ : Fin d → PowerSeries ℚ} (hγ : w650034 t u γ) {s : PowerSeries L}
    (hs : s ∈ w488361 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l))) :
    ∃ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ PowerSeries.coeff 0 s = (MvPolynomial.eval t f : L) ∧
        w285178 s = (w481404 t u f : L) := by
  have h₁ := hS.1 _ _ (PowerSeries.map (algebraMap ℚ L)).toRatAlgHom d γ
  have h₂ := hS.1 (MvPolynomial (Fin d) ℚ) (PowerSeries ℚ) (MvPolynomial.aeval γ) d MvPolynomial.X
  have hX : ⇑(MvPolynomial.aeval γ) ∘ (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ) = γ :=
    funext fun l => MvPolynomial.aeval_X γ l
  rw [hX] at h₂
  have hγ' : ((PowerSeries.map (algebraMap ℚ L)).toRatAlgHom ∘ γ) =
      fun l => PowerSeries.map (algebraMap ℚ L) (γ l) := rfl
  rw [← hγ', h₁] at hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hs
  have hs₁ := hs₀
  rw [h₂] at hs₁
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hs₁
  have hc : ∀ l, PowerSeries.constantCoeff (γ l) = t l := fun l => by simpa using (hγ.1 l).1
  have hu : ∀ l, PowerSeries.coeff 1 (γ l) = u l := fun l => (hγ.1 l).2
  have hc' : (fun l => PowerSeries.constantCoeff (γ l)) = t := funext hc
  have w918091 : PowerSeries.coeff 0 (MvPolynomial.aeval γ f) = MvPolynomial.eval t f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, w248803, hc']
  have w860464 : PowerSeries.coeff 1 (MvPolynomial.aeval γ f) =
      ∑ l, MvPolynomial.eval t (MvPolynomial.pderiv l f) * u l := by
    rw [w230810, hc']
    simp only [hu]
  have hm : ∀ n, PowerSeries.coeff n ((PowerSeries.map (algebraMap ℚ L)).toRatAlgHom
      (MvPolynomial.aeval γ f)) = algebraMap ℚ L (PowerSeries.coeff n (MvPolynomial.aeval γ f)) :=
      fun n => PowerSeries.coeff_map _ _ _
  refine ⟨f, hf, fun h0 => ?_, ?_, ?_⟩
  · rw [hm, w918091, map_eq_zero_iff _ (algebraMap ℚ L).injective] at h0
    rw [hγ.2 _ hs₀ (w918091.trans h0), map_zero]
  · rw [hm, w918091, eq_ratCast]
  · rw [w285178, hm, hm, w918091, w860464, eq_ratCast, eq_ratCast, w481404, Rat.cast_div]

theorem w881138 {R : Type} [CommRing R] [IsDomain R] {d : ℕ} (a : Fin d → R) :
    (∏ i, (X - C (a i))).Monic ∧ (∏ i, (X - C (a i))).natDegree = d ∧
      ∀ i, (∏ j, (X - C (a j))).eval (a i) = 0 := by
  refine ⟨monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i), ?_, fun i => ?_⟩
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (a i)]
    simp
  · rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem w253821 {R : Type} [CommRing R] {d : ℕ} (a : Fin d → R) :
    (-1) ^ d * (∏ i, (X - C (a i))).comp (1 - X) = ∏ i, (X - C (1 - a i)) := by
  rw [prod_comp]
  have : ((-1) ^ d : R[X]) = ∏ _i : Fin d, (-1) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [sub_comp, X_comp, C_comp, map_sub, map_one]
  ring

theorem v883496 (hE : w860468) {F : Type} [Field F] [NumberField F]
    (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
      (w' : AbsoluteValue L ℝ), (∀ z, w' (ι z) = w z) ∧ (IsNonarchimedean w' ∨ w 2 = 2) := by
  rcases hw with hw | ⟨τ, hτ⟩
  · obtain ⟨L, i₁, i₂, i₃, ι, w', hw', h⟩ := hE F w hw
    exact ⟨L, i₁, i₂, i₃, ι, w', h, Or.inl hw'⟩
  · refine ⟨ℂ, inferInstance, inferInstance, inferInstance, τ, NormedField.toAbsoluteValue ℂ,
      fun z => ?_, Or.inr ?_⟩
    · rw [NormedField.toAbsoluteValue_apply, hτ]
    · rw [hτ, map_ofNat]
      norm_num

theorem w483221 (hS : w874400) (hA : w735179) (hR : w704203) (hT : w202056)
    {F : Type} [Field F] [NumberField F] (w : AbsoluteValue F ℝ) {d : ℕ} (x₀ : F) (u : Fin d → ℚ)
    (γ : Fin d → PowerSeries ℚ) (hd : Module.finrank ℚ F = d) (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1)
    (w691869 : w650034 (w759676.w913974 d x₀) u γ) {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    (ι : F →+* L)
    (w' : AbsoluteValue L ℝ) (w855606 : ∀ z, w' (ι z) = w z) (hna : IsNonarchimedean w' ∨ w 2 = 2)
    (w463900 : ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (w481404 (w759676.w913974 d x₀) u f : F) ≤ 1) :
    w (w552837.v739766 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 -
        x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → (∀ z : ℚ, w z = padicNorm q z) → w (w552837.v739766 x₀ u) ≤
      min (w x₀) (w (1 - x₀)) ∧ ∀ ρ : ℚ, padicNorm q ρ ≤ 1 →
        (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
            MvPolynomial.eval (w759676.w913974 d x₀) f ≠ 0 →
        padicNorm q (w481404 (w759676.w913974 d x₀) u f - ρ * padicValRat q
        (MvPolynomial.eval (w759676.w913974 d x₀) f)) < 1) → w x₀ = 1 → w (w552837.v739766 x₀ u) <
            1 := by
  have hcard : Fintype.card (F →ₐ[ℚ] L) = d := (AlgHom.card ℚ F L).trans hd
  obtain ⟨η, hη, w528013⟩ := hA F L d x₀ (Fintype.equivFinOfCardEq hcard).symm u γ hd w691869
  set i₀ := Fintype.equivFinOfCardEq hcard ι.toRatAlgHom
  have hσ : ∀ z, (Fintype.equivFinOfCardEq hcard).symm i₀ z = ι z := fun z => by simp [i₀]
  have w458178 : PowerSeries.coeff 0 (η i₀) = ι x₀ := by rw [(w528013 i₀).1, hσ]
  have w387727 : PowerSeries.coeff 1 (η i₀) = ι (w552837.v739766 x₀ u) := by rw [(w528013 i₀).2, hσ]
  have hsym : ∀ s ∈ w488361 (fun l => PowerSeries.map (algebraMap ℚ L) (γ l)),
      (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w' (w285178 s) ≤ 1 := by
    intro s hs
    obtain ⟨f, hf, h0, -, hj⟩ := w538215 hS w691869 hs
    refine ⟨h0, ?_⟩
    rw [hj, ← map_ratCast ι, w855606]
    exact w463900 f hf
  obtain ⟨hm₁, hn₁, he₁⟩ := w881138 η
  obtain ⟨hm₂, hn₂, he₂⟩ := w881138 fun i => 1 - η i
  rw [← hη] at hm₁ hn₁ he₁
  rw [← w253821, ← hη] at hm₂ hn₂ he₂
  have w874072 := fun s hs => hsym s (List.mem_append_left _ hs)
  have w609720 := fun s hs => hsym s (List.mem_append_right _ hs)
  have hy0 : PowerSeries.coeff 0 (1 - η i₀) = ι (1 - x₀) := by
    have h : PowerSeries.constantCoeff (η i₀) = ι x₀ := by simpa using w458178
    simp [h]
  have hy1 : PowerSeries.coeff 1 (1 - η i₀) = -ι (w552837.v739766 x₀ u) := by
    simp [w387727, PowerSeries.coeff_one]
  have hx : η i₀ ≠ 0 := fun h => hx0 (ι.injective (by rw [← w458178, h, map_zero, map_zero]))
  have hy : 1 - η i₀ ≠ 0 := fun h => sub_ne_zero.2 hx1.symm
      (ι.injective (by rw [← hy0, h, map_zero, map_zero]))
  have hj₁ : w' (w285178 (η i₀)) = w (w552837.v739766 x₀ u) / w x₀ := by
    rw [w285178, w458178, w387727, map_div₀, w855606, w855606]
  have hj₂ : w' (w285178 (1 - η i₀)) = w (w552837.v739766 x₀ u) / w (1 - x₀) := by
    rw [w285178, hy0, hy1, map_div₀, AbsoluteValue.map_neg, w855606, w855606]
  have hw0 : 0 < w x₀ := w.pos hx0
  have hw1 : 0 < w (1 - x₀) := w.pos (sub_ne_zero.2 hx1.symm)
  have hfac : w' (d.factorial : L) = w (d.factorial : F) := by rw [← map_natCast ι, w855606]
  refine ⟨?_, fun q hq w877104 hwq => ?_⟩
  · have h₁ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx w874072).1
    have h₂ := (hR L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) hy w609720).1
    rw [hj₁, hfac, div_le_iff₀ hw0] at h₁
    rw [hj₂, hfac, div_le_iff₀ hw1] at h₂
    exact (le_min h₁ h₂).trans_eq (mul_min_of_nonneg _ _ (by positivity)).symm
  have := Fact.mk hq
  have hQ : ∀ r : ℚ, w' (r : L) = padicNorm q r := fun r => by rw [← map_ratCast ι, w855606, hwq]
  have w828628 : IsNonarchimedean w' := by
    refine hna.resolve_right fun h2 => ?_
    have h := hQ 2
    rw [← map_ratCast ι, w855606, Rat.cast_ofNat, h2] at h
    have : padicNorm q ((2 : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat 2
    have : (2 : ℝ) ≤ 1 := by rw [h]; exact_mod_cast this
    norm_num at this
  have w659182 : w' (d.factorial : L) = 1 := by
    have h := hQ d.factorial
    rw [Rat.cast_natCast] at h
    rw [h, (padicNorm.nat_eq_one_iff _).2 fun h' => absurd ((hq.dvd_factorial).1 h') (not_le.2 w877104)]
    simp
  have t₁ := hT L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) w828628 w659182 w874072
  have t₂ := hT L w' d d _ (1 - η i₀) le_rfl hm₂ hn₂ (he₂ i₀) w828628 w659182 w609720
  rw [hj₁, div_le_one hw0] at t₁
  rw [hj₂, div_le_one hw1] at t₂
  refine ⟨le_min t₁ t₂, fun ρ hρ hcong w721737 => ?_⟩
  have w094685 : w' (q : L) = (q : ℝ)⁻¹ := by
    have h := hQ q
    rw [Rat.cast_natCast] at h
    rw [h, padicNorm.padicNorm_p_of_prime]
    push_cast
    rfl
  have w694965 : w' (ρ : L) ≤ 1 := by
    rw [hQ]
    exact_mod_cast hρ
  have hc : ∀ s ∈ w552837.v446644 d (v622635 fun l => PowerSeries.map (algebraMap ℚ L) (γ l)), s ≠ 0 →
      ∃ e : ℤ, w' (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧ w' (w285178 s - ρ * e) < 1 := by
    intro s hs hs0
    obtain ⟨f, hf, h0, hc0, hj⟩ := w538215 hS w691869 (List.mem_append_left _ hs)
    have w573381 : MvPolynomial.eval (w759676.w913974 d x₀) f ≠ 0 :=
        fun w573381 => hs0 (h0 (by rw [hc0, w573381, Rat.cast_zero]))
    refine ⟨padicValRat q (MvPolynomial.eval (w759676.w913974 d x₀) f), ?_, ?_⟩
    · rw [hc0, hQ, padicNorm.eq_zpow_of_nonzero w573381]
      push_cast
      rfl
    · have h := hQ (w481404 (w759676.w913974 d x₀) u f - ρ * padicValRat q
          (MvPolynomial.eval (w759676.w913974 d x₀) f))
      push_cast at h
      rw [hj, h]
      exact_mod_cast hcong f hf w573381
  obtain ⟨e, -, he0, he1⟩ := (hR L w' d d _ (η i₀) le_rfl hm₁ hn₁ (he₁ i₀) hx w874072).2 q ρ hq w877104
      w828628 w094685 w694965 hc
  rw [w458178, w855606, w721737] at he0
  have he : e = 0 := by
    have h := congrArg Real.log he0
    rw [Real.log_one, Real.log_rpow (by exact_mod_cast hq.pos)] at h
    have hlq : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
    have : (e : ℝ) = 0 := by
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact neg_eq_zero.1 h'
      · exact absurd h' hlq
    exact_mod_cast this
  rw [he, Rat.cast_zero, mul_zero, sub_zero, hj₁, w721737, div_one] at he1
  exact he1

end w682096

theorem w279121 : w682096 := by
  intro hS hA hR hT hE F _ _ w d x₀ u γ hd hx0 hx1 w691869 hw 𝒮 w463900
  obtain ⟨L, _, _, _, ι, w', w855606, hna⟩ := w682096.v883496 hE w hw
  exact w682096.w483221 hS hA hR hT w x₀ u γ hd hx0 hx1 w691869 ι w' w855606 hna w463900

end w403962.w820376.v625783
