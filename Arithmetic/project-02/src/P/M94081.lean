import P.M39371
import P.M37035

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField v746865

section w262670
variable {E E₁ : Type} [Field E] [NumberField E] [Field E₁] [NumberField E₁] [Algebra E E₁]

private theorem w801546 (v : FinitePlace E) :
    ∃ v₁ : FinitePlace E₁, v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 E) (𝓞 E₁)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨P, hP, w577635⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 E₁)
    v.maximalIdeal.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have w713276 : P ≠ ⊥ := by
    rintro rfl
    apply v.maximalIdeal.ne_bot
    rw [← w577635]
    exact Ideal.comap_bot_of_injective _ hinj
  refine ⟨FinitePlace.mk ⟨P, hP, w713276⟩, ?_⟩
  rw [FinitePlace.maximalIdeal_mk]
  exact w577635

private theorem w740797 {F : Type} [Field F] [NumberField F] [Algebra F E] [Algebra F E₁]
    [IsScalarTower F E E₁] (S : Set (FinitePlace F)) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) (w573381 : v ∉ v834982 E S) :
    v₁ ∉ v834982 E₁ S := by
  rintro ⟨w, hw, hw'⟩
  exact w573381 ⟨w, hw, by rw [← h, Ideal.under_under]; exact hw'⟩

private theorem w687332 (hR : v476997) (v : FinitePlace E) (v₁ : FinitePlace E₁)
    (h : v₁.maximalIdeal.asIdeal.under (𝓞 E) = v.maximalIdeal.asIdeal) :
    ∃ k : ℕ, 0 < k ∧ ∀ y : E, v₁ (algebraMap E E₁ y) = v y ^ k := by
  obtain ⟨w, k, hk, ⟨w', hw', hw⟩, w462571⟩ := (hR E₁ v₁).2 E
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  obtain rfl : w' = v :=
    (FinitePlace.maximalIdeal_inj _ _).1 (IsDedekindDomain.HeightOneSpectrum.ext (hw.symm.trans h))
  exact ⟨k, hk, w462571⟩
end w262670

section Integers
variable {L : Type} [Field L] [NumberField L]

private def w588923 (v : FinitePlace L) : ValuationSubring L where
  carrier := {y | v y ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' y := by
    by_cases h : v y ≤ 1
    · exact Or.inl h
    · right
      show v y⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

private theorem w748942 (v : FinitePlace L) (y : L) : y ∈ w588923 v ↔ v y ≤ 1 := Iff.rfl

private theorem w176473 (v : FinitePlace L) (y : L) :
    (w588923 v).valuation y = 1 ↔ v y = 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hO : ∀ t, (w588923 v).valuation t ≤ 1 ↔ v t ≤ 1 := fun t =>
    ((w588923 v).valuation_le_one_iff t).trans (w748942 v t)
  constructor
  · intro h
    have h1 : v y ≤ 1 := (hO y).1 h.le
    have h2 : v y⁻¹ ≤ 1 := (hO y⁻¹).1 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    have hmul : v y * v y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
    calc (1 : ℝ) = v y * v y⁻¹ := hmul.symm
      _ ≤ v y * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = v y := mul_one _
  · intro h
    have h1 := (hO y).2 h.le
    have h2 := (hO y⁻¹).2 (by rw [map_inv₀, h, inv_one])
    refine le_antisymm h1 ?_
    calc (1 : _) = (w588923 v).valuation y * (w588923 v).valuation y⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      _ ≤ (w588923 v).valuation y * 1 := by gcongr
      _ = _ := mul_one _
end Integers

theorem w342917 : w158839 := by
  intro _ w335322 w208019 w930774 Q F E _ _ _ _ _ x x' S hL hM hG v w573381 hW
  obtain ⟨w575759, w123464, E₁, _, _, _, _, _, _, ν, hν, hx⟩ := hM
  obtain ⟨v₁, hv₁⟩ := w801546 (E₁ := E₁) v
  obtain ⟨k, hk, w462571⟩ := w687332 w208019 v v₁ hv₁
  have w833210 := w740797 S v v₁ hv₁ w573381
  set ρ := algebraMap E E₁ with hρ
  have w048440 : v₁ (Q.W : E₁) = 1 := by rw [← map_natCast ρ, w462571, hW, one_pow]
  obtain ⟨-, -, hS⟩ := w335322 Q E E₁ ρ x' ν hL w575759 hν
  obtain ⟨hsplit, -, -⟩ := hS w123464
  have w780612 : algebraMap F E₁ ∘ x = Q.v563462 ν (ρ ∘ x') := hx
  rw [← w780612] at hsplit
  obtain ⟨μ, hμ, z₁, hz₁, hint, hδ, w789555⟩ := hG E₁ hsplit v₁ w833210 w048440
  set μ' := algebraMap F E₁ μ * ν with w572188
  have hμ' : μ' ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hμ) hν
  have w269974 : algebraMap F E₁ ∘ Q.v563462 μ x = Q.v563462 μ' (ρ ∘ x') := by
    funext q
    have hq := congrFun w780612 q
    simp only [Function.comp_apply, System.v563462] at hq ⊢
    rw [map_mul, map_zpow₀, hq, w572188, mul_zpow, mul_assoc]
  rw [w269974] at hz₁
  obtain ⟨w335891, -, hS₁⟩ := w335322 Q E E₁ ρ x' μ' hL w575759 hμ'
  obtain ⟨-, w694793, -⟩ := hS₁ w123464
  rw [w694793] at hz₁
  obtain ⟨z, hz, rfl⟩ := hz₁
  set O := w588923 v₁
  have w107972 : ∀ y, O.valuation y = 1 ↔ v₁ y = 1 := w176473 v₁
  obtain ⟨⟨p, hpd, hp1⟩, hunit⟩ := hL.unit E₁ _ O w335891 ((w107972 _).2 w048440) _
    (by rw [w694793]; exact ⟨z, hz, rfl⟩)
    (fun q => (w748942 v₁ _).2 (hint q)) (by obtain ⟨l, hl⟩ := hδ; exact ⟨l, (w107972 _).2 hl⟩)
  rw [w107972] at hp1
  simp only at hp1 hint w789555 hunit
  have hwp : 0 < Q.wt p := hL.weights.2.2 p hpd
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Q.wt p = n := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hwp.le).symm⟩
  have w143865 : n ≠ 0 := by rintro rfl; simp at hn; omega
  have w865778 : v₁ (n : E₁) = 1 := by
    have hdvd : (n : ℤ) ∣ (Q.W : ℤ) := hn ▸ hL.weights.2.1 p hwp.ne'
    obtain ⟨m, hm⟩ := Int.natCast_dvd_natCast.1 hdvd
    have hna : IsNonarchimedean (v₁ : E₁ → ℝ) := FinitePlace.add_le v₁
    have h1 : v₁ (n : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    have h2 : v₁ (m : E₁) ≤ 1 := hna.apply_natCast_le_one (by simp) (by simp)
    rw [hm, Nat.cast_mul, map_mul] at w048440
    refine le_antisymm h1 ?_
    by_contra hle
    have hlt := lt_of_not_ge hle
    have : v₁ (n : E₁) * v₁ (m : E₁) < 1 := by
      calc v₁ (n : E₁) * v₁ (m : E₁) ≤ v₁ (n : E₁) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ < 1 := by rw [mul_one]; exact hlt
    linarith
  refine ⟨z, hz, p, hpd, fun h0 => ?_, fun a ha => ?_⟩
  · rw [System.v563462, Function.comp_apply, h0, map_zero, mul_zero, map_zero] at hp1
    exact zero_ne_one hp1
  set η := μ' * ρ a with w978582
  have w799375 : η ^ n = Q.v563462 μ' (ρ ∘ z.2) p := by
    rw [System.v563462, Function.comp_apply, ← ha, hn, zpow_natCast, zpow_natCast, w978582, mul_pow, map_pow]
  have w387727 : v₁ η = 1 := by
    have h := hp1
    rw [← w799375, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg (by positivity) w143865).1 h
  have w458178 : η ≠ 0 := fun h => by simp [h] at w387727
  have w538380 : ρ a ≠ 0 := by
    intro h; apply w458178; rw [w978582, h, mul_zero]
  have hz' : ρ ∘ Q.v563462 a⁻¹ z.2 = Q.v563462 η⁻¹ (Q.v563462 μ' (ρ ∘ z.2)) := by
    funext q
    simp only [Function.comp_apply, System.v563462, map_mul, map_zpow₀, map_inv₀]
    rw [w978582, ← mul_assoc, ← mul_zpow]
    congr 2
    field_simp
  obtain ⟨l, hl⟩ := hunit η⁻¹ ((w107972 _).2 (by rw [map_inv₀, w387727, inv_one]))
  rw [w107972] at hl
  have w052054 : ∀ q, v₁ (Q.v563462 η⁻¹ (Q.v563462 μ' (ρ ∘ z.2)) q) = v₁ (Q.v563462 μ' (ρ ∘ z.2) q) := by
    intro q
    show v₁ (η⁻¹ ^ Q.wt q * Q.v563462 μ' (ρ ∘ z.2) q) = _
    rw [map_mul, map_zpow₀, map_inv₀, w387727, inv_one, one_zpow, one_mul]
  refine ⟨fun q => ?_, ⟨l, ?_⟩, ?_⟩
  · have h1 : v₁ (ρ (Q.v563462 a⁻¹ z.2 q)) ≤ 1 := by
      rw [show ρ (Q.v563462 a⁻¹ z.2 q) = (ρ ∘ Q.v563462 a⁻¹ z.2) q from rfl, hz', w052054]
      exact hint q
    rw [w462571] at h1
    exact (pow_le_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  · have h1 : v₁ (ρ (aeval (Q.v563462 a⁻¹ z.2) (Q.δ z.1 l))) = 1 := by
      rw [hρ, ← MvPolynomial.aeval_algebraMap_apply, ← hρ, hz']
      exact hl
    rw [w462571] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hk.ne').1 h1
  have hc : Q.v563462 μ' (ρ ∘ z.2) p ∈ IntermediateField.adjoin F (Set.range (Q.v563462 μ' (ρ ∘ z.2))) :=
    IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
  have hT : w741585 F v₁ (insert η (Set.range (Q.v563462 μ' (ρ ∘ z.2)))) := by
    refine w930774 F E₁ v₁ _ η (Polynomial.X ^ n - Polynomial.C (Q.v563462 μ' (ρ ∘ z.2) p)) w789555
      (Polynomial.monic_X_pow_sub_C _ w143865) (fun i => ?_) ?_ ?_
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) w143865
      · rw [sub_zero]
        exact ⟨one_mem _, by rw [map_one]⟩
      · rw [zero_sub]
        exact ⟨neg_mem hc, by rw [map_neg_eq_map, hp1]⟩
      · rw [sub_zero]
        exact ⟨zero_mem _, by rw [map_zero]; exact zero_le_one⟩
    · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, w799375, sub_self]
    · rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow, w387727, one_pow,
        mul_one, w865778]
  intro b hb
  have w523214 : η ∈ IntermediateField.adjoin F (insert η (Set.range (Q.v563462 μ' (ρ ∘ z.2)))) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hμ0 : algebraMap F E₁ μ ≠ 0 := (map_ne_zero _).2 hμ
  have w428092 : IsScalarTower.toAlgHom F E E₁ b ∈
      IntermediateField.adjoin F (insert η (Set.range (Q.v563462 μ' (ρ ∘ z.2)))) := by
    have hb' : IsScalarTower.toAlgHom F E E₁ b ∈ (IntermediateField.adjoin F
        (Set.range (Fin.append (Q.v563462 a⁻¹ x') (Q.v563462 a⁻¹ z.2)))).map (IsScalarTower.toAlgHom F E E₁) :=
      ⟨b, hb, rfl⟩
    rw [IntermediateField.adjoin_map] at hb'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hb'
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · rw [Fin.append_left]
      have hq := congrFun w780612 q
      simp only [Function.comp_apply, System.v563462] at hq
      have w845003 : IsScalarTower.toAlgHom F E E₁ (Q.v563462 a⁻¹ x' q) =
          η⁻¹ ^ Q.wt q * algebraMap F E₁ (μ ^ Q.wt q * x q) := by
        rw [IsScalarTower.toAlgHom_apply, System.v563462, map_mul, map_mul, map_zpow₀, map_zpow₀, ← hρ, hq, map_inv₀,
          ← mul_assoc, ← mul_assoc, ← mul_zpow, ← mul_zpow]
        congr 2
        rw [w978582, w572188]
        field_simp
      rw [w845003]
      exact mul_mem (zpow_mem (inv_mem w523214) _) (IntermediateField.algebraMap_mem _ _)
    · rw [Fin.append_right]
      have w058873 : IsScalarTower.toAlgHom F E E₁ (Q.v563462 a⁻¹ z.2 q) = Q.v563462 η⁻¹ (Q.v563462 μ' (ρ ∘ z.2)) q := by
        rw [IsScalarTower.toAlgHom_apply, ← hρ]
        exact congrFun hz' q
      rw [w058873]
      show η⁻¹ ^ Q.wt q * Q.v563462 μ' (ρ ∘ z.2) q ∈ _
      exact mul_mem (zpow_mem (inv_mem w523214) _)
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨q, rfl⟩))
  obtain ⟨c, hc⟩ := hT _ w428092
  refine ⟨c, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply F E E₁, ← hρ, w462571, w462571] at hc
  exact (pow_left_inj₀ (by positivity) (by positivity) hk.ne').1 hc

end w439130.w705092.Cone
