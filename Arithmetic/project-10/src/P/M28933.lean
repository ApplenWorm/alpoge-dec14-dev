module
public import P.M26446

@[expose] public section

namespace w387988

open w351061 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace w473278

lemma w046475 {M N : ℕ} (hMN : M ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    γ ∈ Gamma0 M := by
  have h0 := Gamma1_in_Gamma0 N hγ
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod N) N] at h0
  rw [Gamma0_mem, CharP.intCast_eq_zero_iff (ZMod M) M]
  exact (Int.natCast_dvd_natCast.mpr hMN).trans h0

lemma w765254 (N : ℕ) : w851535 N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [w851535]

lemma w057253 (N : ℕ) :
    w851535 N * ModularGroup.S = ModularGroup.S * ModularGroup.T ^ (-(N : ℤ)) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S,
    ModularGroup.coe_T_zpow]
  simp only [w851535, Matrix.SpecialLinearGroup.coe_mk]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma w737015 (hE : w179665) {M N : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hM : 1 ≤ M) (hMN : M ∣ N) (hf : w669086 f a) (τ : ℍ) :
    w924160 a (w851535 N • τ) = w924160 a τ := by
  obtain ⟨-, -, hper, hlim⟩ := hE M f a hM hf
  have hg : w851535 N ∈ Gamma0 M := w046475 hMN (w765254 N)
  obtain ⟨l, hl⟩ := hlim ModularGroup.S
  have hT : Filter.Tendsto (fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') atImInfty atImInfty := by
    have w588651 : (UpperHalfPlane.im ∘ fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ') =
        UpperHalfPlane.im := by
      funext τ'
      rw [Function.comp_apply, modular_T_zpow_smul]
      simp
    rw [atImInfty, Filter.tendsto_comap_iff, w588651]
    exact Filter.tendsto_comap
  have hcomp : (fun τ' : ℍ => w924160 a (w851535 N • ModularGroup.S • τ')) =
      (fun τ' : ℍ => w924160 a (ModularGroup.S • τ')) ∘
        fun τ' : ℍ => ModularGroup.T ^ (-(N : ℤ)) • τ' := by
    funext τ'
    rw [Function.comp_apply, ← mul_smul, w057253, mul_smul]
  have h1 : Filter.Tendsto (fun τ' : ℍ => w924160 a (w851535 N • ModularGroup.S • τ') -
      w924160 a (ModularGroup.S • τ')) atImInfty (nhds (l - l)) := by
    refine Filter.Tendsto.sub ?_ hl
    rw [hcomp]
    exact hl.comp hT
  have hconst : ∀ τ' : ℍ, w924160 a (w851535 N • ModularGroup.S • τ') -
      w924160 a (ModularGroup.S • τ') = w924160 a (w851535 N • τ) - w924160 a τ :=
    fun τ' => hper _ hg _ _
  simp only [hconst, sub_self] at h1
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)

lemma w898950 (τ : ℍ) : Function.Periodic.qParam 1 (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ

lemma w015031 (hE : w179665) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : w669086 f a) (ha : a 1 = 1) (c : ℂ) :
    ({q | w944940 a q = c} ∩ Metric.ball 0 1).Countable := by
  obtain ⟨han, w197245, -, -⟩ := hE M f a hM hf
  rcases han.eqOn_or_eventually_ne_of_preconnected analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected with h | h
  · exfalso
    have w579418 : (f : ℍ → ℂ) = 0 := by
      funext τ
      have hd := w197245 1 τ
      have hc : (fun z : ℂ => w924160 a ((1 : SL(2, ℤ)) • ofComplex z)) = fun _ => c := by
        funext z
        exact h (w898950 _)
      rw [hc] at hd
      have h0 := hd.unique (hasDerivAt_const _ c)
      simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h0
    have h1 := hf 1
    rw [w579418, qExpansion_zero] at h1
    simp [ha] at h1
  · exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (isDiscrete_of_codiscreteWithin (s := {q | w944940 a q = c}) h)

lemma w245411 (hE : w179665) {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hf : w669086 f a) (ha : a 1 = 1) (σ : SL(2, ℤ)) {Z : Set ℂ}
    (w512847 : Z.Countable) : {τ : ℍ | w924160 a (σ • τ) ∈ Z}.Countable := by
  have hS : ({q | w944940 a q ∈ Z} ∩ Metric.ball 0 1).Countable := by
    have hU : {q | w944940 a q ∈ Z} ∩ Metric.ball 0 1 =
        ⋃ c ∈ Z, ({q | w944940 a q = c} ∩ Metric.ball 0 1) := by
      ext q
      simp
    rw [hU]
    exact w512847.biUnion fun c _ => w015031 hE hM hf ha c
  have hinj : Function.Injective fun z : ℂ => 2 * π * Complex.I * z / 1 := by
    intro z w h
    simpa [Real.pi_ne_zero, Complex.I_ne_zero] using h
  have hC : ((fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | w944940 a q ∈ Z} ∩ Metric.ball 0 1)).Countable :=
    ((hS.preimage_cexp).preimage hinj).preimage UpperHalfPlane.coe_injective
  have hsub : {τ : ℍ | w924160 a τ ∈ Z} ⊆ (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ)) ⁻¹'
      ({q | w944940 a q ∈ Z} ∩ Metric.ball 0 1) := fun τ hτ => ⟨hτ, w898950 τ⟩
  exact (hC.mono hsub).preimage (MulAction.injective σ)

lemma w187078 (hE : w179665) (hY : w775941) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ} (hM : 1 ≤ M)
    (hf : w669086 f a) (ha : a 1 = 1) {γ γ' : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hγ' : γ' ∈ Gamma0 M) (hl : w924160 a (γ • I) - w924160 a (γ' • I) ∉ L.lattice)
    (ρ : SL(2, ℤ)) :
    {τ : ℍ | w093789 W L (w924160 a ((γ * ρ) • τ)) =
      w093789 W L (w924160 a ((γ' * ρ) • τ))}.Countable := by
  obtain ⟨-, -, hper, -⟩ := hE M f a hM hf
  refine (w245411 hE hM hf ha (γ' * ρ) ((hY W L).2.2 _ hl)).mono ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  have key : w924160 a ((γ * ρ) • τ) =
      w924160 a ((γ' * ρ) • τ) + (w924160 a (γ • I) - w924160 a (γ' • I)) := by
    have h1 := hper γ hγ (ρ • τ) I
    have h2 := hper γ' hγ' (ρ • τ) I
    rw [mul_smul, mul_smul]
    linear_combination h1 - h2
  rwa [key] at hτ

lemma w635302 (hE : w179665) (hY : w775941) (hH : w932428)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hΔ : W.Δ ≠ 0) (hL : w266749 (W.map (Int.castRingHom ℂ)) L) (hM : 1 ≤ M)
    (hf : w669086 f a) (w462166 : w352087 W a) :
    w292935 fun τ => w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a τ) := by
  obtain ⟨han, -, -, -⟩ := hE M f a hM hf
  obtain ⟨b, hb⟩ := hH W L a hΔ hL w462166
  exact ⟨w093789 (W.map (Int.castRingHom ℂ)) L ∘ w944940 a, b,
    (hY _ L).1.comp_analyticOnNhd han, fun τ => rfl, hb⟩

end w473278

open w473278 in
theorem w611493 : w473278 := by
  intro w254772 w855251 w582620 hY hH hE
  obtain ⟨C, hC⟩ := w254772
  refine ⟨16 * |C|, ?_⟩
  intro W L M N f a hΔ hL hN hMN w462166 hf t δ hδ hinj
  have hM : 1 ≤ M := Nat.pos_of_dvd_of_pos hMN hN
  have ha : a 1 = 1 := w462166.2.1
  have w522544 : ∀ i, δ i ∈ Gamma0 M := fun i => w046475 hMN (hδ i)
  have w684996 := w635302 hE hY hH hΔ hL hM hf w462166
  have w233962 : ∀ τ : ℍ, w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a (w851535 N • τ)) =
      w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a τ) := fun τ => by
    rw [w737015 hE hM hMN hf τ]
  have w669869 : ∀ i j, i ≠ j → ∀ ρ : SL(2, ℤ),
      {τ : ℍ | w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a ((δ i * ρ) • τ)) =
        w093789 (W.map (Int.castRingHom ℂ)) L (w924160 a ((δ j * ρ) • τ))}.Countable :=
    fun i j hij ρ => w187078 hE hY hM hf ha (w522544 i) (w522544 j)
      (fun h => hij (hinj i j h)) ρ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w463900 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have w153639 : C * (N : ℝ) ^ 2 * Real.log (2 * N) ≤ |C| * (N : ℝ) ^ 2 * Real.log (2 * N) := by
    have hpos : 0 ≤ (N : ℝ) ^ 2 * Real.log (2 * N) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hpos
    linarith
  by_cases w443466 : 5 ≤ N
  · obtain ⟨w, w561134, w930082, w904190⟩ := w855251 N w443466
    obtain ⟨s, hs, w715668⟩ := w582620 N hN
    have hbound := hC N w _ hN w561134 w684996 (fun τ => w930082 _ (w765254 N) τ)
      w233962 (Fin t × s) (fun p => δ p.1 * p.2) ?_
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] at hbound
      have hs' : (N : ℝ) ^ 2 ≤ 8 * s.card := by exact_mod_cast hs
      have e1 : (t : ℝ) * N ^ 2 ≤ 8 * ((t : ℝ) * s.card) := by
        have := mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
        linarith
      have key : (t : ℝ) * N ^ 2 ≤ (8 * |C| * Real.log (2 * N)) * N ^ 2 := by linarith
      have ht := le_of_mul_le_mul_right key (by positivity)
      have := mul_nonneg (abs_nonneg C) w463900
      linarith
    · rintro ⟨i, σ⟩ ⟨j, σ'⟩ w713276
      by_cases hσ : σ = σ'
      · subst hσ
        have hij : i ≠ j := fun h => w713276 (by rw [h])
        exact (w669869 i j hij σ).mono fun τ hτ => hτ.2
      · have hρ : σ.1 * (σ'.1)⁻¹ ∉ Gamma1 N ∧ -(σ.1 * (σ'.1)⁻¹) ∉ Gamma1 N := by
          constructor
          · exact fun h => hσ (Subtype.ext (w715668 _ σ.2 _ σ'.2 (Or.inl h)))
          · exact fun h => hσ (Subtype.ext (w715668 _ σ.2 _ σ'.2 (Or.inr h)))
        refine ((w904190 _ hρ.1 hρ.2).preimage (MulAction.injective σ'.1)).mono fun τ hτ => ?_
        have h1 := hτ.1
        simp only [mul_smul, w930082 _ (hδ i), w930082 _ (hδ j)] at h1
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [mul_smul, inv_smul_smul]
        exact h1
  · have w880662 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hbound := hC N _ _ hN w684996 w684996 w233962 w233962 (Fin t) δ ?_
    · rw [Fintype.card_fin] at hbound
      have hsq : (N : ℝ) ^ 2 ≤ 16     := by nlinarith
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (abs_nonneg C) w463900)
      linarith
    · intro i j hij
      exact (w669869 i j hij 1).mono  fun τ hτ => by simpa using hτ.1

end w387988
