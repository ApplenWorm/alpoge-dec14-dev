import P.M42263

noncomputable section

namespace w439130.w285463



section w906504

open w705092 NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w598190 (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    w588337 σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [w588337, ENNReal.zero_rpow_of_pos h]

theorem w891449 [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, w713276⟩ := hT
  exact ⟨p, w713276, by rw [aeval_def]; exact hp⟩

theorem w389450 (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem w532694 [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ w801563 j ↔ ∃ f, Field.w096939 j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.w096939 j c ∧ Field.w096939 j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : w801563 j)
    (w063781 : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : w801563 j →+* ℂ //
        x.comp (algebraMap F (w801563 j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = w588337 σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : w801563 j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : w801563 j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : w801563 j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ w801563 j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (w801563 j).comap j
  have w597214 : ∀ f, Field.w096939 j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, w009678⟩ := hfr z
    exact ⟨⟨c * z, w597214 _ w009678⟩, ⟨c, w597214 _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] w801563 j := (j.comp B.val).codRestrict (w801563 j) fun f => f.2
  have w445336 : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have w540535 : φ₀ ∈ B := show j φ₀ ∈ w801563 j by rw [w063781]; exact φ.2
  have w579326 : ι ⟨φ₀, w540535⟩ = φ := Subtype.ext w063781
  have w489367 : r φ = φ₀ := by rw [← w579326, w445336]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have w877478 : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : w801563 j →+* ℂ, x.comp (algebraMap F (w801563 j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x w689345 hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra w713276
    let R := Algebra.adjoin F {φ₀}
    have w544230 : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 w540535)
    letI : Algebra R B := (Subalgebra.inclusion w544230).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have w991977 : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem w713276 (RingHom.mem_ker.2 hb') hp0 w991977
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have w839050 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← w063781, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← w839050]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, w689345] at h2
      exact h2
    have w190203 := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, w190203, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : w801563 j →+* ℂ // x.comp (algebraMap F (w801563 j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : v106995 K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : v106995 K σ // χ.1 φ₀ = T} → {x : w801563 j →+* ℂ //
        x.comp (algebraMap F (w801563 j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (w801563 j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [w489367]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, w445336] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, w689345, w254762⟩
        have hi := hinj x w689345 (w254762 ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun w689345 c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, w540535⟩).trans ((congrArg x w579326).trans w254762)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ w801563 j by rw [hr]; exact y.2
          have w003583 : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x w003583)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : w801563 j →+* ℂ // x.comp (algebraMap F (w801563 j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, w877478, map_div₀]
  unfold w588337
  exact lintegral_congr_ae ((w891449 σ).mono hsum)

end w906504

theorem w539472 : w071694 := by
  intro hG w006444 w436837 F K _ _ _ _ w653367 j t m hz ht hm σ s
  open w705092 KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.w572472 F K w653367.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → w903725 F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.w290286 F K).1 _).2 ⟨w653367, rfl⟩
    obtain ⟨hA, -⟩ := hG.w160900 F K _ j hgen hz
    obtain ⟨y₀, hy₀, w686133⟩ := hG.w370232 F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.w658876 F K _ j hgen hz
    obtain ⟨w268762, hch⟩ := w436837 F K w653367 j t m hz ht hm
    have w253186 : Function.Injective j := j.toRingHom.injective
    have w284659 : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ w268762
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, w055743, heq, hint⟩
      obtain ⟨φ₀, -, w063781⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have w197245 : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact w055743 (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← w063781, w197245, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := w253186 (mul_right_cancel₀ w284659 h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := w653367.2 φ₀ hφa
        have w579870 : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, w579870, zero_pow hm.ne', mul_zero, w598190 σ hm]
        exact zero_le_one
      · rw [hs, ← w006444 F K w653367 σ m t φ₀ _ d hm ht hd.symm,
          ← w532694 σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b w063781 hae hbe]
        exact hint
    · intro w399561
      have w946689 : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := w653367.2 y₀ hy
        rw [j.commutes] at w686133
        exact w389450 c w686133
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have w579870 : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ w946689)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ w579870
      obtain ⟨c, hc, hc1, w009678⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, w009678, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply w253186
        rw [map_zero]
        exact congrArg Subtype.val h
      · show j c * (j s * LaurentSeries.derivative F (j t) ^ m) =
          j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m
        have e1 : c * (s / d ^ m) * d ^ m = c * s := by rw [mul_assoc, div_mul_cancel₀ s hdm]
        calc j c * (j s * LaurentSeries.derivative F (j t) ^ m)
            = j (c * (s / d ^ m) * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
              rw [e1, map_mul, mul_assoc]
          _ = j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m := by
              rw [(hch y₀ d).1 hd.symm, mul_pow, map_mul j (c * (s / d ^ m)) (d ^ m), map_pow,
                mul_assoc]
      · rw [w532694 σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ w946689) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, w006444 F K w653367 σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact w399561

end w439130.w285463
