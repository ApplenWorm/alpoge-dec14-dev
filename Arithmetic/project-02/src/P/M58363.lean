import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w449435

theorem v884831 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem v254817 {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have w713276 : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 w713276
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem w673361 {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (ω : M)
    (hω : Function.Injective fun φ : L => φ • ω) {ι : Type} (f : ι → L) (φ : L) :
    φ • ω ∈ Submodule.span k (Set.range fun j => f j • ω) ↔
      φ ∈ Submodule.span k (Set.range f) := by
  let Φ : L →ₗ[k] M :=
    { toFun := fun φ => φ • ω
      map_add' := fun a b => add_smul a b ω
      map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
  have hr : (Set.range fun j => f j • ω) = Φ '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, w746062⟩
    rwa [hω w746062] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem w590988 {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E w687479]
    [Algebra w687479 K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E w687479 K]
    (T : Set K₁) : Submodule.span w687479 (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span w687479 (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E w687479 K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem v578396 (w419881 Q M R L w387423 H w484979 w989358 ε ε' d G : ℝ) (hEF : 0 ≤ w419881) (hQ : 1 ≤ Q) (w308868 : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ w387423) (hε' : 0 < ε') (w243958 : ε' * (|w989358| + 1) = ε)
    (w465117 : Q * H ≤ w989358 * L + w989358 * w387423 + w989358) :
    w419881 * Q * (M * ((R + (G + ε') * w387423) / Q + ε' * H) + w484979) ≤
      w419881 * (M * (R + ε * L + (G + ε) * w387423) + (d * |w484979| + M * (ε' * |w989358|))) := by
  have w307765 : Q ≠ 0 := by positivity
  have h1 : Q * w484979 ≤ d * |w484979| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right w308868 (abs_nonneg _))
  have h2 : w989358 * L + w989358 * w387423 + w989358 ≤ |w989358| * L + |w989358| * w387423 + |w989358| := by
    have := le_abs_self w989358
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|w989358| * L + |w989358| * w387423 + |w989358|) :=
    mul_le_mul_of_nonneg_left (w465117.trans h2) hε'.le
  have h5 : ε * L = ε' * |w989358| * L + ε' * L := by rw [← w243958]; ring
  have w911673 : ε * w387423 = ε' * |w989358| * w387423 + ε' * w387423 := by rw [← w243958]; ring
  have h4 : ε' * w387423 + ε' * (Q * H) ≤ ε * L + ε * w387423 + ε' * |w989358| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : w419881 * Q * (M * ((R + (G + ε') * w387423) / Q + ε' * H) + w484979) =
      w419881 * (M * (R + (G + ε') * w387423 + ε' * (Q * H)) + Q * w484979) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem v044035 : w838271 := by
  intro hK w194125 w864562 w511750 w900837 w544230 w362305 w226245 hPL w561748 w325102 hSP w768197 g d ε hg hε
  obtain ⟨n, w989358, w959134⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |w989358| + 1 := by positivity
  set ε' : ℝ := ε / (|w989358| + 1) with w171156
  have hε' : 0 < ε' := div_pos hε hA1
  have w243958 : ε' * (|w989358| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := w768197 g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨w484979, w102756⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have w304552 : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |w484979| + (m : ℝ) ^ 2 / 2 * (ε' * |w989358|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd w822889 hbase w926297 hS N t s γ γ' ht hs w477261 hinf hfin hfinite
  have w143720 := (hK.w395860 F C).1
  have w445303 := (hK.w395860 E C').1
  obtain ⟨i, w966920, w258391, -⟩ := hK.w038380 F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := w143720.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let w768789 : C.field →ₐ[F] C'.field := { i with commutes' := fun a => w966920 a }
    exact ht₀ ((isAlgebraic_algHom_iff w768789 w768789.toRingHom.injective).1 h2)
  obtain ⟨d₀, w156048, -, -, w838400, -⟩ := w511750 F C t₀ ht₀
  obtain ⟨d₁, w564185, -, w682144, -, w396237⟩ := w511750 E C' (i t₀) ht'
  have w258578 : d₀ ≠ 0 := by
    intro h0; rw [h0] at w156048; simp at w156048
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, w974735, w838541, hadj, w495200, w780419, w616604⟩ :=
    w325102 F E C.field C'.field i t₀ d₀ d₁ w143720 w445303 w966920 w258391 w156048 w564185
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, w495200.symm⟩
  have hadj1 : IntermediateField.adjoin w687479 (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, w838541 b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [w838541, w495200]⟩
  have w152082 : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap w687479 K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E w687479 K a)
  obtain ⟨z, G, w382856, hGH⟩ := w959134 F C S hd w822889 w926297
  obtain ⟨w254213, w757326, w152520, w046049, w578706⟩ := hPL F C.field w143720 K X d₀ hadj hx0 w780419 n z G w382856

  have w333139 : w236986 w687479 K = g := by
    have w129574 := w544230 F C.field w143720 K X d₀ hadj hx0 w780419 1
    have hsep : w903725 F t₀ := by
      have _ := (hK.w346957 F C.field w143720.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.w346957 F C.field w143720.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.w382262.comap Φ
    have hV : {φ | w799124 d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (w838400 φ).symm
    have w072954 : finrank F V = C.w236986 := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [w072954, w822889]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have w628565 : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have w382661 := (w900837 F C.field w143720 K X d₀ hadj hx0 w780419).2.2 _ e hli
    have hR1 := w129574.1
    rw [Nat.cast_one] at hR1
    rw [← w129574.2.1, hR1, hV, ← w628565, w590988, ← Set.range_comp, finrank_span_eq_card w382661,
      Fintype.card_fin, w072954, w822889]

  let r' : FinitePlace F →₀ ℕ := Finsupp.onFinset (S.image FinitePlace.mk)
    (fun w => if w.maximalIdeal ∈ S then r w.maximalIdeal else 0) (by
      intro w hw
      by_cases h : w.maximalIdeal ∈ S
      · exact Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal w⟩
      · simp [h] at hw)
  have hr' : ∀ w, r' w = if w.maximalIdeal ∈ S then r w.maximalIdeal else 0 :=
    fun w => Finsupp.onFinset_apply
  have hsum : r'.sum (fun l k => (k : ℝ) * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image
      (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [FinitePlace.maximalIdeal_mk, hl]
  have w773502 : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, w163250 w254213 X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, w459834 C (w.maximalIdeal.valuation F).valuationSubring ν →
        w163250 w254213 X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := w194125 F C _ ν d₀ (v254817 _) w258578 hν
      have := w362305 F C.field w143720 K X d₀ hadj hx0 w780419 n w254213 w _ k ν B θ ch (by omega)
        (v884831 w) w046049 hat
      rwa [w333139] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (w864562 F C _ (v254817 _) (w926297 _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := w561748 E C' m t (i t₀) (by omega) ht ht'
  have w328548 : ∀ y, w254213.v542217 F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (w046049 y).1 hy
    exact ⟨i b, (w838541 b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (w838541 t₀).trans w495200.symm
  have w828175 : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), w152082, Algebra.smul_def]
  have w511185 : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap w687479 K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [w258391]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap w687479 K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (w152082 a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (w838541 b).symm⟩)
    exact hle hy
  have w890153 : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have w935327 := (w900837 E C'.field w445303 K X d₁ hadj1 hx1 w616604).2.2 N _ w890153
  have hsep : w903725 E (i t₀) := by
    have _ := (hK.w346957 E C'.field w445303.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field w445303.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • v440608 E m (D E C'.field t) =
      (x * c) • v440608 E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at w477261
  have w064394 : {φ | w799124 d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change w799124 d₁ m φ ↔ _
    rw [← w682144 m φ, ← w477261]
    exact w673361 _ hinj _ φ
  have hsspan : Submodule.span w687479 (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(w544230 E C'.field w445303 K X d₁ hadj1 hx1 w616604 m).1, w064394, w590988, ← Set.range_comp]
    rfl

  have w749115 : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : w687479 →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        w837924 w254213 X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have w062960 : InfinitePlace.mk (σ.comp (algebraMap E w687479)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ w062960
    rw [(hc _).2] at h1
    rw [w828175]
    exact w226245 E C'.field w445303 K X d₁ hadj1 hx1 w616604 F n w254213 σ m _ (i t₀) w304552 hxt w328548 h1
  have w463900 : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue w687479 ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → w070328 V v' →
        w483372 X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := w396237 m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, w152082, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [w828175, hu, map_mul, map_pow, map_div₀, w616604]
  have key := w102756 F E K w254213 X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [w974735]; exact hb⟩)
    hd w333139 ((w046049 X.x).2 hx0) w773502 (fun j => w578706 E _ (w511185 _)) w935327 hsspan w749115 w463900
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have w089491 : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hdist : ∑ l ∈ S, ((r l : ℝ) + ε) * Real.log (Ideal.absNorm l.asIdeal : ℝ) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal : ℝ) +
        ε * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rcases eq_or_ne (discr F) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h)
  simp only [bound] at hGH
  rw [w089491, hdist]
  exact v578396 _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' w243958 (w757326.trans hGH)

end w449435

theorem w449435 : w838271 := by
  exact w439130.w893729.Scheme.w449435.v044035

end w439130.w893729.Scheme
