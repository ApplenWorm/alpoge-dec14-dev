import P.M42263

noncomputable section

namespace w439130.w285463



namespace w177317
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry w705092
open scoped LaurentSeries

theorem w724181 {k K : Type} [Field k] [Field K] [Algebra k K] {g g' : ℕ}
    (h : w782387 k K g) (h' : w782387 k K g') : g = g' := by
  obtain ⟨⟨φ, hφ⟩, hh⟩ := h
  obtain ⟨-, hh'⟩ := h'
  obtain ⟨m, hm, hm'⟩ := ((hh φ hφ).2.2.and (hh' φ hφ).2.2).exists
  omega

theorem w018588 (F E : Type) [Field F] [Field E] [Algebra F E] (C : w285463 F) :
    ∃ (C' : w285463 E) (p : C'.X ⟶ C.X), v624124 p := by
  let g : Spec (.of E) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have : SmoothOfRelativeDimension 1 (pullback.snd C.hom g) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback C.hom g) C.smooth
  exact ⟨⟨pullback C.hom g, pullback.snd C.hom g⟩, pullback.fst C.hom g,
    IsPullback.of_hasPullback _ _⟩

section
variable {F E : Type} [Field F] [Field E] [Algebra F E] {C : w285463 F} {C' : w285463 E}
  {p : C'.X ⟶ C.X}

def w129991
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E))))
    (x : C.v294081) : C'.v294081 :=
  ⟨hp.lift (Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ x.1) (𝟙 _) (by simp [x.2]),
    hp.lift_snd _ _ _⟩

theorem w175932 (q : Spec (.of E) ⟶ C'.X) (x0 : Spec (.of F) ⟶ C.X)
    (h : q ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F E)) ≫ x0) (z : Spec (.of E))
    (w : Spec (.of F)) : p (q z) = x0 w := by
  have h2 := congrArg (fun f : Spec (.of E) ⟶ C.X => f z) h
  simp only [Scheme.Hom.comp_apply] at h2
  rw [h2]
  congr 1
  exact (show Subsingleton (PrimeSpectrum F) by infer_instance).elim _ _

theorem w683099
    (hp : IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))) (x : C.v294081) :
    p (w129991 hp x).v903378 = x.v903378 :=
  w175932 _ x.1 (hp.lift_fst _ _ _) _ _

end

theorem w705775 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F⸨X⸩) (ha : a ≠ 0) :
    (a.map (algebraMap F E)).order = a.order := by
  have hinj := (algebraMap F E).injective
  have h1 : (a.map (algebraMap F E)).coeff a.order ≠ 0 := by
    rw [HahnSeries.map_coeff]
    exact (map_ne_zero_iff _ hinj).2 (mt HahnSeries.coeff_order_eq_zero.1 ha)
  have hb : a.map (algebraMap F E) ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h1
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1)
    (HahnSeries.order_le_of_coeff_ne_zero ?_)
  intro h0
  apply mt HahnSeries.coeff_order_eq_zero.1 hb
  rw [HahnSeries.map_coeff, h0, map_zero]

theorem w629478 {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩)
    (c : F⸨X⸩) (hc : c ∈ w801563 j) : ∃ f, j f = c := by
  unfold w801563 at hc
  induction hc using Algebra.adjoin_induction with
  | mem c hc => obtain ⟨f, -, rfl⟩ := hc; exact ⟨f, rfl⟩
  | algebraMap r => exact ⟨algebraMap F K r, j.commutes r⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨f1, rfl⟩ := ih1; obtain ⟨f2, rfl⟩ := ih2; exact ⟨f1 + f2, map_add j _ _⟩
  | mul _ _ _ _ ih1 ih2 =>
    obtain ⟨f1, rfl⟩ := ih1; obtain ⟨f2, rfl⟩ := ih2; exact ⟨f1 * f2, map_mul j _ _⟩

theorem w090754 {E K : Type} [Field E] [Field K] [Algebra E K] (W : ValuationSubring K)
    (hW : ∀ d : E, algebraMap E K d ∈ W) (d : E) (h : W.valuation (algebraMap E K d) < 1) :
    d = 0 := by
  by_contra hd
  have ha : algebraMap E K d ≠ 0 := (map_ne_zero _).2 hd
  have h4 : W.valuation (algebraMap E K d)⁻¹ ≤ 1 := by
    rw [← map_inv₀]; exact (W.valuation_le_one_iff _).2 (hW _)
  have h7 := map_mul W.valuation (algebraMap E K d) (algebraMap E K d)⁻¹
  rw [mul_inv_cancel₀ ha, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' h4)) (not_le.2 h)

theorem w315649 {F E K K' : Type} [Field F] [Field E] [Field K] [Field K'] [Algebra F E]
    [Algebra F K] [Algebra E K'] (i : K →+* K') (j : K →ₐ[F] LaurentSeries F)
    (j' : K' →ₐ[E] LaurentSeries E) (h1 : ∀ f, j' (i f) = (j f).map (algebraMap F E))
    (h2 : w801563 j' = v973109 (w801563 j) E) (W : ValuationSubring K')
    (hW : ∀ d : E, algebraMap E K' d ∈ W) (χ : w801563 j →ₐ[F] F) (χ' : w801563 j' →ₐ[E] E)
    (gen : ∀ f (c : w801563 j), j f = c.1 →
      W.valuation (i f - algebraMap E K' (algebraMap F E (χ c))) < 1) :
    (∀ f' (a : w801563 j'), j' f' = a.1 → W.valuation (f' - algebraMap E K' (χ' a)) < 1) ↔
      ∀ (c : w801563 j) (c' : w801563 j'), c'.1 = c.1.map (algebraMap F E) →
        χ' c' = algebraMap F E (χ c) := by
  have hle : ∀ d : E, W.valuation (algebraMap E K' d) ≤ 1 :=
    fun d => (W.valuation_le_one_iff _).2 (hW d)
  have hinj : Function.Injective j' := j'.toRingHom.injective
  constructor
  · intro hχ' c c' hcc
    obtain ⟨f, hf⟩ := w629478 j c.1 c.2
    have e1 := gen f c hf
    have e2 : W.valuation (i f - algebraMap E K' (χ' c')) < 1 :=
      hχ' (i f) c' (by rw [h1, hf, hcc])
    have w694113 : W.valuation (algebraMap E K' (χ' c' - algebraMap F E (χ c))) < 1 := by
      have : algebraMap E K' (χ' c' - algebraMap F E (χ c)) =
          (i f - algebraMap E K' (algebraMap F E (χ c))) - (i f - algebraMap E K' (χ' c')) := by
        rw [map_sub]; ring
      rw [this]; exact Valuation.map_sub_lt _ e1 e2
    exact sub_eq_zero.1 (w090754 W hW _ w694113)
  · intro w500537 f' a w741467
    have mem : ∀ {b}, b ∈ Algebra.adjoin E ((fun z : LaurentSeries F => z.map (algebraMap F E)) ''
        (w801563 j : Set (LaurentSeries F))) → b ∈ w801563 j' :=
      fun hb => by rw [h2]; exact hb
    have key : ∀ b (hb : b ∈ Algebra.adjoin E ((fun z : LaurentSeries F =>
        z.map (algebraMap F E)) '' (w801563 j : Set (LaurentSeries F)))),
        ∃ f', j' f' = b ∧ W.valuation (f' - algebraMap E K' (χ' ⟨b, mem hb⟩)) < 1 := by
      intro b hb
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨c, hc, rfl⟩ := hb
        obtain ⟨f, hf⟩ := w629478 j c hc
        refine ⟨i f, by rw [h1, hf], ?_⟩
        rw [w500537 ⟨c, hc⟩ _ rfl]
        exact gen f ⟨c, hc⟩ hf
      | algebraMap r =>
        refine ⟨algebraMap E _ r, j'.commutes r, ?_⟩
        rw [show χ' ⟨_, _⟩ = r from χ'.commutes r, sub_self, map_zero]
        exact zero_lt_one
      | add w747348 w583709 hb1 hb2 ih1 ih2 =>
        obtain ⟨f1, rfl, v1⟩ := ih1
        obtain ⟨f2, rfl, v2⟩ := ih2
        refine ⟨f1 + f2, map_add j' _ _, ?_⟩
        have e : ∀ h, χ' ⟨j' f1 + j' f2, h⟩ = χ' ⟨j' f1, mem hb1⟩ + χ' ⟨j' f2, mem hb2⟩ :=
          fun h => by rw [← map_add χ']; rfl
        rw [e, map_add, add_sub_add_comm]
        exact Valuation.map_add_lt _ v1 v2
      | mul w747348 w583709 hb1 hb2 ih1 ih2 =>
        obtain ⟨f1, rfl, v1⟩ := ih1
        obtain ⟨f2, rfl, v2⟩ := ih2
        refine ⟨f1 * f2, map_mul j' _ _, ?_⟩
        have e : ∀ h, χ' ⟨j' f1 * j' f2, h⟩ = χ' ⟨j' f1, mem hb1⟩ * χ' ⟨j' f2, mem hb2⟩ :=
          fun h => by rw [← map_mul χ']; rfl
        rw [e, map_mul]
        have hA1 := hle (χ' ⟨j' f1, mem hb1⟩)
        generalize algebraMap E K' (χ' ⟨j' f1, mem hb1⟩) = A1 at v1 hA1 ⊢
        have hA2 := hle (χ' ⟨j' f2, mem hb2⟩)
        generalize algebraMap E K' (χ' ⟨j' f2, mem hb2⟩) = A2 at v2 hA2 ⊢
        have hf2 : W.valuation f2 ≤ 1 := by
          have : f2 = (f2 - A2) + A2 := by ring
          rw [this]; exact Valuation.map_add_le _ v2.le hA2
        have : f1 * f2 - A1 * A2 = (f1 - A1) * f2 + A1 * (f2 - A2) := by ring
        rw [this]
        refine Valuation.map_add_lt _ ?_ ?_
        · rw [map_mul]; exact (mul_le_of_le_one_right' hf2).trans_lt v1
        · rw [map_mul, mul_comm]; exact (mul_le_of_le_one_right' hA1).trans_lt v2
    have ha : a.1 ∈ Algebra.adjoin E ((fun z : LaurentSeries F => z.map (algebraMap F E)) ''
        (w801563 j : Set (LaurentSeries F))) := by
      have h3 : ∀ b, b ∈ w801563 j' → b ∈ v973109 (w801563 j) E :=
        fun b hb => by rw [h2] at hb; exact hb
      exact h3 _ a.2
    obtain ⟨f'', hf'', hv''⟩ := key a.1 ha
    obtain rfl := hinj (hf''.trans w741467.symm)
    exact hv''

end w177317

theorem w177317 : w943170 := by
  intro hG w695223 hCF w994961 F E _ _ _ _ _ C
  refine ⟨w177317.w018588 F E C, ?_⟩
  intro C' p hp
  have : PerfectField E := Algebra.IsAlgebraic.perfectField F
  obtain ⟨i, w358720, w927078, w882670⟩ := hCF F E C C' p hp
  let w667981 : Algebra C.field C'.field := i.toAlgebra
  let w093526 : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F C.field C'.field :=
    IsScalarTower.of_algebraMap_eq fun a => (w358720 a).symm
  obtain ⟨w726869, -, hgen, -⟩ := hG.words' F C
  obtain ⟨-, -, w728969, -⟩ := hG.words' E C'
  have htop : IntermediateField.adjoin E (Set.range (algebraMap C.field C'.field)) = ⊤ := w927078
  refine ⟨w177317.w724181 w728969
    (hG.w677398 F C.field E C'.field w726869 inferInstance htop _ hgen),
    w177317.w129991 hp, ?_⟩
  obtain ⟨-, eL, w842380⟩ := hG.w878208 E C'
  have fibre : ∀ (x : C.v294081) (j : C.field →ₐ[F] LaurentSeries F), w877088 x j →
      ∃ j' : C'.field →ₐ[E] LaurentSeries E, (∀ f, j' (i f) = (j f).map (algebraMap F E)) ∧
        w705092.w801563 j' = w705092.v973109 (w705092.w801563 j) E ∧
        ∀ y, p y = x.v903378 → ∀ f, f ∈ (eL y).1 ↔ 0 ≤ (j' f).order := by
    intro x j hj
    obtain ⟨j', h1, h2, h3⟩ := w695223 F C.field E C'.field w726869 inferInstance htop j hj.1
    refine ⟨j', h1, h2, fun y hy => h3 _ fun f => ?_⟩
    show i f ∈ (eL y).1.toSubring ↔ _
    rw [(w842380 y).1, (w882670 y f).1, hy, hj.2]
  refine ⟨fun x => ?_, fun x j hj => ?_⟩
  · obtain ⟨j, hj⟩ := (hG.w532696 F C).1 x
    obtain ⟨j', -, -, h3⟩ := fibre x j hj
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      apply eL.injective
      apply Subtype.ext
      ext f
      rw [h3 y hy, h3 _ (w177317.w683099 hp x)]
    · rintro rfl
      exact w177317.w683099 hp x
  · obtain ⟨j', h1, h2, h3⟩ := fibre x j hj
    have hinj : Function.Injective j' := j'.toRingHom.injective
    refine ⟨j', ⟨?_, fun f => ?_⟩, h2, ?_⟩
    · obtain ⟨t, ht⟩ := hj.1
      refine ⟨i t, ?_⟩
      have w846707 : j t ≠ 0 := by
        rintro h0
        rw [h0, HahnSeries.order_zero] at ht
        exact zero_ne_one ht
      rw [h1, w177317.w705775 _ w846707, ht]
    · rw [← h3 _ (w177317.w683099 hp x),
        ← (w842380 (w177317.w129991 hp x).v903378).1]
      exact Iff.rfl
    · intro y χ χ' w573381
      have hyc := w177317.w683099 hp y
      set y' := (w177317.w129991 hp y).v903378 with hy'
      have w307406 : ∀ f, w593040 y' f ↔ (eL y').1.valuation f < 1 :=
        (hG.w018069 E C' y' (eL y').1 (w842380 y').1).1
      have hle : ∀ d : E, (eL y').1.valuation (algebraMap E C'.field d) ≤ 1 :=
        fun d => ((eL y').1.valuation_le_one_iff _).2 ((eL y').2 d)
      have gen : ∀ f (c : w705092.w801563 j), j f = c.1 →
          (eL y').1.valuation (i f - algebraMap E C'.field (algebraMap F E (χ c))) < 1 := by
        intro f c hfc
        rw [← w307406, ← w358720, ← map_sub, (w882670 y' _).2, hyc]
        exact w573381 f c hfc
      have := w177317.w315649 i j j' h1 h2 (eL y').1 (eL y').2 χ χ' gen
      rw [← this]
      exact forall₂_congr fun f' a => imp_congr_right fun _ => w307406 _


end w439130.w285463
