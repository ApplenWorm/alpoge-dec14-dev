import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w294506

variable {E K : Type} [Field E] [NumberField E] [Algebra E w687479] [Field K] [Algebra w687479 K]

theorem w841716 {y : K} (hy : IsAlgebraic w687479 y) : y ∈ (algebraMap w687479 K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible w687479 (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : w285463 E)

theorem w149865 (hS : Scheme.w123865) {t : C.field} (ht : Transcendental E t) :
    w285463.w903725 E t := by
  have w653367 := (hS.w395860 E C).1
  have hsep := hS.w346957 E C.field w653367.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem v754893 (hS : Scheme.w123865) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • w285463.v440608 E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.w395860 E C).1.1 t m (w149865 C hS ht)).1

theorem w366455 (hS : Scheme.w123865) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    w285463.v440608 E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • w285463.v440608 E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.w395860 E C).1.1 t m (w149865 C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem w418267 : Algebra.IsAlgebraic E w687479 := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem w737929 [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E w687479 K]
    (hS : Scheme.w123865) (a : w687479) (h : algebraMap w687479 K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap w687479 K a) := ((w418267 (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.w395860 E C).1.2 φ h2
  refine ⟨c, (algebraMap w687479 K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E w687479 K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : w285463 E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E w687479 K]

theorem w126491 (X : Frame w687479 K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic w687479 X.x := ht ▸ h1.tower_top w687479
  obtain ⟨c, hc⟩ := w841716 h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem v467394 (X : Frame w687479 K) {t : C.field} (ht : algebraMap C.field K t = X.x)
    (d : Derivation E C.field C.field)
    (hd : ∀ u, KaehlerDifferential.D E C.field u = d u • KaehlerDifferential.D E C.field t)
    (a : C.field) : X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
  let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
  have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hδ, hδ, ht, X.hD, Algebra.smul_def, mul_one] at key
  exact key

theorem w644737 {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E w687479 K,
    ← Algebra.smul_def]

theorem v042817 {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span w687479 (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span w687479 (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem w469043 (σ : w687479 →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E w687479)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [w030724 w687479 K]

theorem v952861 (hS : Scheme.w123865) (w511750 : Scheme.w539757) (w900837 : Scheme.v227629) (w333706 : Scheme.w897666)
    (w544230 : Scheme.w799452) (w561748 : Scheme.w424800) (w601432 : w835471)
    (hL : w502244 C (algebraMap C.field K)) (X : Frame w687479 K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    w704062 E (Set.range (algebraMap C.field K)) X m h → w433260 C m h := by
  intro hF n t s γ γ' w592256 hs w477261 hinf hfin hunit
  have w194377 := w126491 C X ht₀
  obtain ⟨d, hdt, w811978, hreg, -, w463900⟩ := w511750 E C t₀ w194377
  have w653367 := (hS.w395860 E C).1
  have hXD := v467394 C X ht₀ d w811978
  have hadj : adjoin w687479 (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := w900837 E C.field w653367 K X d hadj hx hXD
  have w615442 := w333706 E C.field w653367 K X d hadj hx hXD
  have w671405 := w544230 E C.field w653367 K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := w561748 E C m t t₀ hm w592256 w194377
  have hbij := v754893 C hS w194377 m
  have hmem : ∀ φ,
      φ • w285463.v440608 E m (KaehlerDifferential.D E C.field t₀) ∈ C.w112251 ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← w477261, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, hbij.1 ?_⟩
      show (∑ i, a i • (s i * c)) • _ = φ • _
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
  have hsum : ∀ a : Fin n → E, algebraMap C.field K ((∑ j, a j • s j) * c) =
      ∑ j, up (a j) • algebraMap C.field K (s j * c) := by
    intro a
    rw [Finset.sum_mul, ← w644737 C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (w615442 m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(w671405 m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact v042817 C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (w469043 σ v hσ)
    rw [(hc _).2, ← w601432 E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', w210726, u, hu⟩ := w463900 m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E w687479 K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', w210726, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : w285463 E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E w687479 K] [w030724 w687479 K]

theorem v776099 (hS : Scheme.w123865) (w511750 : Scheme.w539757) (w900837 : Scheme.v227629) (w333706 : Scheme.w897666)
    (w914688 : Scheme.w345507) (w601432 : w835471) (hPL : w110534)
    (hL : w502244 C (algebraMap C.field K)) (X : Frame w687479 K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    w433260 C m h → w704062 E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have w194377 := w126491 C X ht₀
  obtain ⟨d, hdt, w811978, hreg, -, -⟩ := w511750 E C t₀ w194377
  have w653367 := (hS.w395860 E C).1
  have hXD := v467394 C X ht₀ d w811978
  have hadj : adjoin w687479 (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := w900837 E C.field w653367 K X d hadj hx hXD
  have w615442 := w333706 E C.field w653367 K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := v754893 C hS w194377 m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' w194377 hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((w615442 m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (w615442 m φ).1 ((hreg m φ).1 hω)
      have w398641 : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 w398641
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E w687479 := w418267
    let σ' : w687479 →+* ℂ := (IsAlgClosed.lift (R := E) (S := w687479) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E w687479) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := w687479) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := w601432 E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, w644737] at h2
    rw [hS.w144733, ← h2]
    exact h1
  · intro i W hW
    obtain ⟨T, hT⟩ := hPL.ext E
    let K' := (algebraMap C.field K).fieldRange
    have hsurj : Function.Surjective (algebraMap C.field K).rangeRestrictField := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨x, rfl⟩
    let e : C.field ≃+* K' := RingEquiv.ofBijective (algebraMap C.field K).rangeRestrictField
      ⟨(algebraMap C.field K).rangeRestrictField.injective, hsurj⟩
    have he : ∀ x, (e x : K) = algebraMap C.field K x := fun x => rfl
    let W' : ValuationSubring K' := W.comap e.symm.toRingHom
    obtain ⟨V, hVl, hVW⟩ := w914688 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := w737929 C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap w687479 K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap w687479 K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E w687479 K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.w427449]
        rfl)
    obtain ⟨c, w093242, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.w427449 v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← w644737] at hu
    have w527449 : w285463.v440608 E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • w285463.v440608 E m (KaehlerDifferential.D E C.field t₀) := by
      rw [w811978, smul_smul, w366455 C hS w194377, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact w093242)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [w527449, smul_smul, div_mul_cancel₀ _ hz]

end

end w294506

theorem w294506 : w851518 := by
  intro w594491 hPL hS w511750 w900837 w333706 w544230 w914688 w561748 w601432 E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap w687479 K).comp (algebraMap E w687479)).toAlgebra
  have : IsScalarTower E w687479 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨w294506.v776099 C hS w511750 w900837 w333706 w914688 w601432 hPL hL X ht₀ m h,
    w294506.v952861 C hS w511750 w900837 w333706 w544230 w561748 w601432 hL X ht₀ m hm h⟩

end w439130.w893729.w303889
