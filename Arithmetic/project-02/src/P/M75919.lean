import P.M30732

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open Scheme (w799124)
open scoped ENNReal NNReal TensorProduct

structure w260015 : Prop extends w032377 where
  w461328 : w377011
  w210645 : w394537
  w391358 : w953105
  w783605 : w966146
  lattice : v973028
  index : v185394
  wedge : v224389
  gauge : v100803
  w094242 : w193962
  points : w660845
  w156149 : w085613
  w430965 : w489971

namespace w421296
section
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] {C : w285463 E}
  {C' : w285463 L} {p : C'.X ⟶ C.X} {d : Derivation E C.field C.field} {t : C.field}

theorem w599980 (k : w032377) (hp : v624124 p) (ht : Transcendental E t) (hd : ∀ u, D E _ u = d u • D E _ t) :
    ∃ (_ : Algebra C.field C'.field) (_ : Algebra E C'.field) (_ : IsScalarTower E C.field C'.field)
      (_ : IsScalarTower E L C'.field) (d' : Derivation L C'.field C'.field),
      IntermediateField.adjoin L (Set.range (algebraMap C.field C'.field)) = ⊤ ∧
      (∀ a, d' (algebraMap C.field C'.field a) = algebraMap C.field C'.field (d a)) ∧
      (∀ u, D L _ u = d' u • D L _ (algebraMap C.field C'.field t)) ∧ d' (algebraMap C.field C'.field t) = 1 ∧
        Transcendental L (algebraMap C.field C'.field t) := by
  obtain ⟨i, hi1, w264240, -⟩ := k.w038380 E L C C' p hp
  let a1 : Algebra C.field C'.field := i.toAlgebra
  let a2 : Algebra E C'.field := ((algebraMap L C'.field).comp (algebraMap E L)).toAlgebra
  have a3 : IsScalarTower E C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have w560602 : IsScalarTower E L C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have h := ((k.w012388 E C.field L C'.field (k.w395860 E C).1 inferInstance w264240).2.2 t ht).1
  obtain ⟨d', h1, h2, -⟩ := Scheme.w367293 k.tow123865 L C' _ h
  refine ⟨a1, a2, a3, w560602, d', w264240, fun a => ?_, h2, h1, h⟩
  let δ : Derivation E C.field C'.field := (d'.restrictScalars E).compAlgebraMap C.field
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  exact key.trans (by rw [show δ t = 1 from h1, Algebra.smul_def, mul_one])

theorem v105279 (k : w260015) (hp : v624124 p) {m : ℕ} (hm : 0 < m) {h : ℝ} (hV : w433260 C' m (finrank E L * h)) :
    w433260 C m h := by
  obtain ⟨t, ht, -⟩ := (k.w395860 E C).1.1
  obtain ⟨d, d1, d2, -⟩ := Scheme.w367293 k.tow123865 E C t ht
  obtain ⟨_, _, _, _, d', e1, e2, w694113, w033666, w574061⟩ := w599980 k.tow032377 hp ht d2
  exact (k.w461328 E C d t m h ht d1 d2 hm).2 (k.w210645 E _ (k.w395860 E C).1 d t m ht d1 d2 hm L _ d' e1 e2 w694113 h
    ((k.w461328 L C' d' _ m _ w574061 w033666 w694113 hm).1 hV))

end

section
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  {C : w285463 F} {C' : w285463 E} {C'' : w285463 L}

theorem w595776 : spec (algebraMap E L) ≫ spec (algebraMap F E) = spec (algebraMap F L) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem comp {p : C'.X ⟶ C.X} {q : C''.X ⟶ C'.X} (hp : v624124 p) (hq : v624124 q) : 
    v624124 (q ≫ p) := by
  have h := IsPullback.paste_horiz hq hp
  rwa [w595776] at h

theorem v075329 {p : C'.X ⟶ C.X} {r : C''.X ⟶ C.X} (hp : v624124 p) (hr : v624124 r) :
    ∃ q : C''.X ⟶ C'.X, v624124 q :=
  ⟨_, IsPullback.of_right' (h₂₁ := spec (algebraMap E L)) (by rwa [w595776]) hp⟩

end

theorem v927822 (F E L : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra E M) (_ : Algebra L M)
      (_ : Algebra F M), IsScalarTower F E M ∧ IsScalarTower F L M := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (E ⊗[F] L)
  let _ := Ideal.Quotient.field I
  let a : Algebra L (E ⊗[F] L ⧸ I) :=
    ((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
  have : Module.Finite E (E ⊗[F] L ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ E I).toLinearMap (Ideal.Quotient.mkₐ_surjective E I)
  exact ⟨E ⊗[F] L ⧸ I, inferInstance, NumberField.of_module_finite E _, inferInstance, a, inferInstance, inferInstance,
    .of_algebraMap_eq fun x => (((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).commutes x).symm⟩

theorem v485831 (E : Type) [Field E] [NumberField E] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
    (i : L), i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure E) two_pos
  have : FiniteDimensional E (IntermediateField.adjoin E {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  exact ⟨IntermediateField.adjoin E {i}, inferInstance, NumberField.of_module_finite E _, inferInstance,
    IntermediateField.AdjoinSimple.gen E i, Subtype.ext hi⟩

theorem w377979 (k : w260015) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {C : w285463 F} {C' : w285463 E} {p : C'.X ⟶ C.X} (hp : v624124 p)
    {d : Derivation E C'.field C'.field} {t : C'.field} {m n : ℕ} {M : Submodule (𝓞 E) C'.field} {s : Fin n → C'.field}
    (ht : Transcendental E t) (d1 : d t = 1) (d2 : ∀ u, D E _ u = d u • D E _ t) (hm : 0 < m) (hA : w786310 d)
    (hM : (M : Set C'.field) = v922057 d m) (hs : v359387 d m s) (hs' : ∀ j, s j ∈ M) :
    v838020 C m = w924379 M m s t / finrank F E := by
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  refine IsLeast.csInf_eq ⟨fun L _ _ _ w473844 w066048 hL => ?_, fun h hh => ?_⟩
  · obtain ⟨N, _, _, _, _, _, _, _⟩ := v927822 F E L
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.w842758 E N C'
    obtain ⟨r, hr⟩ := v075329 hL (comp hp hq)
    obtain ⟨_, _, _, _, d', e1, e2, w694113, w033666, w574061⟩ := w599980 k.tow032377 hq ht d2
    refine v105279 k hr hm ((k.w461328 N C'' d' _ m _ w574061 w033666 w694113 hm).2 ?_)
    convert (k.w391358 E _ (k.w395860 E C').1 d t m ht d1 d2 hm N _ d' e1 e2 w694113 hA M n s hM hs hs').1 using 1
    have h1 : (finrank F L : ℝ) * finrank L N = finrank F E * finrank E N := by
      exact_mod_cast (finrank_mul_finrank F L N).trans (finrank_mul_finrank F E N).symm
    rw [← mul_assoc, mul_comm (finrank L N : ℝ), h1]
    field_simp
  · obtain ⟨N, _, _, _, hi⟩ := v485831 E
    let _ : Algebra F N := ((algebraMap E N).comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.w842758 E N C'
    obtain ⟨_, _, _, _, d', e1, e2, w694113, w033666, w574061⟩ := w599980 k.tow032377 hq ht d2
    have h1 := (k.w391358 E _ (k.w395860 E C').1 d t m ht d1 d2 hm N _ d' e1 e2 w694113 hA M n s hM hs hs').2 hi _
      ((k.w461328 N C'' d' _ m _ w574061 w033666 w694113 hm).1 (hh N C'' _ (comp hp hq)))
    rw [← finrank_mul_finrank F E N, Nat.cast_mul, mul_comm (finrank F E : ℝ), mul_assoc] at h1
    exact (div_le_iff₀' pos).2 (le_of_mul_le_mul_left h1 (Nat.cast_pos.2 finrank_pos))

variable {E : Type} [Field E] [NumberField E] {C : w285463 E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {m : ℕ}

theorem w630211 (k : w260015) (hf : w887255 C f i) (hm : 0 < m) {t : C.field} (ht : Transcendental E t) :
    ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field) (e : M ≃ₗ[𝓞 E] v019152 C f i m), d t = 1 ∧
      (∀ u, D E _ u = d u • D E _ t) ∧ w786310 d ∧ (M : Set C.field) = v922057 d m ∧ M.FG ∧
      (∀ φ, w799124 d m φ ↔ φ ∈ Submodule.span E (M : Set C.field)) ∧ ∀ φ, (e φ).1 = φ.1 • v440608 E m (D E _ t) := by
  obtain ⟨d, d1, d2, -⟩ := Scheme.w367293 k.tow123865 E C t ht
  obtain ⟨hA, hH⟩ := k.w783605 E C 𝒳 f i m hf hm d t ht d1 d2
  obtain ⟨M, m1, w066881, w894543⟩ := k.lattice E _ (k.w395860 E C).1 d t m ht d1 d2 hm hA
  let g : C.field ≃ₗ[𝓞 E] ⨂[C.field]^m Ω[C.field⁄E] := (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton C.field _ (v440608 E m (D E _ t))) (w147235.v754893 C k.tow032377 ht m)).restrictScalars _
  refine ⟨d, M, g.ofSubmodules M _ ?_, d1, d2, hA, m1, w066881, w894543, fun _ => rfl⟩
  ext ω
  obtain ⟨φ, rfl⟩ := g.surjective ω
  rw [Submodule.mem_map_equiv, g.symm_apply_apply, ← SetLike.mem_coe, m1]
  exact (hH φ).symm

theorem w803717 {R V N : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {M : Submodule R V} (e : M ≃ₗ[R] N) {n : ℕ} (s : Fin n → M) :
    index M (fun j => (s j).1) = Nat.card (N ⧸ Submodule.span R (.range fun j => e (s j))) := by
  have h : (Submodule.span R (.range fun j => (s j).1)).submoduleOf M = Submodule.span R (.range s) := by
    rw [Submodule.submoduleOf, show (fun j => (s j).1) = M.subtype ∘ s from rfl, Set.range_comp, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective M.injective_subtype]
  refine Eq.trans (b := Nat.card (M ⧸ (Submodule.span R (.range fun j => (s j).1)).submoduleOf M)) rfl ?_
  rw [h]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_span, ← Set.range_comp]; rfl)).toEquiv

theorem v761929 (k : w260015) (hf : w887255 C f i) (hm : 0 < m) {n : ℕ} {ξ : Fin n → v019152 C f i m} {s : Fin n → C.field}
    {t : C.field} (h : w012146 C f i m ξ s t) : ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field),
      d t = 1 ∧ (∀ u, D E _ u = d u • D E _ t) ∧ w786310 d ∧ (M : Set C.field) = v922057 d m ∧ v359387 d m s ∧
      (∀ j, s j ∈ M) ∧ index M s ≠ 0 ∧ w559686 (𝓞 E) ξ = index M s ∧
        index M s = Nat.card (v019152 C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) := by
  obtain ⟨d, M, e, d1, d2, hA, m1, w066881, w894543, he⟩ := w630211 k hf hm h.coordinate
  obtain ⟨r, rfl⟩ : ∃ r : Fin n → M, ξ = fun j => e (r j) := ⟨fun j => e.symm (ξ j), by simp⟩
  obtain rfl : s = fun j => (r j).1 := funext fun j =>
    (w147235.v754893 C k.tow032377 h.coordinate m).1 ((h.eq j).symm.trans (he _))
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 w066881
  have : Module.Finite (𝓞 E) (v019152 C f i m) := .equiv e
  have : IsTorsionFree (𝓞 E) (v019152 C f i m) := e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)
  have r1 : LinearIndependent (𝓞 E) r := LinearIndependent.of_comp e.toLinearMap h.independent
  have r2 : LinearIndependent E fun j => (r j).1 :=
    (LinearIndependent.iff_fractionRing (𝓞 E) E).1 (r1.map' M.subtype M.ker_subtype)
  have w080042 : (M : Set C.field) ⊆ Submodule.span E (.range fun j => (r j).1) := fun φ hφ => by_contra fun hn => by
    have h1 := (LinearIndependent.iff_fractionRing (𝓞 E) E).2 (linearIndependent_finCons.2 ⟨r2, hn⟩)
    have h2 : LinearIndependent (𝓞 E) (Fin.cons ⟨φ, hφ⟩ r : Fin (n + 1) → M) :=
      .of_comp M.subtype (by rwa [Fin.comp_cons])
    simpa [e.finrank_eq, h.rank] using h2.fintype_card_le_finrank
  refine ⟨d, M, d1, d2, hA, m1, ⟨r2, fun φ => (w894543 φ).trans ⟨fun hφ => Submodule.span_le.2 w080042 hφ,
    fun hφ => Submodule.span_mono ?_ hφ⟩⟩, fun j => (r j).2, (k.index E _ M n _ w066881 r2 (fun j => (r j).2) w080042).1,
    (k.wedge E _ n _ h.rank h.independent).trans (w803717 e r).symm, w803717 e r⟩
  rintro _ ⟨j, rfl⟩
  exact (r j).2

theorem v812545 (k : w260015) (hm : 0 < m) {n : ℕ} {s : Fin n → C.field} {t : C.field} (ht : Transcendental E t)
    (σ : E →+* ℂ) (hg : w862952 m (w903915 σ m s t)) {a : ℝ≥0} (ha : 0 < a) :
    w496185 C a σ m s t = a ^ (n * m / 2 : ℝ) * w181440 m (w903915 σ m s t) := by
  rw [← (k.w094242 m n _ hm hg).2.2.1 a ha]
  simp only [w496185, w181440, k.points E C a σ m n s t _ ht]

end w421296
open w421296

theorem w421296 (k : w260015) : w506314 := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf m n ξ s t a hm h ha
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', -, hw, -⟩ := v761929 k hf hm h
  have hg := fun σ => (k.gauge E _ (k.w395860 E C').1 d t m h.coordinate d1 d2 hm σ n s).2.2 hs
  have h1 : ∀ σ, Real.log (w496185 C' a σ m s t).toReal =
      n * m / 2 * Real.log a + Real.log (w181440 m (w903915 σ m s t)).toReal := fun σ => by
    have h2 := k.w094242 m n _ hm (hg σ)
    have h3 : (0 : ℝ) < a := ha
    rw [v812545 k hm h.coordinate σ (hg σ) ha, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (Real.rpow_pos_of_pos h3 _).ne' (ENNReal.toReal_pos h2.1.ne' h2.2.1.ne).ne', Real.log_rpow h3]
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  rw [w377979 k hp h.coordinate d1 d2 hm hA hM hs hs', w885298, w924379, hw]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  rw [← finrank_mul_finrank ℚ F E, Nat.cast_mul]
  field_simp
  ring

theorem w680951 (k : w260015) : w814609 := by
  intro E _ _ C 𝒳 f i m hf hm
  refine ⟨fun t ht => ?_, fun n ξ s t a h ha => ?_⟩
  · obtain ⟨d, M, e, -, -, -, -, w066881, -, he⟩ := w630211 k hf hm ht
    have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 w066881
    obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := M) le_rfl
    exact ⟨_, fun j => e (r j), fun j => r j, e.finrank_eq.symm, hr.map' e.toLinearMap e.ker, ht, fun j => he _⟩
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', h0, hw, hc⟩ := v761929 k hf hm h
  have hg := fun σ => k.gauge E _ (k.w395860 E C).1 d t m h.coordinate d1 d2 hm σ n s
  have a0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  refine ⟨hw ▸ h0, hw.trans hc, fun σ => ?_, fun σ c => ?_, fun w005195 s' t' h' => ?_⟩
  · have h1 := (hg σ).2.2 hs
    have h2 := k.w094242 m n _ hm h1
    rw [v812545 k hm h.coordinate σ h1 ha]
    refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 a0) ENNReal.coe_ne_top).ne' h2.1.ne',
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) h2.2.1, fun c hc => ?_⟩
    rw [k.points E C a σ m n s t _ h.coordinate]
    exact ⟨ENNReal.mul_pos a0 (h1.pos c hc).ne', ENNReal.mul_lt_top ENNReal.coe_lt_top (h1.finite c)⟩
  · rw [k.points E C a σ m n s t _ h.coordinate, (hg σ).1, k.w144733]
  · have hp : v624124 (𝟙 C.X) := by
      simpa [w285463.v624124] using IsPullback.id_horiz C.hom
    simpa using (w421296 k E E C C _ 𝒳 f i hp hf m n w005195 s' t' 1 hm h' one_pos).symm.trans
      (w421296 k E E C C _ 𝒳 f i hp hf m n ξ s t a hm h ha)

theorem w153102 (k : w260015) : w906366 := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf hg
  rw [← ((k.w842758 F E C).2 C' p hp).1] at hg ⊢
  have h : ∀ m, 0 < m → finrank (𝓞 E) (v019152 C' f i m) = finrank E (C'.w112251 ∅ m) := fun m hm => by
    obtain ⟨t, ht, -⟩ := (k.w395860 E C').1.1
    obtain ⟨n, ξ, s, h⟩ := (w680951 k E C' 𝒳 f i m hf hm).1 t ht
    obtain ⟨d, M, d1, -, -, -, hs, -⟩ := v761929 k hf hm h
    rw [h.rank, ← (w147235.w485950 C' k.tow032377 ht d1 m s).2 hs.2, finrank_span_eq_card, Fintype.card_fin]
    exact hs.1.map' ((LinearMap.toSpanSingleton C'.field _ (v440608 E m (D E _ t))).restrictScalars E)
      (LinearMap.ker_eq_bot.2 (w147235.v754893 C' k.tow032377 ht m).1)
  exact ⟨(h 1 one_pos).trans (k.w156149 E C' hg).1, fun m hm => (h m (by omega)).trans ((k.w156149 E C' hg).2 m hm)⟩

end w439130.w893729.w052580
