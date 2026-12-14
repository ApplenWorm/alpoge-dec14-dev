import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w237915

open AlgebraicGeometry CategoryTheory

theorem w456739 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (w573381 : v ∈ P)
    (hinv : v ≠ 0 → v⁻¹ ∉ P) : P.valuation v < 1 := by
  by_cases h0 : v = 0
  · subst h0; simp
  rcases lt_or_eq_of_le ((P.valuation_le_one_iff v).2 w573381) with h | h
  · exact h
  · exfalso; apply hinv h0
    rw [← P.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem v093008 {K : Type} [Field K] (P : ValuationSubring K) {v : K} (w573381 : v ∈ P)
    (hinv : v⁻¹ ∈ P) (h0 : v ≠ 0) : P.valuation v = 1 := by
  have hu : IsUnit (⟨v, w573381⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨v⁻¹, hinv⟩ : P) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (P.valuation_eq_one_iff _).1 hu

def small {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K)
    (T : Set (ValuationSubring K)) : Ideal B where
  carrier := {f | ∀ P ∈ T, (B : Set K) ⊆ P → P.valuation f.1 < 1}
  add_mem' {a b} ha hb P hP w638418 := by
    show P.valuation (a.1 + b.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt (ha P hP w638418) (hb P hP w638418))
  zero_mem' P _ _ := by simp
  smul_mem' c a ha P hP w638418 := by
    show P.valuation (c.1 * a.1) < 1
    have h1 : P.valuation c.1 ≤ 1 := (P.valuation_le_one_iff _).2 (w638418 c.2)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) (ha P hP w638418)

theorem w761242 {X Z : Scheme.{0}} (z : Z ⟶ X) (U : X.Opens) (w : Z) (hw : z w ∈ U)
    (a : Γ(X, U)) (ha : z.app U a = 0) :
    X.presheaf.germ U (z w) hw a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (z w)) := by
  intro hu
  have := hu.map (z.stalkMap w).hom
  rw [Scheme.Hom.germ_stalkMap_apply, ha, map_zero] at this
  exact not_isUnit_zero this

theorem w809505 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x : X} (h : x ∈ U) :
    genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 ⟨x, trivial, h⟩

theorem v049065 {R K : Type} [CommRing R] [Field K] [Algebra R K] {X : Scheme.{0}} [IsIntegral X]
    (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (w873894 : (B : Set K) = e '' v124024 U) {s : X.functionField} (hs : s ∈ v124024 U) :
    e s ∈ B := by
  show e s ∈ (B : Set K)
  rw [w873894]
  exact ⟨s, hs, rfl⟩

theorem w671675 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R))
    [IsProper t] (hC : w615998) (hS : v768034) {U : X.Opens} (hU : IsAffineOpen U)
    (hg : genericPoint X ∈ U) (W : ValuationSubring X.functionField) (hW : v124024 U ⊆ W) :
    ∃ x ∈ U, w685947 W (w461946 x) ∧ ∀ x', w685947 W (w461946 x') → x' = x := by
  obtain ⟨x, hxU, hx⟩ := ((hS R X t U hg).2.2 hU).2 W hW
  obtain ⟨x0, -, hu⟩ := hC R X t W (fun a => hW ((hS R X t U hg).1 a))
  exact ⟨x, hxU, hx, fun x' h' => (hu x' h').trans (hu x hx).symm⟩

theorem w029216 {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K)
    (P : ValuationSubring K) (y : X) (hP : (P : Set K) = e '' w461946 y) :
    w685947 (P.comap e.toRingHom) (w461946 y) := by
  have h1 : ∀ f, f ∈ P.comap e.toRingHom ↔ f ∈ w461946 y := by
    intro f
    rw [ValuationSubring.mem_comap]
    show e f ∈ (P : Set K) ↔ _
    rw [hP]
    exact ⟨fun ⟨g, hg, hgf⟩ => e.injective hgf ▸ hg, fun h => ⟨f, h, rfl⟩⟩
  refine ⟨fun f hf => (h1 f).2 hf, fun f hf w573381 => (h1 _).1 ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, w573381, inv_one]

theorem w420304 {R K : Type} [CommRing R] [Field K] [Algebra R K] {X Z : Scheme.{0}} [IsIntegral X]
    (t : X ⟶ Spec (.of R)) [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
    (e : X.functionField ≃+* K) (he : ∀ a, e (v996365 t a) = algebraMap R K a) (hC : w615998)
    (hS : v768034) {U : X.Opens} (hU : IsAffineOpen U) (hg : genericPoint X ∈ U)
    (B : Subalgebra R K) (w873894 : (B : Set K) = e '' v124024 U) :
    Algebra.FormallyUnramified R
      (B ⧸ small B {P | ∃ y ∈ Set.range z, (P : Set K) = e '' w461946 y}) := by
  set T := {P : ValuationSubring K | ∃ y ∈ Set.range z, (P : Set K) = e '' w461946 y}
  have hV : IsAffineOpen (z ⁻¹ᵁ U) := hU.preimage z
  let φ : R →+* Γ(X, U) :=
    (t.appLE ⊤ U (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let ψ : Γ(X, U) →+* Γ(Z, z ⁻¹ᵁ U) := (z.app U).hom
  have hψ : Function.Surjective ψ := z.app_surjective U hU
  have hfu : (ψ.comp φ).FormallyUnramified := by
    have h1 := Etale.etale_appLE (z ≫ t) (isAffineOpen_top (Spec (.of R))) hV
      (fun _ _ => trivial)
    have h2 : ψ.comp (t.appLE ⊤ U (fun _ _ => trivial)).hom =
        ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE z t ⊤ U (z ⁻¹ᵁ U) (fun _ _ => trivial) le_rfl,
        Scheme.Hom.appLE_eq_app]
      rfl
    have h3 : ψ.comp φ = ((z ≫ t).appLE ⊤ (z ⁻¹ᵁ U) (fun _ _ => trivial)).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom := by
      rw [← h2]; rfl
    rw [h3]
    refine RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective ?_)
      h1.formallyUnramified
    exact Function.RightInverse.surjective (g := (Scheme.ΓSpecIso (.of R)).hom.hom)
      (fun x => by simp)
  let α : Γ(X, U) →+* B := (e.toRingHom.comp (X.presheaf.germ U _ hg).hom).codRestrict B
    (fun a => v049065 e w873894 ⟨hg, a, rfl⟩)
  have hα : Function.Surjective α := by
    rintro ⟨b, hb⟩
    have : b ∈ e '' v124024 U := by rw [← w873894]; exact hb
    obtain ⟨s, ⟨h, a, rfl⟩, rfl⟩ := this
    exact ⟨a, rfl⟩
  have w441061 : RingHom.ker ψ ≤ RingHom.ker ((Ideal.Quotient.mk (small B T)).comp α) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rintro P ⟨_, ⟨w, rfl⟩, hP⟩ w638418
    have hW : v124024 U ⊆ P.comap e.toRingHom := fun s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]; exact w638418 (v049065 e w873894 hs)
    obtain ⟨x, hxU, -, hu⟩ := w671675 t hC hS hU hg _ hW
    have hy : z w ∈ U := (hu _ (w029216 e P _ hP)) ▸ hxU
    have hm := w761242 z U w hy a ha
    set s := X.presheaf.germ U (z w) hy a
    have : Nonempty U := ⟨⟨_, hg⟩⟩
    have hs : e (algebraMap _ X.functionField s) = (α a).1 := by
      rw [Scheme.algebraMap_germ_eq_germToFunctionField X hy a]
      rfl
    rw [← hs]
    apply w456739
    · show _ ∈ (P : Set K)
      rw [hP]
      exact ⟨_, RingHom.mem_range.2 ⟨s, rfl⟩, rfl⟩
    · intro h0 w731994
      have : (e (algebraMap _ X.functionField s))⁻¹ ∈ (P : Set K) := w731994
      rw [hP] at this
      obtain ⟨g, hg', w112245⟩ := this
      obtain ⟨s', rfl⟩ := RingHom.mem_range.1 hg'
      have h1 : algebraMap (X.presheaf.stalk (z w)) X.functionField (s * s') =
          algebraMap (X.presheaf.stalk (z w)) X.functionField 1 := by
        apply e.injective
        rw [map_mul, map_mul, w112245, map_one, map_one, mul_inv_cancel₀ h0]
      have h2 := IsFractionRing.injective (X.presheaf.stalk (z w)) X.functionField h1
      exact (IsLocalRing.mem_maximalIdeal _).1 hm (IsUnit.of_mul_eq_one s' h2)
  let g := ψ.liftOfSurjective hψ ⟨(Ideal.Quotient.mk (small B T)).comp α, w441061⟩
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := hα b
    exact ⟨ψ a, by simp [g, RingHom.liftOfSurjective_comp_apply]⟩
  have key : g.comp (ψ.comp φ) = algebraMap R (B ⧸ small B T) := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply]
    simp only [g, RingHom.liftOfSurjective_comp_apply]
    rw [← Ideal.Quotient.mk_algebraMap, RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    show e (X.presheaf.germ U _ hg (φ r)) = algebraMap R K r
    rw [← he]
    congr 1
    simp only [φ, v996365, Scheme.Hom.appLE, RingHom.comp_apply, CommRingCat.hom_comp]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  rw [← RingHom.formallyUnramified_algebraMap, ← key]
  exact RingHom.FormallyUnramified.comp hfu (RingHom.FormallyUnramified.of_surjective hgs)

end w237915

theorem w237915 : w711249 := by
  intro hB R K _ _ _ X Z _ t _ _ z _ _ e he
  classical
  have hS := hB.sections' R X t
  have hE := hB.w003995 R K X t e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ genericPoint X ∈ U ∧
    (c.1 : Set K) = e '' v124024 U ∧ w449565 c.1 c.2}, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro c ⟨U, -, -, -, h⟩
    exact h
  · intro W hW
    obtain ⟨x, hx, -⟩ := hB.w150478 R X t (W.comap e.toRingHom) (fun a => by
      rw [ValuationSubring.mem_comap]
      show e _ ∈ W
      rw [he]
      exact hW a)
    obtain ⟨U, B, y, hxU, hU, w873894, hch⟩ := hE x
    have hg := w237915.w809505 hxU
    refine ⟨(B, y), ⟨U, hU, hg, w873894, hch⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' v124024 U := by rw [← w873894]; exact hb
    obtain ⟨s, hs, rfl⟩ := hb'
    have h1 := hx.1 (((hS U hg).2.1 s).1 hs x hxU)
    rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
    exact h1
  · intro W c hc c' hc' w673740 w713643 b hb
    obtain ⟨U, hU, hg, w873894, -⟩ := hc
    obtain ⟨U', hU', hg', w988025, -⟩ := hc'
    have sub : ∀ {V : X.Opens} {B : Subalgebra R K}, (B : Set K) = e '' v124024 V →
        (B : Set K) ⊆ W → v124024 V ⊆ W.comap e.toRingHom := fun w648258 w739831 s hs => by
      rw [SetLike.mem_coe, ValuationSubring.mem_comap]
      exact w739831 (w237915.v049065 e w648258 hs)
    obtain ⟨x, hxU, hx, -⟩ :=
      w237915.w671675 t hB.w150478 hB.sections' hU hg _ (sub w873894 w673740)
    obtain ⟨x', w181987, hx', hu'⟩ :=
      w237915.w671675 t hB.w150478 hB.sections' hU' hg' _ (sub w988025 w713643)
    have w070771 : x ∈ U' := (hu' x hx) ▸ w181987
    have hb2 : b ∈ e '' v124024 U' := by rw [← w988025]; exact hb
    obtain ⟨s', hs', rfl⟩ := hb2
    have w931276 := ((hS U' hg').2.1 s').1 hs' x w070771
    obtain ⟨s, hs, hs0, hsi, hss⟩ := ((hS U hg).2.2 hU).1 x hxU s' w931276
    refine ⟨e s, w237915.v049065 e w873894 hs, ?_, ?_⟩
    · apply w237915.v093008
      · exact w673740 (w237915.v049065 e w873894 hs)
      · have h1 := hx.1 hsi
        rw [SetLike.mem_coe, ValuationSubring.mem_comap] at h1
        simpa using h1
      · simpa using hs0
    · rw [← map_mul]
      exact w237915.v049065 e w873894 hss
  · rintro c ⟨U, hU, hg, w873894, -⟩
    exact ⟨w237915.small c.1 _, fun f hf P hP w860387 => hf P hP w860387,
      w237915.w420304 t z e he hB.w150478 hB.sections' hU hg c.1 w873894⟩

end w439130.w285463
