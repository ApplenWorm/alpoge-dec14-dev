import P.M30914
import P.M12067
import P.M05806
import P.M60692
import P.M27347

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential w285463 TopologicalSpace
open scoped TensorProduct

open w680973 in
theorem w680973 : w124432 := by
  intro w537204 hI E A _ _ _ _ _ _ C _ _ 𝒳 t i hM d hd U δ' h hch
  obtain ⟨_, e, hg, hc, hr, hloc, hrange⟩ := hI E A C 𝒳 t i hM
  have := hM.proper
  have hη : genericPoint 𝒳 ∈ U := hg ▸ h
  obtain ⟨V, hUV, hU, hV, δ, w472162, w321252, w692944⟩ := hch
  let := (t.appLE V U hUV).hom.toAlgebra
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra A Γ(𝒳, U) := (v054334 t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := v243971 C i U h
  have hγ : ∀ a, e (𝒳.presheaf.germ U _ hη a) = γ a := hr U hη h
  have w652225 : Function.Injective γ := fun a b hab =>
    germ_injective_of_isIntegral 𝒳 _ hη (e.injective (by rw [hγ, hγ, hab]))
  have w435074 : ∀ a : A, γ (v054334 t U a) = algebraMap A C.field a := fun a => by
    rw [← hγ, ← hc]
    exact congrArg e (w161832 t U hη a)
  let ψ : Γ(𝒳, U) →ₐ[A] C.field := { γ with commutes' := w435074 }
  have w108594 : ∀ a, γ a ∈ ψ.range := fun a => ⟨a, rfl⟩
  obtain ⟨hS1, hS2, w890022⟩ := w537204.sections A 𝒳 t U hη
  obtain ⟨w578794, w224482⟩ := w890022 hU
  obtain ⟨-, eL, w842380⟩ := w537204.w345368 E C
  have w844436 := (w537204.w592527 𝒳).2.2 U hη
  have w613851 : ∀ a : A, e (v996365 t a) = algebraMap E C.field (algebraMap A E a) := fun a => by
    rw [hc, IsScalarTower.algebraMap_apply A E C.field]
  have w076920 : ∀ a : A, a ≠ 0 → v996365 t a ≠ 0 := fun a ha h0 => by
    have := w613851 a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap E C.field).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A E)] at this
    exact ha this
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ w461946 (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(w842380 x).1]
  have w434634 : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    obtain ⟨s, rfl⟩ := hb
    refine (hmem x _).mpr ?_
    change e.symm (γ s) ∈ _
    rw [← hγ, e.symm_apply_apply]
    exact (w844436 s _ hx).1
  have w762077 : IsFractionRing ψ.range C.field := by
    have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    exact congrArg₂ (· / ·) (hγ a) (hγ b)
  obtain ⟨θ, hφ⟩ := v075329 w537204.cramer δ w321252 w692944 γ w652225 (fun a => d (γ a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := v929462 U t hUV hη a
      obtain ⟨x, y, hxy⟩ := w939279 t r
      have : γ (algebraMap _ _ a) = algebraMap E C.field (algebraMap A E x / algebraMap A E y) := by
        rw [← hγ, map_div₀, ← w613851, ← w613851, ← map_div₀, ← hxy]
        exact congrArg e hr
      rw [this, Derivation.map_algebraMap])
  simp only [smul_eq_mul] at hφ
  have w086685 : ¬ ∀ a, d (γ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ψ.range) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap ψ.range C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    refine Scheme.w599716.w436264 d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have w592488 : θ ≠ 0 := fun h0 => w086685 fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, γ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact w086685 fun a => by rw [hφ a, hc a, zero_mul]
  have w362117 : ∀ a ∈ ψ.range, d a / θ ∈ ψ.range := by
    rintro _ ⟨x, rfl⟩
    change d (γ x) / θ ∈ _
    rw [hφ x, mul_div_cancel_right₀ _ w592488]
    exact w108594 _
  have hft : Algebra.FiniteType Γ(Spec (.of A), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := w321252
    exact P.toGenerators.finiteType
  have w817746 : ∀ W : ValuationSubring C.field, w285463.Over E W → (ψ.range : Set C.field) ⊆ W →
      ∃ x, i x ∈ U ∧ ∀ z, z ∈ W ↔ e.symm z ∈ w461946 (i x) := by
    intro W hW w739831
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have w074283 : v124024 U ⊆ W' := by
      rintro _ ⟨_, s, rfl⟩
      show e _ ∈ W
      rw [hγ]
      exact w739831 (w108594 s)
    obtain ⟨y, hyU, w028397, w133394⟩ := w224482 W' w074283
    have hyr : y ∈ Set.range i := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (w609584 t U a y hyU).mp ((w844436 _ y hyU).2.mp ?_) hay
      erw [w161832 t U hη a]
      refine ⟨w076920 a ha, (hS2 _).mp (hS1 a) y hyU, ?_⟩
      apply w133394 _ ((hS2 _).mp (hS1 a) y hyU)
      rw [Scheme.w441846.v093008 W' (w076920 a ha)]
      constructor
      · show e (v996365 t a) ∈ W
        rw [w613851]; exact hW _
      · show e (v996365 t a)⁻¹ ∈ W
        rw [map_inv₀, w613851, ← map_inv₀]; exact hW _)
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := w028397 ((hmem x f).mp hf)
      simpa [W'] using this
    refine ⟨x, hyU, fun z => ⟨fun hz => (hmem x z).mp ?_, fun hz => hVW z ((hmem x z).mpr hz)⟩⟩
    rcases (eL x).1.mem_or_inv_mem z with h | h
    · exact h
    by_cases w333658 : z = 0
    · rw [w333658]; exact zero_mem _
    have w573381 : W'.valuation (e.symm z⁻¹) = 1 := by
      rw [Scheme.w441846.v093008 W' (by simpa using w333658)]
      constructor
      · show e (e.symm z⁻¹) ∈ W
        simpa using hVW _ h
      · show e (e.symm z⁻¹)⁻¹ ∈ W
        simpa using hz
    have := w133394 _ ((hmem x _).mp h) w573381
    rw [hmem]; simpa using this
  refine ⟨ψ.range, θ, rfl, ⟨w592488, ?_, w762077, ?_, w362117, ?_, ?_, ?_, ?_⟩, fun a => w472162 a ▸ hφ a⟩
  · have : Algebra.FiniteType A Γ(𝒳, U) := RingHom.finiteType_algebraMap.mp (w434749 t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · intro k _ _
    have w911673 := w805727 t U hM.reduced hU k
    let E : k ⊗[A] ψ.range ≃ₐ[A] Γ(𝒳, U) ⊗[A] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ w652225).symm).trans
        (Algebra.TensorProduct.comm A k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      Scheme.w795483 w537204.tow123865 _ _ _ δ γ hft w692944 hex w652225 W (fun b => hW (w108594 b))
    refine ⟨γ u / γ (δ u), hu3, γ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro z hz
    by_contra hn
    let I : Ideal Γ(𝒳, U) :=
      { carrier := {b | γ b * z ∈ ψ.range}
        add_mem' := fun {a b} ha hb => by
          show γ (a + b) * z ∈ ψ.range
          rw [map_add, add_mul]
          exact add_mem ha hb
        zero_mem' := by
          show γ 0 * z ∈ ψ.range
          rw [map_zero, zero_mul]
          exact zero_mem _
        smul_mem' := fun c a ha => by
          show γ (c * a) * z ∈ ψ.range
          rw [map_mul, mul_assoc]
          exact mul_mem (w108594 c) ha }
    obtain ⟨p, hp, hIp, hpd⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors A).map (v054334 t U)) (by
      rw [Set.disjoint_left]
      rintro _ hb ⟨c, hc, rfl⟩
      refine hn ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
      rw [Algebra.smul_def, ← w435074]
      exact hb)
    let y : 𝒳 := hU.fromSpec (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U))
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hyb : ∀ s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ↔ s ∉ p := fun s => by
      change (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U)) ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    obtain ⟨x, hx⟩ := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (w609584 t U a y hyU).mp ((hyb _).mpr fun hap => ?_) hay
      exact Set.disjoint_left.mp hpd hap ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩)
    have hzx := (hmem x z).mp (hz _ (eL x).2 (w434634 x (hx ▸ hyU)))
    rw [hx] at hzx
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, w585401, _, b, hb⟩ := w578794 y hyU _ hzx
    refine (hyb s).mp ((w844436 s y hyU).2.mp ⟨hs0, (w844436 s y hyU).1, w585401⟩) (hIp ⟨b, ?_⟩)
    change γ b = γ s * z
    rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
  · intro W w430579 hW z hz
    obtain ⟨x, hx, hWx⟩ := w817746 W w430579 hW
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, w585401, _, b, hb⟩ := w578794 _ hx _ ((hWx z).mp hz)
    have hb' : γ b = γ s * z := by rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
    have w936455 : γ s ≠ 0 := by rw [← hγ]; simpa using hs0
    have hsi : (γ s)⁻¹ ∈ W := by rw [hWx, ← hγ]; simpa using w585401
    have h1 : d (γ s * z) / θ ∈ W := hW (w362117 _ (hb' ▸ w108594 b))
    have h2 : d (γ s) / θ ∈ W := hW (w362117 _ (w108594 s))
    have heq : d z / θ = (γ s)⁻¹ * (d (γ s * z) / θ - z * (d (γ s) / θ)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem hsi (sub_mem h1 (mul_mem hz h2))
  · intro W w430579 hW
    obtain ⟨x, hx, hWx⟩ := w817746 W w430579 hW
    have w480449 := (formallySmooth_stalkMap_iff V hV U hU hUV hx).mp (v275329 C hM.fibre x)
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have w190414 : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := Scheme.w632575 w537204.tow123865 _ _ δ w321252 w190414 (hU.primeIdealOf ⟨_, hx⟩).asIdeal w480449
    have hbo : i x ∈ 𝒳.basicOpen (δ b) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen] at hb
      have hb' : hU.fromSpec (hU.primeIdealOf ⟨_, hx⟩) ∈ 𝒳.basicOpen (δ b) := hb
      rwa [hU.fromSpec_primeIdealOf] at hb'
    obtain ⟨h0, -, hinv⟩ := (w844436 _ _ hx).2.mpr hbo
    have w918091 : γ (δ b) ≠ 0 := by rw [← hγ]; simpa using h0
    refine ⟨γ b, w108594 b, by rw [hφ]; exact mul_ne_zero w918091 w592488, ?_⟩
    have : θ / d (γ b) = (γ (δ b))⁻¹ := by rw [hφ]; field_simp
    rw [this, hWx, ← hγ]
    simpa using hinv

end w439130.w893729.w052580
