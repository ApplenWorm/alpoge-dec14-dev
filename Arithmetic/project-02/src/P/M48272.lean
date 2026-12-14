import P.M83343
import P.M05806

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem w815011 : w123865 → v342224 → w150497 → w240853 → w233111 → w828840 → w039731 := by
  intro hS w840653 w686387 hSU w252588 hPR F _ _ C O 𝒳 _ t _ i hO w967377 w982678
  have : IsDiscreteValuationRing O := (w840653 F O hO).1
  obtain ⟨e, he1, w441559, w166399⟩ := w252588 F C O 𝒳 t i w982678
  refine ⟨e, he1, fun d hd U θ hU => ?_⟩
  obtain ⟨V, hUV, g, w639430, w814983, w220781⟩ := hU
  letI := (t.appLE V U hUV).hom.toAlgebra
  obtain ⟨δ, w321252, w692944, hδ⟩ := w220781
  have : Nonempty U := ⟨⟨_, g⟩⟩
  obtain ⟨B, hB, hfin, w762077, w418967, hnormal, hloc⟩ :=
    hPR F C O 𝒳 t i e U w967377 he1 w441559 w166399 w639430 g
  have kill : ∀ r : Base t, d (e (algebraMap (Base t) 𝒳.functionField r)) = 0 := by
    have hA : IsAffineOpen (⊤ : (Spec (.of O)).Opens) := isAffineOpen_top _
    let x0 : (⊤ : (Spec (.of O)).Opens) := ⟨t (genericPoint 𝒳), trivial⟩
    letI := (Spec (.of O)).presheaf.algebra_section_stalk x0
    have hL := hA.isLocalization_stalk x0
    let ψ := (t.stalkMap (genericPoint 𝒳)).hom
    have hbase : ∀ c : Γ(Spec (.of O), ⊤),
        d (e (ψ (algebraMap Γ(Spec (.of O), ⊤) ((Spec (.of O)).presheaf.stalk x0) c))) = 0 := by
      intro c
      have h1 : ψ (algebraMap Γ(Spec (.of O), ⊤) ((Spec (.of O)).presheaf.stalk x0) c) =
          v996365 t ((Scheme.ΓSpecIso (.of O)).hom c) := by
        simp only [v996365, CommRingCat.hom_comp, RingHom.comp_apply,
          CategoryTheory.Iso.hom_inv_id_apply]
        exact Scheme.Hom.germ_stalkMap_apply t ⊤ (genericPoint 𝒳) trivial c
      rw [h1, he1, Derivation.map_algebraMap]
    intro (r : (Spec (.of O)).presheaf.stalk x0)
    show d (e (ψ r)) = 0
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (hA.primeIdealOf x0).asIdeal.primeCompl r
    have w713276 :
        e (ψ (algebraMap Γ(Spec (.of O), ⊤) ((Spec (.of O)).presheaf.stalk x0) s)) ≠ 0 :=
      (((IsLocalization.map_units ((Spec (.of O)).presheaf.stalk x0) s).map ψ).map e).ne_zero
    refine w599716.w436264 d w713276 ?_ (hbase a) (hbase s)
    rw [← map_mul, ← map_mul]
    exact congrArg (fun w => e (ψ w)) hs
  let D' : Derivation (Base t) 𝒳.functionField 𝒳.functionField :=
    { toFun := fun f => e.symm (d (e f))
      map_add' := fun a b => by simp
      map_smul' := fun r f => by
        simp only [Algebra.smul_def, map_mul, Derivation.leibniz, kill, add_zero,
          smul_eq_mul, RingHom.id_apply, RingEquiv.symm_apply_apply, Algebra.algebraMap_self,
          mul_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by simp [Derivation.leibniz, smul_eq_mul] }
  set θ' : C.field := e (D'.liftKaehlerDifferential θ) with w425588
  let φ : Γ(𝒳, U) →+* C.field := e.toRingHom.comp (𝒳.presheaf.germ U _ g).hom
  have hφ : ∀ a, d (φ a) = φ (δ a) * θ' := by
    intro a
    have h1 := congrArg D'.liftKaehlerDifferential (hδ a)
    rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.map_smul] at h1
    have h2 := congrArg e h1
    simpa [D', φ, θ'] using h2
  have w108594 : ∀ a, φ a ∈ B := by
    intro a
    show φ a ∈ (B : Set C.field)
    rw [hB]
    exact ⟨_, ⟨g, a, rfl⟩, rfl⟩
  have w290233 : ∀ b ∈ B, ∃ a, φ a = b := by
    intro b hb
    have hb' : b ∈ (B : Set C.field) := hb
    rw [hB] at hb'
    obtain ⟨s, ⟨hg, a, rfl⟩, rfl⟩ := hb'
    exact ⟨a, rfl⟩
  have w086685 : ¬ ∀ a, d (φ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap B C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := w290233 _ x.2
    obtain ⟨b, hb⟩ := w290233 _ y.2
    refine w599716.w436264 d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have w592488 : θ' ≠ 0 := by
    intro h0
    exact w086685 fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, φ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact w086685 fun a => by rw [hφ a, hc a, zero_mul]
  have hinj : Function.Injective φ :=
    e.injective.comp (germ_injective_of_isIntegral 𝒳 _ g)
  have w362117 : ∀ a ∈ B, d a / θ' ∈ B := by
    intro a ha
    obtain ⟨x, rfl⟩ := w290233 a ha
    rw [hφ x, mul_div_cancel_right₀ _ w592488]
    exact w108594 _
  have hft : Algebra.FiniteType Γ(Spec (.of O), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := w321252
    exact P.toGenerators.finiteType
  refine ⟨B, θ', ⟨w592488, hfin, w762077, w418967, w362117, ?_, hnormal, ?_⟩, hB, ?_, ?_⟩
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      w686387 _ _ _ δ φ hft w692944 hex hinj W (fun b => hW (w108594 b))
    refine ⟨φ u / φ (δ u), hu3, φ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro W w430579 hW z hz
    obtain ⟨s, hs, hs0, w585401, w240261⟩ := hloc W w430579 hW z hz
    have h1 : d (s * z) / θ' ∈ W := hW (w362117 _ w240261)
    have h2 : d s / θ' ∈ W := hW (w362117 _ hs)
    have heq : d z / θ' = s⁻¹ * (d (s * z) / θ' - z * (d s / θ')) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem w585401 (sub_mem h1 (mul_mem hz h2))
  · intro y hy w387345
    have w480449 := (formallySmooth_stalkMap_iff V w814983 U w639430 hUV hy).mp w387345
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have w190414 : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := hSU _ _ δ w321252 w190414 (w639430.primeIdealOf ⟨y, hy⟩).asIdeal w480449
    refine ⟨𝒳.presheaf.germ U _ g b, ⟨g, b, rfl⟩, ?_⟩
    have key :
        e.symm (d (e (𝒳.presheaf.germ U _ g b)) / θ') = 𝒳.presheaf.germ U _ g (δ b) := by
      have h := hφ b
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
      rw [h, mul_div_cancel_right₀ _ w592488, RingEquiv.symm_apply_apply]
    rw [key]
    letI := 𝒳.presheaf.algebra_section_stalk ⟨y, hy⟩
    have hL := w639430.isLocalization_stalk ⟨y, hy⟩
    have hu0 : IsUnit (algebraMap Γ(𝒳, U) (𝒳.presheaf.stalk y) (δ b)) :=
      IsLocalization.map_units (𝒳.presheaf.stalk y) (⟨δ b, hb⟩ :
        (w639430.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl)
    have hu : IsUnit (𝒳.presheaf.germ U y hy (δ b)) := hu0
    have halg :
        algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField (𝒳.presheaf.germ U y hy (δ b)) =
        𝒳.presheaf.germ U _ g (δ b) :=
      Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 hy (δ b)
    refine ⟨?_, ⟨_, halg⟩, ⟨(hu.unit⁻¹ : (𝒳.presheaf.stalk y)ˣ), ?_⟩⟩
    · intro h0
      apply hb
      have : δ b = 0 := germ_injective_of_isIntegral 𝒳 _ g (by rw [h0, map_zero])
      rw [this]
      exact Ideal.zero_mem _
    · rw [← halg]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, IsUnit.val_inv_mul, map_one]
  · rintro _ ⟨_, b, rfl⟩
    have key :
        e.symm (d (e (𝒳.presheaf.germ U _ g b)) / θ') = 𝒳.presheaf.germ U _ g (δ b) := by
      have h := hφ b
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
      rw [h, mul_div_cancel_right₀ _ w592488, RingEquiv.symm_apply_apply]
    rw [key]
    exact hδ b

end w439130.w893729.Scheme
