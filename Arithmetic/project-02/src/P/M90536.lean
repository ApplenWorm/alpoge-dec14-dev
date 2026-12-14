import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

section w675596

open Polynomial IsLocalRing

def w505177 {M : v827334} (Γ : w233111 M) : M.O →+* Γ.V where
  toFun c := ⟨algebraMap M.O M.K c, Γ.base c⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

def w282918 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) : Γ.V →+* W where
  toFun f := ⟨i (AdjoinRoot.of _ f.1), (hW f.1).2 f.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem w143337 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) :
    IsLocalHom (w282918 Γ i W hW) := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨u, hu⟩ := hf
  let ι : M.K →+* M'.K := i.toRingHom.comp (AdjoinRoot.of (h.map (algebraMap M.O M.K)))
  have h1 : ι f.1 * (u⁻¹ : Wˣ).1.1 = 1 := by
    have := congrArg Subtype.val u.mul_inv
    rw [Subring.coe_mul, hu] at this
    exact this
  have w029106 : f.1 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ι f.1⁻¹ ∈ W := by
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h1]
    exact (u⁻¹ : Wˣ).1.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, (hW _).1 h2⟩, by ext; simp [w029106]⟩

theorem w019585 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (w295639 : h.Monic) :
    i (AdjoinRoot.root _) ∈ W := by
  have hint : IsIntegral W (i (AdjoinRoot.root (h.map (algebraMap M.O M.K)))) := by
    refine ⟨h.map ((w282918 Γ i W hW).comp (w505177 Γ)), w295639.map _, ?_⟩
    rw [eval₂_map]
    have e1 := hom_eval₂ h ((AdjoinRoot.of (h.map (algebraMap M.O M.K))).comp
      (algebraMap M.O M.K)) i.toRingHom (AdjoinRoot.root _)
    rw [← eval₂_map, AdjoinRoot.eval₂_root, map_zero] at e1
    exact e1.symm
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem w915933 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (w295639 : h.Monic)
    (a : M'.O) : algebraMap M'.O M'.K a ∈ W := by
  obtain ⟨b, rfl⟩ := e.surjective a
  induction b using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    change ((algebraMap M'.O M'.K).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ W
    rw [hom_eval₂, eval₂_eq_sum_range]
    refine sum_mem fun k _ => mul_mem ?_ (pow_mem ?_ _)
    · change algebraMap _ M'.K (e (AdjoinRoot.of h _)) ∈ W
      rw [he]
      exact (hW _).2 (Γ.base _)
    · change algebraMap _ M'.K (e (AdjoinRoot.root h)) ∈ W
      rw [hr]
      exact w019585 Γ i W hW w295639

def w167100 {M' : v827334} (W : ValuationSubring M'.K)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : M'.O →+* W :=
  (algebraMap M'.O M'.K).codRestrict W hb

end w675596

section w981234

open Polynomial IsLocalRing

theorem w297408 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) : IsLocalHom (w167100 W hb) := by
  have := w143337 Γ i W hW
  refine ((IsLocalRing.local_hom_TFAE _).out 4 1).mp ?_
  rw [← hmax, Ideal.map_le_iff_le_comap]
  intro m hm
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have h1 : w167100 W hb (((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) m) =
      w282918 Γ i W hW (w505177 Γ m) := Subtype.ext (he m)
  rw [h1]
  intro hu
  have h2 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
  have h3 : Γ.ρ (w505177 Γ m) = 0 := by
    rw [show w505177 Γ m = ⟨_, Γ.base m⟩ from rfl, Γ.const,
      (residue_eq_zero_iff _).2 hm, map_zero]
  rw [h3] at h2
  exact not_isUnit_zero h2

theorem w695385 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (w295639 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hb : ∀ a : M'.O, algebraMap M'.O M'.K a ∈ W) [Algebra M'.v760515 (ResidueField W)]
    (halg : ∀ a : M'.O, algebraMap M'.v760515 (ResidueField W) (residue M'.O a) = residue W ⟨_, hb a⟩)
    (z : Γ.V) (w592256 : Transcendental M.v760515 (Γ.ρ z)) :
    Transcendental M'.v760515 (residue W (w282918 Γ i W hW z)) := by
  have := w143337 Γ i W hW
  let g : M.O →+* M'.O := (e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)
  have : IsLocalHom g := ((IsLocalRing.local_hom_TFAE g).out 3 1).mp (le_of_eq hmax)
  letI : Algebra M.v760515 M'.v760515 := (ResidueField.map g).toAlgebra
  letI : Algebra M.v760515 (ResidueField W) :=
    ((algebraMap M'.v760515 (ResidueField W)).comp (algebraMap M.v760515 M'.v760515)).toAlgebra
  have : IsScalarTower M.v760515 M'.v760515 (ResidueField W) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ht : IsIntegral M.v760515 (residue M'.O (e (AdjoinRoot.root h))) := by
    refine ⟨h.map (residue M.O), w295639.map _, ?_⟩
    rw [eval₂_map]
    have h1 : (algebraMap M.v760515 M'.v760515).comp (residue M.O) = (residue M'.O).comp g :=
      ResidueField.map_comp_residue g
    rw [h1]
    have h2 := hom_eval₂ h (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
      (AdjoinRoot.root h)
    rw [AdjoinRoot.eval₂_root, map_zero] at h2
    exact h2.symm
  have : Algebra.IsIntegral M.v760515 M'.v760515 := ⟨fun y => by
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨b, rfl⟩ := e.surjective a
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      have hmem : residue M'.O (e (AdjoinRoot.mk h p)) ∈
          Algebra.adjoin M.v760515 {residue M'.O (e (AdjoinRoot.root h))} := by
        have h3 := hom_eval₂ p (AdjoinRoot.of h) ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O))
          (AdjoinRoot.root h)
        rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
        change ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)) (eval₂ _ _ p) ∈ _
        rw [h3]
        have h4 : ((residue M'.O).comp (e : AdjoinRoot h →+* M'.O)).comp (AdjoinRoot.of h) =
            (algebraMap M.v760515 M'.v760515).comp (residue M.O) := (ResidueField.map_comp_residue g).symm
        rw [h4, ← eval₂_map, ← aeval_def]
        exact aeval_mem_adjoin_singleton _ _
      exact adjoin_le_integralClosure ht hmem⟩
  refine Transcendental.extendScalars_of_isIntegral (R := M.v760515) M'.v760515 ?_
  have w441061 : RingHom.ker Γ.ρ ≤ RingHom.ker ((residue W).comp (w282918 Γ i W hW)) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    rw [RingHom.comp_apply, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h5 := (isUnit_of_map_unit _ _ hu).map Γ.ρ
    rw [hf] at h5
    exact not_isUnit_zero h5
  let w155750 : Γ.L →+* ResidueField W := (Γ.ρ.liftOfSurjective Γ.w069986) ⟨_, w441061⟩
  have hψ : ∀ f, w155750 (Γ.ρ f) = residue W (w282918 Γ i W hW f) :=
    fun f => RingHom.liftOfSurjective_comp_apply _ Γ.w069986 ⟨_, w441061⟩ f
  let ψ : Γ.L →ₐ[M.v760515] ResidueField W :=
    { w155750 with
      commutes' := fun r => by
        obtain ⟨m, rfl⟩ := residue_surjective r
        change w155750 (algebraMap M.v760515 Γ.L (residue M.O m)) =
          algebraMap M'.v760515 (ResidueField W) (ResidueField.map g (residue M.O m))
        rw [← Γ.const m, hψ, ResidueField.map_residue, halg]
        congr 1
        exact Subtype.ext (he m).symm }
  have w911673 : residue W (w282918 Γ i W hW z) = ψ (Γ.ρ z) := (hψ z).symm
  rw [Transcendental, w911673, isAlgebraic_algHom_iff ψ w155750.injective]
  exact w592256

end w981234

section w928719

open Polynomial IsLocalRing

def w505060 {M : v827334} (Γ : w233111 M) {h : M.O[X]} {M' : v827334}
    (i : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+* M'.K) (W : ValuationSubring M'.K)
    (hW : ∀ f, i (AdjoinRoot.of _ f) ∈ W ↔ f ∈ Γ.V) (e : AdjoinRoot h ≃+* M'.O)
    (he : ∀ a, algebraMap _ M'.K (e (AdjoinRoot.of h a)) =
      i (AdjoinRoot.of _ (algebraMap M.O M.K a)))
    (hr : algebraMap _ M'.K (e (AdjoinRoot.root h)) = i (AdjoinRoot.root _)) (w295639 : h.Monic)
    (hmax : (maximalIdeal M.O).map ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) =
      maximalIdeal M'.O)
    (hch : ∀ c ∈ M.w961102, (Algebra.adjoin M'.O ((fun f => i (AdjoinRoot.of _ f)) '' c.1),
      i (AdjoinRoot.of _ c.2)) ∈ M'.w961102) : w233111 M' :=
  have hb := w915933 Γ i W hW e he hr w295639
  have := w297408 Γ i W hW e he hmax hb
  letI : Algebra M'.v760515 (ResidueField W) := (ResidueField.map (w167100 W hb)).toAlgebra
  { V := W
    L := ResidueField W
    ρ := residue W
    w069986 := residue_surjective
    base := hb
    const := fun a => (ResidueField.map_residue (w167100 W hb) a).symm
    w630204 := by
      obtain ⟨c, hc, w093242, z, hz, w592256⟩ := Γ.w630204
      let S : Subalgebra M'.O M'.K := { W.toSubring with algebraMap_mem' := hb }
      refine ⟨_, hch c hc, fun x hx => ?_, w282918 Γ i W hW z, ?_,
        w695385 Γ i W hW e he w295639 hmax hb
          (fun a => ResidueField.map_residue _ a) z w592256⟩
      · refine Algebra.adjoin_le (S := S) ?_ hx
        rintro _ ⟨f, hf, rfl⟩
        exact (hW f).2 (w093242 hf)
      · change i (AdjoinRoot.of _ z.1) = i (AdjoinRoot.of _ c.2)
        rw [hz] }

end w928719

theorem w999795 : w779698 := by
  intro _ w644306 w006444 w313416 M Γ h w295639 hirr
  obtain ⟨M', e, i, he, hr, hch⟩ := w006444 M h w295639 hirr
  obtain ⟨_, _, _, w731517, _⟩ := w644306 M.O M.F h w295639 hirr
  have hmax : (IsLocalRing.maximalIdeal M.O).map
      ((e : AdjoinRoot h →+* M'.O).comp (AdjoinRoot.of h)) = IsLocalRing.maximalIdeal M'.O := by
    rw [← Ideal.map_map, w731517,
      ← IsLocalRing.maximalIdeal_comap (e : AdjoinRoot h →+* M'.O)]
    exact Ideal.map_comap_of_surjective _ e.surjective _
  refine ⟨M'.K, inferInstance, i, fun W W' hW hW' => ?_⟩
  have hV := w313416 M' (w505060 Γ i W hW e he hr w295639 hmax hch)
    (w505060 Γ i W' hW' e he hr w295639 hmax hch)
  simpa only [w505060] using hV

end w439130.w285463
