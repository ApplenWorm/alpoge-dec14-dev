import P.M83343
import P.M79891
import P.M90370

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open CategoryTheory w683706

theorem w341952 {𝒳 : Scheme.{0}} {F : Type} [Field F] {O : ValuationSubring F} (t : 𝒳 ⟶ Spec (.of O)) (Ω : Type)
    [Field Ω] [Algebra (ResidueField O) Ω] : letI := w270625 t
    Function.Injective fun p : Σ y : w457638 t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω =>
      Spec.map (CommRingCat.ofHom p.2.toRingHom) ≫ 𝒳.fromSpecResidueField p.1.1 := by
    let _ := w270625 t
    rintro ⟨y, φ⟩ ⟨y', φ'⟩ h
    have h' : (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y.1, CommRingCat.ofHom φ.toRingHom⟩ =
        (Scheme.SpecToEquivOfField Ω 𝒳).symm ⟨y'.1, CommRingCat.ofHom φ'.toRingHom⟩ :=
      h
    have h2 := (Scheme.SpecToEquivOfField Ω 𝒳).symm.injective h'
    rw [Scheme.SpecToEquivOfField_eq_iff] at h2
    obtain ⟨e1, e2⟩ := h2
    have : y = y' := Subtype.ext e1
    subst this
    simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom] at e2
    have w694113 := congrArg CommRingCat.Hom.hom e2
    have : φ = φ' := AlgHom.coe_ringHom_injective w694113
    subst this
    rfl

theorem w650312 {A R K : Type} [CommRing A] [CommRing R] [CommRing K] (f : A →+* K) (g : R →+* K)
    (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) : ∃ ψ : A →+* R, ∀ a, g (ψ a) = f a := by
  choose ψ hψ using h
  exact ⟨⟨⟨⟨ψ, hg (by simp [hψ])⟩, fun a b => hg (by simp [hψ])⟩, hg (by simp [hψ]), fun a b => hg (by simp [hψ])⟩, hψ⟩

theorem w590988 {B K : Type} [CommRing B] [CommRing K] (R : Subring K) (f : B →+* K) (hf : ∀ b, f b ∈ R) {S : Set B}
    (T : Submodule R K) (h : ∀ g ∈ S, f g ∈ T) {g : B} (hg : g ∈ Ideal.span S) {u : K} (hu : u ∈ R) : u * f g ∈ T := by
  refine T.smul_mem ⟨u, hu⟩ (x := f g) ?_
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add g g' _ _ h h' => simpa using add_mem h h'
  | smul r g _ h => simpa [Subring.smul_def] using T.smul_mem ⟨_, hf r⟩ h

set_option maxHeartbeats 800000 in
theorem w361643 : w123865 → v342224 → w039731 → w581898 := by
  intro hK hD hP F _ _ C O _ s₀ d hO hd hM
  obtain ⟨ν, 𝒳, _, t, i, m, ⟨w031074, w967377, w982678, -, hν⟩, hm, hch, w725415⟩ := hM
  have := w031074
  have : Finite (ResidueField O) := (hD F O hO).2
  obtain ⟨e, he, hPa⟩ := hP F C O 𝒳 t i hO w967377 w982678
  have hPa := hPa d hd
  have hS := hK.sections
  have hC := hK.centre
  choose U θ hxU w094472 w125360 using hch
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  let n := s.card
  let pt : Fin n → 𝒳 := fun k => (s.equivFin.symm k).1
  choose B θ' hB using fun k => hPa (U (pt k)) (θ (pt k)) (w094472 (pt k))
  have hc : ∀ x : 𝒳, ∃ k, x ∈ U (pt k) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    exact ⟨s.equivFin ⟨z, hz⟩, by simpa [pt] using hxz⟩
  choose c hc using hc
  let centre : ValuationSubring C.field → 𝒳 := fun W =>
    Classical.epsilon fun x =>
      w685947 (W.comap e.toRingHom) (w461946 (X := 𝒳) x : Set 𝒳.functionField)
  have w817746 : ∀ W : ValuationSubring C.field, w652623 O W →
      w685947 (W.comap e.toRingHom) (w461946 (centre W) : Set 𝒳.functionField) := by
    intro W hW
    refine Classical.epsilon_spec (p := fun x => w685947 (W.comap e.toRingHom)
      (w461946 (X := 𝒳) x : Set 𝒳.functionField)) ?_
    refine (hC O 𝒳 t (W.comap e.toRingHom) fun a => ?_).exists
    rw [ValuationSubring.mem_comap]
    change e (v996365 t a) ∈ W
    rw [he, hW]
    exact a.2
  have hloc : ∀ (x : 𝒳) (k : Fin n), x ∈ U (pt k) → ∀ f ∈ v124024 (U (pt k)), f ∈ w461946 x :=
    fun x k hx f hf => ((hS O 𝒳 t _ (w809505 (w094472 (pt k)))).2.1 f).1 hf x hx
  refine ⟨n, B, θ', fun W => c (centre W), fun k => (hB k).1, ?_, ?_⟩
  · intro W hW b hb
    have hb' : b ∈ e '' v124024 (U (pt (c (centre W)))) := by rw [← (hB _).2.1]; exact hb
    obtain ⟨f, hf, rfl⟩ := hb'
    exact (w817746 W hW).1 (hloc _ _ (hc _) f hf)
  · have sec : ∀ k, ∀ b ∈ B k, e.symm b ∈ v124024 (U (pt k)) := fun k b hb => by
      obtain ⟨f, hf, rfl⟩ : b ∈ e '' v124024 (U (pt k)) := (hB k).2.1 ▸ hb
      rwa [RingEquiv.symm_apply_apply]
    have inj := fun x : 𝒳 => IsFractionRing.injective (𝒳.presheaf.stalk x) 𝒳.functionField
    choose ψ hψ using fun x : 𝒳 => w650312 (e.symm.toRingHom.comp ((B (c x)).val.toRingHom.comp
      (Pi.evalRingHom (fun k => B k) (c x)))) _ (inj x) fun a => hloc x _ (hc x) _ (sec _ _ (a (c x)).2)
    replace hψ : ∀ x a, algebraMap _ 𝒳.functionField (ψ x a) = e.symm (a (c x)) := hψ
    have w490485 : ∀ x a, ψ x (algebraMap O _ a) = ι t x a := fun x a => inj x (by
      rw [hψ, w056183, RingEquiv.symm_apply_eq, he]; rfl)
    have w799676 : ∀ x (a : O) f, ψ x (a • f) = ι t x a * ψ x f := fun x a f => by rw [Algebra.smul_def, map_mul, w490485]
    let _ := w270625 t
    have fin : ∀ (Ω : Type) [Field Ω] [Algebra (ResidueField O) Ω],
        Finite (Σ y : w457638 t, 𝒳.residueField y.1 →ₐ[ResidueField O] Ω) := fun Ω _ _ =>
      ENat.card_lt_top.1 ((v728609 t ν hν Ω).trans_lt (ENat.coe_lt_top ν))
    have alg : ∀ y : w457638 t, Algebra.IsAlgebraic (ResidueField O) (𝒳.residueField y.1) := fun y =>
      (w949671.w362217 _ _ (@Finite.of_injective _ _ (fin (AlgebraicClosure (𝒳.residueField y.1)))
        (fun f => ⟨y, f⟩) fun _ _ h => by simpa using h)).1
    have := fin (AlgebraicClosure (ResidueField O))
    have w744206 : ∀ (x : 𝒳) z, 𝒳.residue x z = 0 ↔ z ∈ maximalIdeal _ := fun x z => residue_eq_zero_iff z
    refine ⟨{p : Σ y : w457638 t, 𝒳.residueField y.1 →ₐ[ResidueField O] AlgebraicClosure (ResidueField O) //
      ∀ f ∈ v511422 O d B θ', ψ p.1.1 f ∈ maximalIdeal _}, inferInstance,
      fun p => p.1.2.toRingHom.comp ((𝒳.residue p.1.1.1).hom.comp (ψ p.1.1.1)), fun p => m p.1.1.1,
      ⟨inferInstance, ?_, fun p σ => ⟨⟨⟨p.1.1, σ.toAlgHom.comp p.1.2⟩, p.2⟩, fun _ => rfl⟩, fun p => hm _,
        fun p f hf => (congrArg p.1.2 ((w744206 _ _).2 (p.2 f hf))).trans (map_zero _),
        ?_, ?_⟩, ?_⟩
    · intro p a
      exact (congrArg p.1.2 ((congrArg (𝒳.residue p.1.1.1) (w490485 _ a)).trans (w375119 t _ p.1.1.2.1 a).symm)).trans
        (p.1.2.commutes _)
    · refine fun p => (w125360 _ _ (hc p.1.1.1)).imp_right fun h a f h0 w513829 => h a ?_
      obtain ⟨u, hu⟩ := (notMem_maximalIdeal.1 fun h =>
        h0 ((congrArg p.1.2 ((w744206 _ _).2 h)).trans (map_zero _))).exists_left_inv
      have e1 : v996365 t a = algebraMap _ 𝒳.functionField u * e.symm ((a • f) (c p.1.1.1)) := by
        rw [← hψ, ← map_mul, w799676, mul_left_comm, hu, mul_one, w056183]
      refine e1 ▸ w590988 _ (e.symm.toRingHom.comp (B (c p.1.1.1)).val.toRingHom)
        (fun r => hloc _ _ (hc _) _ (sec _ _ r.2)) _ ?_ ((Ideal.mem_pi _ _).1 w513829 _) ⟨u, rfl⟩
      rintro g ⟨b, w747348, w583709⟩
      refine Submodule.subset_span ⟨_, sec _ b w747348, ((hB _).2.2.2 _ (sec _ b w747348)).trans ?_⟩
      rw [RingEquiv.apply_symm_apply, ← w583709]
      rfl
    · intro T
      have hj := (w341952 t (AlgebraicClosure (ResidueField O))).comp (Subtype.val_injective
        (p := fun p => ∀ f ∈ v511422 O d B θ', ψ p.1.1 f ∈ maximalIdeal _))
      have := w725415 _ _ (T.map ⟨_, hj⟩) fun q hq => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hq
        refine ⟨w428377 t p.1.1.1 p.1.1.2.1 _ _ fun c => p.1.2.commutes c, ?_⟩
        show ¬RingHom.FormallySmooth (t.stalkMap (𝒳.fromSpecResidueField p.1.1.1 _)).hom
        rw [Scheme.fromSpecResidueField_apply]
        exact p.1.1.2.2
      rw [Finset.sum_map] at this
      refine (Finset.sum_congr rfl fun p _ => ?_).trans_le this
      show _ = (1 / m (𝒳.fromSpecResidueField p.1.1.1 _) : ℝ)
      rw [Scheme.fromSpecResidueField_apply]
    intro hh h0 W hW w523213
    have hdom := w817746 W hW
    have w926297 : w767388 t (centre W) := by
      intro a' ha'
      by_contra hn
      rw [notMem_maximalIdeal] at hn
      obtain ⟨u, hu⟩ := hn
      have hinv : (v996365 t a')⁻¹ ∈ w461946 (centre W) := by
        refine ⟨(↑u⁻¹ : 𝒳.presheaf.stalk (centre W)), ?_⟩
        rw [← w056183, ← hu]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, Units.inv_mul, map_one]
      have h2 : e ((v996365 t a')⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, he, ← map_inv₀, hW] at h2
      have h0 : (a' : F) ≠ 0 := by
        intro h0
        have : a' = 0 := Subtype.ext h0
        rw [this, map_zero] at hu
        exact u.ne_zero hu
      apply (mem_maximalIdeal a').1 ha'
      exact ⟨⟨a', ⟨(a' : F)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ h0),
        Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    have w387345 : ¬(t.stalkMap (centre W)).hom.FormallySmooth := by
      intro w387345
      obtain ⟨b, hb, w713276, -, hinv⟩ := (hB (c (centre W))).2.2.1 (centre W) (hc _) w387345
      have h1 := w523213 (e b) (by
        show e b ∈ (B (c (centre W)) : Set C.field)
        rw [(hB _).2.1]; exact ⟨b, hb, rfl⟩)
      have h2 : e ((e.symm (d (e b) / θ' (c (centre W))))⁻¹) ∈ W := hdom.1 hinv
      rw [map_inv₀, RingEquiv.apply_symm_apply] at h2
      rcases (ValuationSubring.mem_nonunits_iff_or _).1 h1 with h0 | h0
      · apply w713276; rw [h0, map_zero]
      · exact h0 h2
    have w513829 : ∀ f ∈ v511422 O d B θ', ψ (centre W) f ∈ maximalIdeal _ := fun f hf => by
      have key : ∀ g ∈ Ideal.span {g : B (c (centre W)) | ∃ b ∈ B (c (centre W)), (g : C.field) = d b / θ' _},
          W.valuation g < 1 := fun g hg => by
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨b, w747348, w583709⟩ := hg
          exact w583709 ▸ W.mem_nonunits_iff.1 (w523213 b w747348)
        | zero => simp
        | add g g' _ _ h h' => exact W.valuation.map_add_lt h h'
        | smul r g _ h =>
          have : e (e.symm r) ∈ W := hdom.1 (hloc _ _ (hc _) _ (sec _ _ r.2))
          exact (map_mul W.valuation (r : C.field) g).trans_lt
            ((mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (by simpa using this))).trans_lt h)
      by_contra h
      obtain ⟨u, hu⟩ := (notMem_maximalIdeal.1 h).exists_left_inv
      have h1 := congrArg (fun z => W.valuation (e (algebraMap _ 𝒳.functionField z))) hu
      simp only [map_mul, map_one, hψ, RingEquiv.apply_symm_apply] at h1
      exact ((mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hdom.1 ⟨u, rfl⟩))).trans_lt
        (key _ ((Ideal.mem_pi _ _).1 hf _))).ne h1
    let y : w457638 t := ⟨centre W, w926297, w387345⟩
    have := alg y
    let φ : 𝒳.residueField y.1 →ₐ[ResidueField O] AlgebraicClosure (ResidueField O) := IsAlgClosed.lift
    obtain ⟨z, hz⟩ : ∃ z, z = ψ (centre W) hh := ⟨_, rfl⟩
    have hz' : z ∈ maximalIdeal _ := hz ▸ (w744206 _ _).1 ((map_eq_zero φ).1 (h0 ⟨⟨y, φ⟩, w513829⟩))
    show (hh (c (centre W)) : C.field) ∈ W.nonunits
    rw [← e.apply_symm_apply (hh _ : C.field), ← hψ, ← hz]
    by_contra hn
    have w147078 : algebraMap _ 𝒳.functionField z ∈ w461946 (centre W) := ⟨z, rfl⟩
    have w925840 : e (algebraMap _ 𝒳.functionField z) ∈ W := hdom.1 w147078
    have w327229 := v400669 W w925840 hn
    have w713276 : algebraMap _ 𝒳.functionField z ≠ 0 := by
      intro h0
      apply hn
      rw [h0, map_zero]
      exact (ValuationSubring.mem_nonunits_iff_or _).2 (Or.inl rfl)
    have w573381 : (W.comap e.toRingHom).valuation (algebraMap _ _ z) = 1 := by
      refine w904435 _ (hdom.1 w147078) ?_ w713276
      rw [ValuationSubring.mem_comap]
      change e _ ∈ W
      rw [map_inv₀]
      exact w327229
    obtain ⟨w, hw⟩ := hdom.2 _ w147078 w573381
    have hzw : z * w = 1 := IsFractionRing.injective (𝒳.presheaf.stalk (centre W)) 𝒳.functionField
      (by rw [map_mul, hw, mul_inv_cancel₀ w713276, map_one])
    exact (mem_maximalIdeal z).1 hz' (isUnit_iff_exists_inv.2 ⟨w, hzw⟩)

end w439130.w893729.Scheme
