import P.M97703
import P.M14392
import P.M22349
import P.M48272

noncomputable section

namespace w439130.w893729.v240138

open Module w902588 NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme CategoryTheory w683706 w135607
open scoped Classical

theorem v475981.map {A B E : Type} [CommRing A] [CommRing B] [Field E] {c₀ : Set A} {c : Set B} {δ₀ : A → A} {δ : B → B}
    {Q : ValuationSubring E} (h : v475981 c₀ δ₀ Q) (σ : A ≃+* B) (h1 : ∀ a, σ (δ₀ a) = δ (σ a))
    (h2 : ∀ b ∈ c, σ.symm b ∈ c₀) : v475981 c δ Q := fun P R ρ ⟨b, hb⟩ hρ H =>
  h (P.comp σ) R (fun a => ρ (σ a)) ⟨σ.symm b, by simpa [h1] using hb⟩ (fun a => by simp [h1, hρ])
    fun M _ _ D d1 d2 a a' => by
      simpa using H M (D.comp σ.symm.toAddMonoidHom) (fun a b => by simp [d1]) (fun a ha => d2 _ (h2 a ha)) (σ a) (σ a')

section

variable {R K : Type} [CommRing R] [Field K] {𝒳 : Scheme.{0}}

theorem w523134 {p q : Spec (.of K) ⟶ 𝒳} {U : 𝒳.Opens} (hU : IsAffineOpen U) (hp : p (closedPoint K) ∈ U)
    (hq : q (closedPoint K) ∈ U) (h : ∀ a, Scheme.stalkClosedPointTo p (𝒳.presheaf.germ U _ hp a) =
      Scheme.stalkClosedPointTo q (𝒳.presheaf.germ U _ hq a)) : p = q := by
  rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk p, ← Scheme.Spec_stalkClosedPointTo_fromSpecStalk q]
  erw [← hU.fromSpecStalk_eq_fromSpecStalk hp, ← hU.fromSpecStalk_eq_fromSpecStalk hq]
  rw [IsAffineOpen.fromSpecStalk, IsAffineOpen.fromSpecStalk]
  erw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext h)

variable [IsIntegral 𝒳]

theorem w044144 {x : 𝒳} {f g : 𝒳.functionField} (hf : w784698 x f) (hg : w784698 x g) : w784698 x (f / g) :=
  ⟨div_ne_zero hf.1 hg.1, div_eq_mul_inv f g ▸ mul_mem hf.2.1 hg.2.2, by
    rw [inv_div, div_eq_mul_inv]; exact mul_mem hg.2.1 hf.2.2⟩

theorem v212005 {x : 𝒳} {f : 𝒳.functionField} (hf : w784698 x f) (n : ℕ) : w784698 x (f ^ n) :=
  ⟨pow_ne_zero n hf.1, pow_mem hf.2.1 n, inv_pow f n ▸ pow_mem hf.2.2 n⟩

variable (hK : w123865) (t : 𝒳 ⟶ Spec (.of R)) [IsProper t]
include hK t

theorem w930632 {U : 𝒳.Opens} (hU : IsAffineOpen U) (g : genericPoint 𝒳 ∈ U) {x : 𝒳}
    (h : ∀ W : ValuationSubring 𝒳.functionField, (∀ f ∈ w461946 x, f ∈ W) → v124024 U ⊆ W) : x ∈ U := by
  obtain ⟨W, h1, h2⟩ := exists_factor_valuationRing (algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField)
  have hx : w685947 W (w461946 (X := 𝒳) x : Set 𝒳.functionField) := by
    refine ⟨?_, ?_⟩ <;> rintro _ ⟨a, rfl⟩
    · exact h1 a
    · intro ha
      obtain ⟨u, hu⟩ := (h2.1 a ((W.valuation_eq_one_iff ⟨_, h1 a⟩).2 ha)).exists_left_inv
      exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← map_mul, hu, map_one])⟩
  obtain ⟨y, hy, hy'⟩ := ((hK.sections R 𝒳 t U g).2.2 hU).2 W (h W hx.1)
  exact (hK.centre R 𝒳 t W fun a => hx.1 ⟨_, w056183 t x a⟩).unique hy' hx ▸ hy

theorem v903378 (e : 𝒳.functionField ≃+* K) (V : ValuationSubring K) (hV : ∀ a, e (v996365 t a) ∈ V) : ∃ x : 𝒳,
    (∀ f ∈ w461946 x, e f ∈ V ∧ (e f ∉ V.nonunits ↔ w784698 x f)) ∧
      ∀ U, IsAffineOpen U ∧ genericPoint 𝒳 ∈ U → (e '' v124024 U ⊆ V ↔ x ∈ U) := by
  obtain ⟨x, hx, hu⟩ := hK.centre R 𝒳 t (V.comap e.toRingHom) hV
  refine ⟨x, fun f hf => ⟨hx.1 hf, ?_⟩, fun U ⟨hU, g⟩ => ⟨fun h => ?_, ?_⟩⟩
  · rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, ← map_inv₀]
    exact ⟨fun h => ⟨h.1, hf, hx.2 f hf (w904435 _ (hx.1 hf) h.2 h.1)⟩, fun h => ⟨h.1, hx.1 h.2.2⟩⟩
  · obtain ⟨y, hy, hy'⟩ := ((hK.sections R 𝒳 t U g).2.2 hU).2 (V.comap e.toRingHom) fun f hf => h ⟨f, hf, rfl⟩
    exact hu y hy' ▸ hy
  · rintro h _ ⟨f, hf, rfl⟩
    exact hx.1 (((hK.sections R 𝒳 t U g).2.1 f).1 hf x h)

theorem w537560 (e : 𝒳.functionField ≃+* K) {U U' : 𝒳.Opens} (hU : IsAffineOpen U ∧ genericPoint 𝒳 ∈ U)
    (hU' : IsAffineOpen U' ∧ genericPoint 𝒳 ∈ U') : w472901 (e '' v124024 U) (e '' v124024 U') := by
  rintro W h h' _ ⟨a, ha, rfl⟩
  obtain ⟨x, h1, h2⟩ := v903378 hK t e W fun a => h ⟨_, (hK.sections R 𝒳 t U hU.2).1 a, rfl⟩
  have hx := (h2 U' hU').1 h'
  obtain ⟨-, s1, s2⟩ := hK.sections R 𝒳 t U' hU'.2
  obtain ⟨s, h3, h4, h5, w911673⟩ := (s2 hU'.1).1 x hx a (((hK.sections R 𝒳 t U hU.2).2.1 a).1 ha x ((h2 U hU).1 h))
  have h7 := (s1 s).1 h3 x hx
  exact ⟨_, ⟨s, h3, rfl⟩, (h1 s h7).2.2 ⟨h4, h7, h5⟩, _, w911673, map_mul e s a⟩

end

set_option maxHeartbeats 1600000 in
theorem w961102 (hK : w123865) (hc : w325526) (hS : v287062.w838211) (hC : Core) : w942832 := by
  rintro F _ _ C O μ hO ⟨ν, 𝒳, _, t, i, m, U, ω, c, hN, hch, hA, k, _, o, T, hT, hμ⟩
  have ⟨w031074, w967377, w982678, _⟩ := hN
  have := (w054894 F O hO).1
  have hF := (hK.w395860 F C).1
  obtain ⟨x₀, hx₀, -⟩ := hF.1
  obtain ⟨d, hdt, -⟩ := w367293 hK F C x₀ hx₀
  have hd : d ≠ 0 := fun h => by simp [h] at hdt
  obtain ⟨r, p, pi, hp, hμ⟩ : ∃ (r : ℕ) (p : Fin r → (Spec (.of k) ⟶ 𝒳)), p.Injective ∧ (∀ j, p j ∈ T) ∧
      μ ≤ ∑ j, m (p j (closedPoint k)) := ⟨_, fun j => (T.equivFin.symm j).1,
    Subtype.val_injective.comp T.equivFin.symm.injective, fun j => (T.equivFin.symm j).2, hμ.trans_eq (by
      rw [← Finset.sum_coe_sort, ← T.equivFin.symm.sum_comp])⟩
  replace hp := fun j => hT _ (hp j)
  obtain ⟨e, he, hPa⟩ := w815011 hK w054894 (w795483 hK) (w632575 hK) w620443 (w441846 hK) F C O 𝒳 t i hO w967377 w982678
  choose B θ hB w747348 w583709 w462446 using fun y => hPa d hd (U y) _ (hch y).2.1
  obtain ⟨L, hL⟩ := w779044 e he d
  have w255389 : ∀ y, IsAffineOpen (U y) ∧ genericPoint 𝒳 ∈ U y := fun y => have ⟨_, _, g, h, _⟩ := (hch y).2.1; ⟨h, g⟩
  have sec : ∀ y b, b ∈ B y ↔ e.symm b ∈ v124024 (U y) := fun y b => by
    rw [← SetLike.mem_coe, w747348]
    exact ⟨fun ⟨f, hf, h⟩ => by rwa [← h, RingEquiv.symm_apply_apply], fun h => ⟨_, h, e.apply_symm_apply b⟩⟩
  have loc := fun y => (hK.sections O 𝒳 t _ (w255389 y).2).2.1
  have hloc : ∀ x y, x ∈ U y → ∀ b ∈ B y, e.symm b ∈ w461946 x := fun x y hx b hb => (loc y _).1 ((sec y b).1 hb) x hx
  have hθ : ∀ y, θ y = e (c y) * e (L ω) := fun y => by
    obtain ⟨b, hb, w277002⟩ : ∃ b ∈ B y, d b ≠ 0 := by
      by_contra! h
      have := (hB y).w348245
      refine hd (Derivation.ext fun z => ?_)
      obtain ⟨x, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B y) z
      have w579066 : algebraMap (B y) C.field w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      exact w599716.w436264 d w579066 (div_mul_cancel₀ _ w579066) (h _ x.2) (h _ w.2)
    have := congrArg (fun x => e (L x)) (w462446 y _ ((sec y b).1 hb))
    simp only [hL, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply] at this
    rw [div_mul_eq_mul_div, eq_div_iff (hB y).ne] at this
    exact mul_left_cancel₀ w277002 this
  have w322938 : ∀ y, c y • ω ≠ 0 := fun y h => (hB y).ne (by
    rw [hθ, ← map_mul, ← smul_eq_mul, ← map_smul, h, map_zero, map_zero])
  have w763331 := right_ne_zero_of_mul (hθ _ ▸ (hB (genericPoint 𝒳)).ne)
  have hφ : ∀ s y (w : ℕ), e s * e (L ω) ^ w / θ y ^ w = e (s / c y ^ w) := fun s y w => by
    rw [hθ, map_div₀, map_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero w w763331)]
  have tr : ∀ s y z (w : ℕ), s / c y ^ w = s / c z ^ w / (c y / c z) ^ w := fun s y z w => by
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero w (left_ne_zero_of_smul (w322938 z)))]
  have w069996 : ∀ s y z (w : ℕ), s / c z ^ w = s / c y ^ w * (c y / c z) ^ w := fun s y z w => by
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero w (left_ne_zero_of_smul (w322938 y)))]
  have w672876 : ∀ s (w : ℕ), (∀ z, s / c z ^ w ∈ w461946 z) → ∀ y, s / c y ^ w ∈ v124024 (U y) := fun s w h y =>
    (loc y _).2 fun z hz => by
      rw [tr s y z, div_eq_mul_inv]; exact mul_mem (h z) (v212005 ((hch y).2.2.2 z hz) w).2.2
  have w481399 := fun (W : ValuationSubring C.field) (hW : ∀ a : O, algebraMap F _ a ∈ W) =>
    v903378 hK t e W fun a => he a ▸ hW a
  have : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace t
  obtain ⟨S₀, w209012⟩ := isCompact_univ.elim_finite_subcover (fun x => ((U x : 𝒳.Opens) : Set 𝒳))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, (hch x).1⟩)
  obtain ⟨n, pt, w167635⟩ : ∃ (n : ℕ) (pt : Fin n → 𝒳), ∀ x ∈ S₀ ∪ Finset.univ.image fun j => p j (closedPoint k),
      ∃ l, pt l = x := ⟨_, fun l => ((Finset.equivFin _).symm l).1, fun x hx => ⟨Finset.equivFin _ ⟨x, hx⟩, by simp⟩⟩
  have w511153 : ∀ x, ∃ l, x ∈ U (pt l) := fun x => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (w209012 (Set.mem_univ x))
    obtain ⟨l, rfl⟩ := w167635 y (Finset.mem_union_left _ hy)
    exact ⟨l, hxy⟩
  have st : v776336 O d (fun l => B (pt l)) (fun l => θ (pt l)) fun l b => ⟨_, (hB _).w050415 _ b.2⟩ := by
    refine ⟨fun l => hB _, fun W hW => ?_, fun _ _ => rfl, fun l Q => ?_, fun l W hW w739831 => ?_, fun l l' => ⟨?_,
      fun W h h' => ?_⟩, fun W hW => ?_⟩
    · obtain ⟨x, -, hx⟩ := w481399 W fun a => (hW a).2 a.2
      exact (w511153 x).imp fun l hl => w747348 _ ▸ (hx _ (w255389 _)).2 hl
    · obtain ⟨V, hUV, g, w639430, w814983, w220781⟩ := (hch (pt l)).2.1
      let _ := (t.appLE V _ hUV).hom.toAlgebra
      obtain ⟨δ, w321252, w692944, hδ⟩ := w220781
      have : Nonempty (U (pt l)) := ⟨⟨_, g⟩⟩
      let φ : Γ(𝒳, U (pt l)) →+* B (pt l) := (e.toRingHom.comp (𝒳.presheaf.germ _ _ g).hom).codRestrict _ fun a =>
        (sec _ _).2 ⟨g, a, (e.symm_apply_apply _).symm⟩
      have bij : Function.Bijective φ := ⟨fun a b h => germ_injective_of_isIntegral 𝒳 _ g
        (e.injective (congrArg Subtype.val h)), fun b => have ⟨_, a, h⟩ := (sec _ _).1 b.2
          ⟨a, Subtype.ext ((congrArg e h).trans (e.apply_symm_apply _))⟩⟩
      refine (v711957 _ _ w687479 δ Q w321252 w692944).map (.ofBijective φ bij) (fun a => Subtype.ext ?_) ?_
      · exact (congrArg e (smul_left_injective _ (w322938 _) ((hδ a).symm.trans (w462446 _ _ ⟨g, a, rfl⟩)))).trans
          (e.apply_symm_apply _)
      · rintro _ ⟨a, rfl⟩
        refine ⟨(Spec (.of O)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of O)).inv a),
          (RingEquiv.eq_symm_apply _).2 (Subtype.ext ((congrArg e ?_).trans (he a)))⟩
        change ((Scheme.ΓSpecIso (.of O)).inv ≫ (Spec (.of O)).presheaf.map (homOfLE le_top).op ≫ t.appLE V _ hUV ≫
          𝒳.presheaf.germ _ _ g).hom a = _
        rw [Scheme.Hom.map_appLE_assoc, Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res']
        rfl
    · obtain ⟨x, h1, h2⟩ := w481399 W fun a => hW a
      obtain ⟨b, hb, hu⟩ := w583709 _ x ((h2 _ (w255389 _)).1 (w747348 _ ▸ w739831)) (w386264 w982678 x fun a => by
        rcases eq_or_ne (v996365 t a) 0 with h | h
        · simp [h]
        refine ((h1 _ ⟨_, w056183 t x a⟩).2.1 ?_).2.2
        rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not, map_eq_zero, he, ← map_inv₀]
        exact ⟨h, hW _⟩)
      exact ⟨e b, (sec _ _).2 (by rwa [RingEquiv.symm_apply_apply]), e.apply_symm_apply (d (e b) / θ _) ▸
        (h1 _ hu.2.1).2.2 hu⟩
    · rw [w747348, w747348]
      exact w537560 hK t e (w255389 _) (w255389 _)
    · obtain ⟨x, h1, h2⟩ := w481399 W fun a => h ((B _).algebraMap_mem a)
      have := (h1 _ (w044144 ((hch _).2.2.2 x ((h2 _ (w255389 _)).1 (w747348 _ ▸ h)))
        ((hch _).2.2.2 x ((h2 _ (w255389 _)).1 (w747348 _ ▸ h')))).2.1).1
      rwa [div_div_div_cancel_right₀ (left_ne_zero_of_smul (w322938 x)), map_div₀, ← mul_div_mul_right _ _ w763331, ← hθ,
        ← hθ] at this
    · obtain ⟨x, -, hx⟩ := w481399 W fun a => (hW a).2 a.2
      obtain ⟨w, -, s, Y, h1, h2, h3⟩ := hA x
      have hY : IsAffineOpen Y ∧ genericPoint 𝒳 ∈ Y :=
        ⟨h2, ((genericPoint_spec 𝒳).specializes trivial).mem_open Y.isOpen h1⟩
      have eA : ((⨅ z ∈ Y, w461946 z).map e.toRingHom : Set C.field) = e '' v124024 Y := congrArg (e '' ·)
        (Set.ext fun f => show f ∈ ⨅ z ∈ Y, w461946 z ↔ _ by simp only [Subring.mem_iInf, (hK.sections O 𝒳 t Y hY.2).2.1])
      have hs := w672876 s w fun z => (h3 z).1
      refine ⟨w, e s * e (L ω) ^ w, _, fun l => ⟨?_, ?_⟩, eA ▸ (hx Y hY).2 h1, fun V l hV => ?_⟩
      · rw [hφ, sec, RingEquiv.symm_apply_apply]
        exact hs _
      · rw [eA, w747348]
        exact w537560 hK t e (w255389 _) hY
      · obtain ⟨z, w617143, w020316⟩ := w481399 V fun a => hV ((B _).algebraMap_mem a)
        have hz := (w020316 _ (w255389 _)).1 (w747348 _ ▸ hV)
        have hu := v212005 ((hch _).2.2.2 z hz) w
        rw [eA, w020316 Y hY, hφ, (w617143 _ ((loc _ _).1 (hs _) z hz)).2, (h3 z).2]
        refine ⟨fun h => tr s _ z w ▸ w044144 h hu, fun h => ?_⟩
        rw [w069996 s (pt l) z w, ← div_inv_eq_mul]
        exact w044144 h ⟨inv_ne_zero hu.1, hu.2.2, by rw [inv_inv]; exact hu.2.1⟩
  obtain ⟨N, G, g, hg, H⟩ := v255836 hK hc hC hF hO hdt st
  obtain ⟨s, hs⟩ : ∃ s : Fin N → 𝒳.functionField, ∀ j l, e.symm (g l j) = s j / c (pt l) ^ 2 :=
    ⟨fun j => e.symm (G j / e (L ω) ^ 2), fun j l => by
      rw [RingEquiv.symm_apply_eq, ← hφ, RingEquiv.apply_symm_apply, div_mul_cancel₀ _ (pow_ne_zero 2 w763331), hg]⟩
  choose κ hκ using fun j => w167635 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hU : ∀ j, p j (closedPoint k) ∈ U (pt (κ j)) := fun j => by rw [hκ]; exact (hch _).1
  have inj := fun x : 𝒳 => IsFractionRing.injective (𝒳.presheaf.stalk x) 𝒳.functionField
  choose ψ hψ using fun j => w650312 (e.symm.toRingHom.comp (B (pt (κ j))).val.toRingHom) _ (inj (p j (closedPoint k)))
    fun b => hloc _ _ (hU j) _ b.2
  replace hψ : ∀ j b, algebraMap _ 𝒳.functionField (ψ j b) = e.symm b := hψ
  have w490485 : ∀ j a, ψ j (algebraMap O _ a) = ι t _ a := fun j a => inj _ (by
    rw [hψ, w056183, RingEquiv.symm_apply_eq, he]; rfl)
  have un : ∀ j z, (Scheme.stalkClosedPointTo (p j)).hom z ≠ 0 → IsUnit z := fun j z h =>
    (isUnit_map_iff (Scheme.stalkClosedPointTo (p j)).hom z).1 h.isUnit
  refine ⟨ν, 𝒳, _, t, i, m, U, ω, c, hN, fun y => ⟨(hch y).1, (hch y).2.1, (hch y).2.2.1⟩, k, _, o, r, N, p, s, _, hp,
    fun j => w672876 _ 2 fun z => ?_, fun j l => ⟨ψ j (g _ l), by rw [hψ, hs, hκ], rfl⟩,
    H k ((Scheme.ΓSpecIso (.of O)).inv ≫ o.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom r κ
      (fun j => (Scheme.stalkClosedPointTo (p j)).hom.comp (ψ j))
      (fun j => ⟨⟨fun a h => by_contra fun hu => (hp j).2 ?_⟩, fun a => ?_, fun b => by_contra fun h => (hp j).2 ?_⟩)
      fun j j' h => pi ?_, hμ⟩
  · obtain ⟨l, hl⟩ := w511153 z
    rw [w069996 _ (pt l), ← hs]
    exact mul_mem (hloc _ _ hl _ (g l j).2) (v212005 ((hch _).2.2.2 z hl) 2).2.1
  · rw [← (hp j).1, ← v728586] at h
    refine w386264 w982678 _ fun b => ?_
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨q, hq⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hπ
    have h1 : π ∣ a := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ hu)
    obtain ⟨u, hu⟩ := (isUnit_of_dvd_unit (map_dvd (ι t (p j (closedPoint k))) (hq.dvd.trans (pow_dvd_pow_of_dvd h1 q)))
      (by rw [map_pow]; exact (un j _ h.ne_zero).pow q)).exists_left_inv
    exact ⟨u, eq_inv_of_mul_eq_one_left (by rw [← w056183, ← map_mul, hu, map_one])⟩
  · rw [← (hp j).1, ← v728586, ← w490485]
    rfl
  · refine w837852 hS (hch _).2.1 (w322938 _) (hU j) ((sec _ b).1 b.2) ?_ (un j _ h)
    rw [w462446 _ _ ((sec _ b).1 b.2), hψ, RingEquiv.apply_symm_apply]
  · have key : ∀ b : B (pt (κ j)), v230335 (p j') (e.symm b) (Scheme.stalkClosedPointTo (p j) (ψ j b)) := fun b => by
      obtain ⟨s, a, h1, h2, h3⟩ := h b
      obtain ⟨u, hu⟩ := (un j' _ h1).exists_left_inv
      replace hu : u * ψ j' s = 1 := hu
      refine ⟨u * ψ j' a, ?_, ?_⟩
      · rw [map_mul, hψ, ← h2, map_mul, ← hψ, ← mul_assoc, ← map_mul, hu, map_one, one_mul]
      · refine mul_left_cancel₀ h1 (.trans ?_ h3.symm)
        exact (map_mul (Scheme.stalkClosedPointTo (p j')).hom _ _).symm.trans (congrArg _ (by
          rw [← mul_assoc, mul_comm _ u, hu, one_mul]))
    have mem : ∀ f ∈ v124024 (U (pt (κ j))), e f ∈ B (pt (κ j)) := fun f hf =>
      (sec _ _).2 (by rwa [RingEquiv.symm_apply_apply])
    have h' := w930632 hK t (w255389 _).1 (w255389 _).2 (x := p j' (closedPoint k)) fun W hW f hf =>
      have ⟨z, hz, _⟩ := key ⟨_, mem f hf⟩; hW f ⟨z, hz.trans (e.symm_apply_apply f)⟩
    have : Nonempty (U (pt (κ j))) := ⟨⟨_, hU j⟩⟩
    refine w523134 (w255389 _).1 (hU j) h' fun a => ?_
    obtain ⟨z, w617143, w020316⟩ := key ⟨_, mem _ ⟨(w255389 _).2, a, rfl⟩⟩
    refine (congrArg _ (inj _ ?_)).trans (w020316.symm.trans (congrArg _ (inj _ ?_)))
    · exact (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 (hU j) a).trans
        ((hψ j _).trans (e.symm_apply_apply _)).symm
    · exact (w617143.trans (e.symm_apply_apply _)).trans (Scheme.algebraMap_germ_eq_germToFunctionField 𝒳 h' a).symm

end w439130.w893729.v240138
