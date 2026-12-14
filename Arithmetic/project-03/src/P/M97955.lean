import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w093951

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : w285463 F)

lemma w667821 (w974015 : w167254) (w226095 : w617566) (w355375 : w624375) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = v124024 U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    w355375 F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have w510368 := w226095 F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have w511102 : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨w718637, hsep, hfin, -⟩ := w974015 F B C.field ⟨z, hz⟩ B.val het w510368.2.2.2 w511102
  have w673464 := w718637.w535623
  rw [Subalgebra.range_val] at w673464
  refine ⟨U, B, z, hx, ?_, w673464, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma w063148 {x y : C.X} (h : x ⤳ y) : w461946 y ≤ w461946 x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma w789694 : w461946 (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma w635197 (hO : w654132) (w974015 : w167254) (w226095 : w617566) (hS : v768034)
    (w355375 : w624375) (x : C.X) (W : ValuationSubring C.field) (hW : w685947 W (w461946 x)) :
    W.toSubring = w461946 x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, w673464, hfr, -, -⟩ := w667821 C w974015 w226095 w355375 x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have w434634 : ∀ f ∈ B, f ∈ w461946 x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have w995892 : IsDedekindDomain B.toSubring := w673464
  have w511102 : IsFractionRing B.toSubring C.field := hfr
  have w739831 : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (w434634 f hf)
  obtain ⟨hunit, w893476⟩ := (hO C.field B.toSubring w995892 w511102).2.2 W w739831
  refine ⟨?_, fun w713276 => (w893476 w713276).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, w573381, w827350⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at w573381
    have hinv : s⁻¹ ∈ w461946 x := hW.2 s (w434634 s hs) w573381
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (w461946 x).mul_mem hinv (w434634 _ w827350)
  · intro hf
    exact hW.1 hf

lemma w433935 (hS : v768034) (x : C.X) :
    ∃ W : ValuationSubring C.field, w685947 W (w461946 x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : w685947 W (w461946 x) := by
    refine ⟨fun f hf => hle hf, fun f hf w573381 => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr w573381
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end w093951

theorem w365691 : w944683 := by
  intro hO w974015 w226095 hCe hS w355375 F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      w093951.w667821 C w974015 w226095 w355375 (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose w471882 hWx w257393 using w093951.w433935 C hS
  have heq : ∀ x, (w471882 x).toSubring = w461946 x := fun x =>
    (w093951.w635197 C hO w974015 w226095 hS w355375 x (w471882 x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨w471882 x, w257393 x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have w013307 : w471882 x = w471882 y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (w471882 x) (w257393 x)).unique (hWx x) ?_
    rw [w013307]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (w093951.w635197 C hO w974015 w226095 hS w355375 x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun w713276 => ?_⟩⟩
  change w471882 x ≠ ⊤ at w713276
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : w471882 y ≤ w471882 x := by
      intro f hf
      have hf' : f ∈ w461946 y := by rw [← heq]; exact hf
      have := w093951.w063148 C hy hf'
      rw [← heq] at this
      exact this
    have w924030 : w471882 y ≠ ⊤ := fun h => w713276 (top_le_iff.mp (h ▸ hle))
    have w168167 := (w093951.w635197 C hO w974015 w226095 hS w355375 y (w471882 y) (hWx y)).2 w924030
    have : w471882 y = w471882 x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (w168167.2 _ hlt) w713276
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply w713276
    apply ValuationSubring.toSubring_injective
    rw [heq, w093951.w789694]
    rfl

end w439130.w285463
