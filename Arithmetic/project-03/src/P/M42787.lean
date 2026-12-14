import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w781790

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma w548287 {V : X.Opens} {x : X} (hx : x ∈ V) : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩

lemma w663342 {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma w247577 {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

omit [IsIntegral X] in
lemma w993875 {V : X.Opens} (hV : IsAffineOpen V) (y : PrimeSpectrum Γ(X, V)) :
    hV.fromSpec y ∈ V := by
  show _ ∈ (V : Set X)
  rw [← hV.range_fromSpec]
  exact ⟨y, rfl⟩

lemma w973230 {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ w461946 (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => w663342 hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (w247577 hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (w247577 hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma w421950 {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (f : X.functionField) (hf : ∀ x ∈ V, f ∈ w461946 x) :
    ∃ a : Γ(X, V), X.presheaf.germ V _ hη a = f := by
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have hbot := PrimeSpectrum.iInf_localization_eq_bot Γ(X, V) X.functionField
  have : f ∈ (⊥ : Subalgebra Γ(X, V) X.functionField) := by
    rw [← hbot, Algebra.mem_iInf]
    intro y
    obtain ⟨a, s, hs, rfl⟩ := (w973230 hV hη y (w993875 hV y) f).1
      (hf _ (w993875 hV y))
    exact ⟨a, s, hs, rfl⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
  exact ⟨a, ha⟩

lemma v569708 {U : X.Opens} (hη : genericPoint X ∈ U) (f : X.functionField)
    (hf : ∀ x ∈ U, f ∈ w461946 x) : f ∈ v124024 U := by
  have hV : ∀ x : U, ∃ V : X.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ U := by
    intro x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.isOpen
    exact ⟨A, hA, hxA, hAU⟩
  choose V w814983 hxV hVU using hV
  have w442535 : ∀ x, genericPoint X ∈ V x := fun x => w548287 (hxV x)
  have ha : ∀ x, ∃ a : Γ(X, V x), X.presheaf.germ (V x) _ (w442535 x) a = f := fun x =>
    w421950 (w814983 x) (w442535 x) f (fun z hz => hf z (hVU x hz))
  choose a ha using ha
  have hcover : U ≤ iSup V := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV _⟩
  have compat : TopCat.Presheaf.IsCompatible X.sheaf.1 V a := by
    intro i j
    have hij : genericPoint X ∈ V i ⊓ V j := Opens.mem_inf.2 ⟨w442535 i, w442535 j⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hij
    exact ((X.presheaf.germ_res_apply _ _ hij (a i)).trans (ha i)).trans
      ((X.presheaf.germ_res_apply _ _ hij (a j)).trans (ha j)).symm
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x => homOfLE (hVU x)) hcover a
    compat
  let x₀ : U := ⟨_, hη⟩
  refine ⟨hη, s, ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE (hVU x₀)) _ (w442535 x₀) s).symm.trans
    ((congrArg (fun z => X.presheaf.germ (V x₀) _ (w442535 x₀) z) (hs x₀)).trans (ha x₀))

lemma w718459 {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (x : X)
    (hx : x ∈ U) (f : X.functionField) (hf : f ∈ w461946 x) :
    ∃ s ∈ v124024 U, s ≠ 0 ∧ s⁻¹ ∈ w461946 x ∧ s * f ∈ v124024 U := by
  have hp : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  rw [← hp] at hf
  obtain ⟨a, s, hs, rfl⟩ := (w973230 hU hη _ (w993875 hU _) f).1 hf
  have hs0 := w247577 hη _ s hs
  refine ⟨X.presheaf.germ U _ hη s, ⟨hη, s, rfl⟩, hs0, ?_, ?_⟩
  · rw [← hp]
    exact (w973230 hU hη _ (w993875 hU _) _).2 ⟨1, s, hs, by rw [map_one, one_mul]⟩
  · refine ⟨hη, a, ?_⟩
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

lemma w075092 {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U)
    (W : ValuationSubring X.functionField) (hW : v124024 U ⊆ W) :
    ∃ x ∈ U, w685947 W (w461946 x : Set X.functionField) := by
  let φ : Γ(X, U) →+* W :=
    (X.presheaf.germ U _ hη).hom.codRestrict W (fun a => hW ⟨hη, a, rfl⟩)
  let y : PrimeSpectrum Γ(X, U) := ⟨(IsLocalRing.maximalIdeal W).comap φ, inferInstance⟩
  have w573381 : ∀ a : Γ(X, U), a ∈ y.asIdeal ↔ W.valuation (X.presheaf.germ U _ hη a) < 1 :=
    fun a => W.valuation_lt_one_iff (φ a)
  have hle : ∀ a : Γ(X, U), W.valuation (X.presheaf.germ U _ hη a) ≤ 1 :=
    fun a => (W.valuation_le_one_iff _).2 (hW ⟨hη, a, rfl⟩)
  have hv1 : ∀ s : Γ(X, U), s ∉ y.asIdeal → W.valuation (X.presheaf.germ U _ hη s) = 1 :=
    fun s hs => le_antisymm (hle s) (not_lt.1 (fun h => hs ((w573381 s).2 h)))
  refine ⟨hU.fromSpec y, w993875 hU y, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, s, hs, rfl⟩ := (w973230 hU hη y (w993875 hU y) g).1 hg
    show _ ∈ W
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀, hv1 s hs, inv_one, mul_one]
    exact hle a
  · intro g hg h1
    obtain ⟨a, s, hs, rfl⟩ := (w973230 hU hη y (w993875 hU y) g).1 hg
    rw [map_mul, map_inv₀, hv1 s hs, inv_one, mul_one] at h1
    refine (w973230 hU hη y (w993875 hU y) _).2 ⟨s, a, fun ha => ?_, ?_⟩
    · exact absurd h1 ((w573381 a).1 ha).ne
    · rw [mul_inv, inv_inv, mul_comm]

lemma w301794 {R : Type} [CommRing R] (t : X ⟶ Spec (.of R)) {U : X.Opens}
    (hη : genericPoint X ∈ U) (a : R) : v996365 t a ∈ v124024 U :=
  ⟨hη, X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (t.appTop ((Scheme.ΓSpecIso (.of R)).inv a)),
    (X.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) _ hη _).trans rfl⟩

end w781790

theorem w781790 : v768034 := by
  intro R _ X _ t U hη
  refine ⟨w781790.w301794 t hη, fun f => ⟨?_, w781790.v569708 hη f⟩,
    fun hU => ⟨fun x hx f hf => w781790.w718459 hU hη x hx f hf,
      fun W hW => w781790.w075092 hU hη W hW⟩⟩
  rintro ⟨h, a, rfl⟩ x hx
  exact ⟨X.presheaf.germ U x hx a, w781790.w663342 hx h a⟩

end w439130.w285463
