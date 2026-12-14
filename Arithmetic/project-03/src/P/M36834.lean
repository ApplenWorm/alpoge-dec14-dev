module
public import P.M53833
public import P.M16990
public import P.M59310

noncomputable section
namespace w439130.w611278.w561494
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain w681870 Topology

namespace w731699

theorem w196420 {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyQuasiFinite f] {x y : X} (h : x ⤳ y)
    (e : f x = f y) : x = y := by
  haveI : DiscreteTopology (f ⁻¹' {f y}) := (f.isDiscrete_preimage_singleton (f y)).to_subtype
  have hs : (⟨x, e⟩ : f ⁻¹' {f y}) ⤳ ⟨y, rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val hs.eq

theorem w378599 (hD : w496869) {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]
    [Ring.DimensionLEOne R] (h : X ⟶ Spec (.of R)) [LocallyOfFiniteType h] [QuasiCompact h] :
    TopologicalSpace.NoetherianSpace X ∧ topologicalKrullDim X < ⊤ := by
  haveI : CompactSpace X :=
    ⟨by simpa using QuasiCompact.isCompact_preimage (f := h) Set.univ isOpen_univ isCompact_univ⟩
  haveI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian h }
  exact ⟨inferInstance, hD X R h inferInstance inferInstance⟩

theorem w205272 (hPG : w338863) {X : Scheme.{0}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤) (g : X ⟶ X)
    (hg : ∀ x y, x ⤳ y → g x = g y → x = y) : g (genericPoint X) = genericPoint X := by
  obtain ⟨x, m, hm, hx, hmax⟩ := hPG X g g.continuous hX hg
  obtain rfl : genericPoint X = x := hmax _ (genericPoint_specializes x)
  have key : ∀ k, g^[k + 1] (genericPoint X) = genericPoint X → g (genericPoint X) = genericPoint X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      rw [Function.iterate_succ_apply] at hk
      have := (genericPoint_specializes (g (genericPoint X))).map (g.continuous.iterate (k + 1))
      rw [hk] at this
      exact (this.antisymm (genericPoint_specializes _)).eq
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact key k hx

variable {X : Scheme.{0}} [IsIntegral X]

def w018269 (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) : X.functionField ⟶ X.functionField :=
  X.presheaf.stalkSpecializes (by rw [hg] : g (genericPoint X) ⤳ genericPoint X) ≫ g.stalkMap (genericPoint X)

theorem w347505 (g : X ⟶ X) (hg : g (genericPoint X) = genericPoint X) (V : X.Opens) [Nonempty V]
    [Nonempty (g ⁻¹ᵁ V)] (t : Γ(X, V)) :
    w018269 g hg (X.germToFunctionField V t) = X.germToFunctionField (g ⁻¹ᵁ V) (g.app V t) := by
  have e : X.germToFunctionField V ≫ w018269 g hg = g.app V ≫ X.germToFunctionField (g ⁻¹ᵁ V) := by
    simp only [Scheme.germToFunctionField, w018269]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  have := congrArg (fun q => q t) e
  simpa only [CommRingCat.comp_apply] using this

theorem w246074 {K : Type} [Field K] {A : w864268 K} {P : A.v566686 (algebraMap K A.v777681)}
    (hP : w405265 P (RingHom.id _)) (N : ℕ)
    (hg : (𝟙 A.toOver ^ N).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    w405265 (N • P) (w018269 (𝟙 A.toOver ^ N).left hg).hom := by
  unfold w405265 at hP ⊢
  have e1 : Additive.toMul (N • P) = Additive.toMul P ≫ 𝟙 A.toOver ^ N := by
    rw [MonObj.comp_pow, Category.comp_id]; rfl
  rw [e1, Over.comp_left, hP]
  simp [w018269, Spec.map_comp, Category.assoc]

theorem w014661 (hPL : w953830) {K : Type} [Field K] {A : w864268 K} {a b : ℕ}
    {φ ψ : A.v777681 →ₐ[K] A.v777681} (ha : w984574 A a φ) (hb : w984574 A b ψ) :
    w984574 A (a * b) (φ * ψ) := by
  obtain ⟨P, hP, w745873⟩ := ha
  obtain ⟨Q, hQ, w959584⟩ := hb
  have L := hPL K A.v777681 A (algebraMap K _)
  obtain rfl : Q = P := (L.1 _ (RingHom.id_comp _)).unique hQ hP
  have hφ : (φ : A.v777681 →+* A.v777681).comp (algebraMap K _) = algebraMap K _ := φ.comp_algebraMap
  have h1 := (L.2.2.2 A.v777681 φ (algebraMap K _) hφ).2 _ _ hQ
  have h2 := (L.2.2.2 A.v777681 φ (algebraMap K _) hφ).2 _ _ w959584
  rw [RingHom.comp_id] at h1
  have e : A.w565484 (φ : A.v777681 →+* A.v777681) hφ Q = a • Q := (L.1 _ hφ).unique h1 w745873
  rw [map_nsmul, e, smul_smul, mul_comm b a] at h2
  exact ⟨Q, hQ, h2⟩

theorem w200187 (hPL : w953830) {K : Type} [Field K] {A : w864268 K} {n : ℕ}
    {φ : A.v777681 →ₐ[K] A.v777681} (h : w984574 A n φ) (k : ℕ) : w984574 A (n ^ k) (φ ^ k) := by
  induction k with
  | zero =>
    obtain ⟨P, hP, -⟩ := h
    exact ⟨P, hP, by rw [pow_zero, one_smul]; exact hP⟩
  | succ k ih => rw [pow_succ', pow_succ']; exact w014661 hPL h ih

theorem w472116 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L}
    (𝒩 : w611878 A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.w630204 ≫ f = g ≫ 𝒩.w630204) {y : 𝒩.left}
    {x : A.v777681} (hx : x ∈ 𝒩.w461946 (f y)) : w018269 g hg x ∈ 𝒩.w461946 y := by
  obtain ⟨U, hU, w713276, s, rfl⟩ := hx
  have gen : ∀ V : 𝒩.left.Opens, Nonempty (𝒩.w630204 ⁻¹ᵁ V) → 𝒩.w630204 (genericPoint _) ∈ V := fun V h =>
    ((genericPoint_spec _).mem_open_set_iff (𝒩.w630204 ⁻¹ᵁ V).isOpen).mpr (by simpa using h)
  have pt : f (𝒩.w630204 (genericPoint A.toOver.left)) = 𝒩.w630204 (genericPoint _) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, hg]
  have hne' : Nonempty (𝒩.w630204 ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [pt] using gen U w713276⟩⟩
  haveI := w713276
  haveI : Nonempty (g ⁻¹ᵁ (𝒩.w630204 ⁻¹ᵁ U)) := ⟨⟨genericPoint _, by simpa [hg] using gen U w713276⟩⟩
  refine ⟨f ⁻¹ᵁ U, hU, hne', f.app U s, ?_⟩
  rw [w347505]
  have key : ∀ (a b : A.toOver.left ⟶ 𝒩.left) (_ : a = b) (ha : genericPoint _ ∈ a ⁻¹ᵁ U)
      (hb : genericPoint _ ∈ b ⁻¹ᵁ U), A.toOver.left.presheaf.germ (a ⁻¹ᵁ U) _ ha (a.app U s) =
        A.toOver.left.presheaf.germ (b ⁻¹ᵁ U) _ hb (b.app U s) := by
    rintro a _ rfl _ _; rfl
  exact key (g ≫ 𝒩.w630204) (𝒩.w630204 ≫ f) e.symm _ _

theorem w571521 {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L}
    (𝒩 : w611878 A R) (f : 𝒩.left ⟶ 𝒩.left) (g : A.toOver.left ⟶ A.toOver.left)
    (hg : g (genericPoint _) = genericPoint _) (e : 𝒩.w630204 ≫ f = g ≫ 𝒩.w630204)
    (φ : A.v777681 →ₐ[L] A.v777681) (hφ : ∀ x, φ x = w018269 g hg x) (k : ℕ) :
    ∀ {y : 𝒩.left} {x : A.v777681}, x ∈ 𝒩.w461946 (f^[k] y) → (φ ^ k) x ∈ 𝒩.w461946 y := by
  induction k with
  | zero => intro y x hx; simpa using hx
  | succ k ih =>
    intro y x hx
    rw [Function.iterate_succ_apply] at hx
    rw [pow_succ', AlgHom.mul_apply, hφ]
    exact w472116 𝒩 f g hg e (ih hx)

theorem w837245 {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (w : HeightOneSpectrum (𝓞 K)) (O : Subalgebra (𝓞 K) F) (hO : w605109 K O)
    (hw : ∀ c : K, algebraMap K F c ∈ O ↔ w.valuation K c ≤ 1) (φ : F →ₐ[K] F) (h : ∀ x ∈ O, φ x ∈ O) (x : F) :
    φ x ∈ O ↔ x ∈ O := by
  refine ⟨fun hx => ?_, h x⟩
  by_cases x0 : x = 0
  · rw [x0]; exact O.zero_mem
  obtain ⟨c, c0, h1, h2⟩ := w901816.w621368 K F w O hO hw x x0
  have w090228 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr c0
  have hc : algebraMap K F c ∈ O := by
    have := O.mul_mem hx (h _ h2)
    rwa [← map_mul, mul_div_cancel₀ _ x0, AlgHom.commutes] at this
  have : x = algebraMap K F c * (x / algebraMap K F c) := by field_simp
  rw [this]
  exact O.mul_mem hc h1

theorem w650689 (hPG : w338863) {X S : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ X)
    [LocallyQuasiFinite f] (hf : f ≫ p = p) [TopologicalSpace.NoetherianSpace X] (hX : topologicalKrullDim X < ⊤)
    (s : S) (hs : IsClosed ({s} : Set S)) (w713276 : ∃ x, p x = s) :
    ∃ (z : X) (m : ℕ), p z = s ∧ 0 < m ∧ f^[m] z = z ∧ ∀ y, y ⤳ z → p y = p z → y = z := by
  have hY : IsClosed (p ⁻¹' {s}) := hs.preimage p.continuous
  haveI : QuasiSober (p ⁻¹' {s}) := hY.isClosedEmbedding_subtypeVal.quasiSober
  have w834811 : ∀ y, p (f y) = p y := fun y => by rw [← Scheme.Hom.comp_apply, hf]
  obtain ⟨z₀, hz₀⟩ := w713276
  haveI : Nonempty (p ⁻¹' {s}) := ⟨⟨z₀, hz₀⟩⟩
  let w387513 : p ⁻¹' {s} → p ⁻¹' {s} := fun y => ⟨f y, (w834811 y).trans y.2⟩
  obtain ⟨⟨z, hz⟩, m, hm, hper, hmax⟩ := hPG (p ⁻¹' {s}) w387513
    ((f.continuous.comp continuous_subtype_val).subtype_mk _)
    ((topologicalKrullDim_subspace_le _ _).trans_lt hX)
    (fun x y hxy e => Subtype.ext (w196420 f (hxy.map continuous_subtype_val) (congrArg Subtype.val e)))
  have iter : ∀ k (y : p ⁻¹' {s}), (w387513^[k] y).1 = f^[k] y.1 := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine ⟨z, m, hz, hm, by rw [← iter m ⟨z, hz⟩, hper], fun y hy e => ?_⟩
  exact congrArg Subtype.val (hmax ⟨y, e.trans hz⟩ (IsInducing.subtypeVal.specializes_iff.mp hy))

theorem w909145 (hPL : w953830) {K : Type} [Field K] (A : w864268 K) (n : ℕ)
    (hξ : (𝟙 A.toOver ^ n).left (genericPoint A.toOver.left) = genericPoint A.toOver.left) :
    ∃ φ : A.v777681 →ₐ[K] A.v777681, w984574 A n φ ∧ ∀ x, φ x = w018269 _ hξ x := by
  obtain ⟨P, hP, -⟩ := (hPL K A.v777681 A (algebraMap K _)).1 (RingHom.id _) (RingHom.id_comp _)
  have w773064 := w246074 hP n hξ
  have hcomp := ((hPL K A.v777681 A (algebraMap K _)).2.1 _ _ w773064).1
  refine ⟨{ (w018269 _ hξ).hom with commutes' := fun c => congrArg (· c) hcomp }, ⟨P, hP, w773064⟩, fun _ => rfl⟩

end w731699

open w731699 in
public theorem w926419 : w949809 := by
  intro _ hPL hPG w190408 K _ _ A 𝒩 w n hn hss
  have hD : w496869 := w098068
  obtain ⟨f, hqf, hf, hgen⟩ := hss.2 n hn
  haveI := hqf
  haveI : IsPreimmersion 𝒩.w630204 := MorphismProperty.of_isPullback (P := @IsPreimmersion) 𝒩.isPullback.flip
    (IsPreimmersion.of_isLocalization (nonZeroDivisors (𝓞 K)))
  have w273317 : ∀ x, f (𝒩.w630204 x) = 𝒩.w630204 ((𝟙 A.toOver ^ n).left x) := fun x => by
    rw [← Scheme.Hom.comp_apply, hgen, Scheme.Hom.comp_apply]
  obtain ⟨hAN, w057948⟩ := w378599 hD A.toOver.hom
  haveI := hAN
  have hξ : (𝟙 A.toOver ^ n).left (genericPoint _) = genericPoint _ :=
    w205272 hPG w057948 _ fun x y hxy e => 𝒩.w630204.isEmbedding.injective
      (w196420 f (hxy.map 𝒩.w630204.continuous) (by rw [w273317, w273317, e]))
  haveI := 𝒩.smooth
  haveI := 𝒩.w004176
  obtain ⟨w613879, w660390⟩ := w378599 hD 𝒩.hom
  haveI := w613879
  obtain ⟨z, m, hzs, hm, hzf, hmax⟩ := w650689 hPG 𝒩.hom f hf w660390
    (⟨w.asIdeal, w.isPrime⟩ : PrimeSpectrum (𝓞 K))
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (w.isPrime.isMaximal w.ne_bot)) (hss.1.surj _)
  obtain ⟨O, hO, w387345, w107972⟩ := w190408 K A 𝒩 w z (by rw [hzs]) hmax
  obtain ⟨φ, hmul, hφ⟩ := w909145 hPL A n hξ
  have maps : ∀ x ∈ O, (φ ^ m) x ∈ O := by
    intro x hx
    have hx' : x ∈ 𝒩.w461946 (f^[m] z) := by rw [hzf, hO]; exact hx
    have := w571521 𝒩 f _ hξ hgen φ hφ m hx'
    rw [hO] at this
    exact this
  exact ⟨z, O, m, φ ^ m, hm, hO, w387345, w107972, w200187 hPL hmul m, w837245 w O w387345 w107972 _ maps⟩

end w439130.w611278.w561494
