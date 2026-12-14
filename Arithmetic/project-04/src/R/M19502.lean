import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M73645
import R.M97060
import R.M93428
import R.M73430
import R.M62299
import R.M04974
import R.M10459
import R.M91027
import R.M50372
import R.M59561
import R.M80447
import R.M17238
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

abbrev w744229 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : w933046.{u} :=
  { base := k, scheme := Y, w011900 := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem w317504 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (w744229 k Y q J).scheme = Y := rfl

@[simp] theorem w809403 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (w744229 k Y q J).w011900 = q := rfl

@[simp] theorem w800037 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (w744229 k Y q J).ideal = J := rfl

def w010268 {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (w624375 p W n)

private theorem w506296 {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem w624375.w119224 {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : w624375 p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.w230504 S ≤ ch.w230504 S' := by
  simp only [w624375.w165618, w583822]
  apply Scheme.IdealSheafData.comap_mono
  apply w506296
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem w577724 {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((w947660.w270152 τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [w947660.w889211 τ]
  have h2 : ∀ x, ((w947660.w270152 τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [w947660.w572132 τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(w947660.w270152 τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(w947660.w270152 τ).inv.base x, h2 x⟩

theorem w274199 {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    w360251 τ.ker U = ⊤ := by
  rw [w830706, Scheme.IdealSheafData.w241542, w799235,
    w577724 τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure w997603 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  w187987 : X'.Opens
  w949835 : IsAffineOpen w187987
  w136077 : ℕ
  w667821 : w624375 p w187987 w136077
  w485565 : Finset (Fin w136077)
  w363251 : w485565.card = c
  coord : Fin w136077
  w408226 : coord ∈ w485565
  w940863 : w360251 τ.ker w187987 = w667821.w230504 w485565

private theorem w447795 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : w624375 p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.v243971 h).w230504 S = (ch.w230504 S).comap (X.homOfLE h) := by
  simp only [w624375.w165618, w624375.v720014]
  rw [Scheme.IdealSheafData.comap_comp]

theorem w727496 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : w626325 p τ c) :
    ∀ x : X, ∃ A : w997603 p τ c, τ.base x ∈ A.w187987 := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, w441061⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.w419453 hxU
  have w901280 : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := w901280
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.v243971 hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [w125619 (Scheme.Hom.ker τ) hVU, w441061,
    w447795 ch hVU S]

structure w804046 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  w187987 : X'.Opens
  w949835 : IsAffineOpen w187987
  w136077 : ℕ
  w667821 : w624375 p w187987 w136077
  not_mem : ∀ x : X, τ.base x ∉ w187987

theorem w477982 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (w997551 : w010268 p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : w804046 p τ, y ∈ F.w187987 := by
  obtain ⟨W, w072924, n, ⟨ch⟩⟩ := w997551 y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← w577724 τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have w001974 : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have w598112 : y ∈ O := Set.mem_inter w072924 w001974
  obtain ⟨U, hyU, w683070⟩ := AlgebraicGeometry.Scheme.w419453 w598112
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (w683070 hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.v243971 hUW, ?_⟩, hyU⟩
  intro x hx
  exact (w683070 hx).2 ⟨x, rfl⟩

def w864029 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → w997603 p τ c) (B : β → w804046 p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).w187987
  | Sum.inr b => (B b).w187987

@[simp] theorem w038311 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → w997603 p τ c) (B : β → w804046 p τ) (a : α) :
    w864029 A B (Sum.inl a) = (A a).w187987 := rfl

@[simp] theorem w564989 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → w997603 p τ c) (B : β → w804046 p τ) (b : β) :
    w864029 A B (Sum.inr b) = (B b).w187987 := rfl

def w884876 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → w997603 p τ c) (B : β → w804046 p τ) :
    (i : α ⊕ β) → (w864029 A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).w667821.w230504 {(A a).coord}
  | Sum.inr _ => ⊤

theorem w396483 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → w997603 p τ c) (B : β → w804046 p τ) (a : α) :
    w884876 A B (Sum.inl a) = (A a).w667821.w230504 {(A a).coord} := rfl

theorem w163032 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → w997603 p τ c) (B : β → w804046 p τ) (b : β) :
    w884876 A B (Sum.inr b) = ⊤ := rfl

structure w526329 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  w345594 : w302673.w308291 (w744229 k X' p (w896909 τ I))
  covers : iSup w345594.w187987 = ⊤
  w949835 : ∀ i : w345594.idx, IsAffineOpen (w345594.w187987 i)
  w371392 : ∀ i : w345594.idx, ∃ n : ℕ,
    Nonempty (w624375 p (w345594.w187987 i) n)
  w927919 : ∀ i : w345594.idx, w345594.w083489 i = ⊤ ∨
    ∃ (n : ℕ) (ch : w624375 p (w345594.w187987 i) n) (j : Fin n),
      w345594.w083489 i = ch.w230504 {j}
  adapted : ∀ i : w345594.idx,
    (w345594.w083489 i = ⊤ ∧ ∀ x : X, τ.base x ∉ w345594.w187987 i) ∨
    ∃ (n : ℕ) (ch : w624375 p (w345594.w187987 i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        w360251 τ.ker (w345594.w187987 i) = ch.w230504 S ∧
        w345594.w083489 i = ch.w230504 {j}

theorem w999172 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : w626325 p τ c) (w997551 : w010268 p) :
    Nonempty (w526329 p τ I c) := by
  classical
  have w512967 : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have w658256 : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ w512967
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : w997603 p τ c ⊕ w804046 p τ,
      y ∈ w864029 (fun a : w997603 p τ c => a) (fun b : w804046 p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := w727496 p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := w477982 p τ w997551 y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : w997603 p τ c ⊕ w804046 p τ,
        ((w864029 (fun a : w997603 p τ c => a) (fun b : w804046 p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := w658256.elim_finite_subcover
    (fun q : w997603 p τ c ⊕ w804046 p τ =>
      ((w864029 (fun a : w997603 p τ c => a) (fun b : w804046 p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (w864029 (fun a : w997603 p τ c => a) (fun b : w804046 p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : w997603 p τ c ⊕ w804046 p τ // q ∈ t }, inferInstance,
    fun q => w864029 (fun a : w997603 p τ c => a) (fun b : w804046 p τ => b) q.1,
    fun q => w884876 (fun a : w997603 p τ c => a)
      (fun b : w804046 p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.w949835
    · exact F.w949835
  · rintro ⟨A | F, _⟩
    · exact ⟨A.w136077, ⟨A.w667821⟩⟩
    · exact ⟨F.w136077, ⟨F.w667821⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.w136077, A.w667821, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.w136077, A.w667821, A.w485565, A.coord, A.w363251, A.w408226,
        A.w940863, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def w915048 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : w626325 p τ c) (w997551 : w010268 p) :
    w526329 p τ I c :=
  (w999172 p τ I c hc hcodim w997551).some

namespace w526329

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : w526329 p τ I c) : C.w345594.v333875 ⟶ X' :=
  C.w345594.w463622

@[simp] theorem v180796 (C : w526329 p τ I c) :
    C.proj = C.w345594.w463622 := rfl

theorem w520761 (C : w526329 p τ I c) : IsAffine C.w345594.v333875 :=
  w302673.w308291.w520761 C.w345594 C.w949835

instance w413354 (C : w526329 p τ I c) : IsAffine C.w345594.v333875 :=
  C.w520761

theorem w998695 (C : w526329 p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  w302673.w308291.w040328 C.w345594 C.w949835

instance w540828 (C : w526329 p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.w998695

theorem w748699 (C : w526329 p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.w345594.w463622 :=
    w302673.w308291.w896353 C.w345594
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.w345594.w463622 p h
    inferInstance

instance w505288 (C : w526329 p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.w748699

theorem w961802 (C : w526329 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    w302673.w308291.w801986 C.w345594
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance w032543 (C : w526329 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.w961802

theorem w995428 (C : w526329 p τ I c) :
    w208929 (C.proj ≫ p) C.w345594.w065798 :=
  w302673.w308291.w995428 C.w345594 C.w927919 C.w371392

theorem v135367 (C : w526329 p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  w302673.w308291.w730185 C.w345594 C.covers

abbrev w245282 (C : w526329 p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev w023789 (C : w526329 p τ I c) : C.w245282 ⟶ C.w345594.v333875 :=
  Limits.pullback.snd τ C.proj

abbrev w762513 (C : w526329 p τ I c) : C.w245282 ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem w437194 (C : w526329 p τ I c) :
    IsPullback C.w762513 C.w023789 τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem w439967 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.w023789 := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.w437194 h

instance w746357 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.w023789 :=
  C.w439967

theorem w465351 (C : w526329 p τ I c) :
    AlgebraicGeometry.Flat C.w762513 := by
  have h : AlgebraicGeometry.Flat C.proj :=
    w302673.w308291.w982191 C.w345594
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.w437194.flip h

instance w196096 (C : w526329 p τ I c) :
    AlgebraicGeometry.Flat C.w762513 :=
  C.w465351

theorem w006141 (C : w526329 p τ I c) :
    AlgebraicGeometry.Smooth C.w762513 := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    w302673.w308291.w896353 C.w345594
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.w437194.flip h

instance w638493 (C : w526329 p τ I c) :
    AlgebraicGeometry.Smooth C.w762513 :=
  C.w006141

theorem w354704 (C : w526329 p τ I c) :
    AlgebraicGeometry.Surjective C.w762513 := by
  have h : AlgebraicGeometry.Surjective C.proj := C.v135367
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.w437194.flip h

instance w411866 (C : w526329 p τ I c) :
    AlgebraicGeometry.Surjective C.w762513 :=
  C.w354704

theorem w765844 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.w023789 = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.w023789 :=
    w836150 C.w437194
  have hf : AlgebraicGeometry.Flat C.proj :=
    w302673.w308291.w982191 C.w345594
  exact w900051 C.w437194

theorem w821388 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.w245282 ⟶ C.w345594.w065798.subscheme,
      f ≫ C.w345594.w065798.subschemeι = C.w023789 := by
  have hle : C.w345594.w065798 ≤ Scheme.Hom.ker C.w023789 := by
    have w441061 : Scheme.Hom.ker C.w023789
        = (Scheme.Hom.ker τ).comap C.w345594.w463622 := C.w765844
    rw [w441061]
    refine w302673.w308291.w177587 C.w345594 ?_
    intro i
    have e1 : C.w345594.w065798.comap (C.w345594.w415246 i)
        = C.w345594.w083489 i :=
      w302673.w308291.w473708 C.w345594 i
    have e2 : ((Scheme.Hom.ker τ).comap C.w345594.w463622).comap
          (C.w345594.w415246 i)
        = w360251 (Scheme.Hom.ker τ) (C.w345594.w187987 i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        w302673.w308291.w556927, w830706]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, w839087, w688804, hloc⟩
    · exact le_of_eq (htop.trans (w274199 τ _ hnot).symm)
    · rw [hloc, w688804]
      exact ch.w119224 (Finset.singleton_subset_iff.mpr w839087)
  have hle' : Scheme.Hom.ker C.w345594.w065798.subschemeι
      ≤ Scheme.Hom.ker C.w023789 := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.w345594.w065798.subschemeι C.w023789 hle',
    IsClosedImmersion.lift_fac C.w345594.w065798.subschemeι C.w023789 hle'⟩

def w778591 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    C.w245282 ⟶ C.w345594.w065798.subscheme :=
  (C.w821388).choose

theorem w672936 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    C.w778591 ≫ C.w345594.w065798.subschemeι = C.w023789 :=
  (C.w821388).choose_spec

theorem w685346 (C : w526329 p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.w345594.v333875 ⟶ Z) :
    C.w778591 ≫ C.w345594.w065798.subschemeι ≫ h = C.w023789 ≫ h := by
  rw [← Category.assoc, C.w672936]

private theorem w486604 (C : w526329 p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.w778591 ≫ C.w345594.w065798.subschemeι) := by
  rw [C.w672936]
  infer_instance

theorem w800011 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.w778591 := by
  have := w486604 C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.w778591
    C.w345594.w065798.subschemeι

instance w893228 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.w778591 :=
  C.w800011

def w751817 (C : w526329 p τ I c) : C.w345594.v333875.IdealSheafData :=
  (w896909 τ I).comap C.proj

theorem w014631 (C : w526329 p τ I c) :
    C.w751817 = (w896909 τ I).comap C.proj := rfl

def w500246 (C : w526329 p τ I c) :
    C.w345594.w065798.subscheme.IdealSheafData :=
  C.w751817.comap C.w345594.w065798.subschemeι

theorem w055231 (C : w526329 p τ I c) :
    C.w500246 = C.w751817.comap C.w345594.w065798.subschemeι := rfl

private theorem w645743 (C : w526329 p τ I c) [IsClosedImmersion τ]
    (i : C.w345594.idx) :
    C.w345594.w083489 i ≤ w360251 (Scheme.Hom.ker τ) (C.w345594.w187987 i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, w839087, w441061, hloc⟩
  · have h1 := w274199 τ (C.w345594.w187987 i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, w441061]
    exact ch.w119224 (Finset.singleton_subset_iff.mpr w839087)

private theorem w148141 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    C.w345594.w065798 ≤ (Scheme.Hom.ker τ).comap C.w345594.w463622 := by
  refine w302673.w308291.w177587 C.w345594 ?_
  intro i
  rw [w302673.w308291.w473708,
    ← Scheme.IdealSheafData.comap_comp,
    w302673.w308291.w556927]
  exact w645743 C i

theorem w701563 (C : w526329 p τ I c)
    [IsClosedImmersion τ] :
    C.w751817 = w896909 C.w345594.w065798.subschemeι C.w500246 := by
  have hG : Scheme.Hom.ker C.w345594.w065798.subschemeι = C.w345594.w065798 := by
    simp
  have hle : Scheme.Hom.ker C.w345594.w065798.subschemeι ≤ C.w751817 := by
    rw [hG, C.w014631]
    exact le_trans (w148141 C)
      (Scheme.IdealSheafData.comap_mono C.proj (w626933 τ I))
  have h2 := w742345 C.w345594.w065798.subschemeι C.w751817 hle
    C.w500246 C.w055231
  exact h2.symm

theorem w734226 (C : w526329 p τ I c)
    [IsClosedImmersion τ] :
    C.w500246 = w896909 C.w778591 (I.comap C.w762513) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have w947021 : AlgebraicGeometry.Flat C.proj :=
    w302673.w308291.w982191 C.w345594
  have h1 : (w896909 τ I).comap C.proj
      = w896909 C.w023789 (I.comap C.w762513) :=
    w917291 C.w437194 I
  have h2 : w896909 C.w023789 (I.comap C.w762513)
      = w896909 C.w345594.w065798.subschemeι
          (w896909 C.w778591 (I.comap C.w762513)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.w762513) C.w778591
      C.w345594.w065798.subschemeι
    rw [C.w672936] at h
    exact h
  have h3 : (w896909 C.w345594.w065798.subschemeι
        (w896909 C.w778591 (I.comap C.w762513))).comap
        C.w345594.w065798.subschemeι
      = w896909 C.w778591 (I.comap C.w762513) :=
    w711317
      C.w345594.w065798.subschemeι (w896909 C.w778591 (I.comap C.w762513))
  rw [C.w055231, C.w014631, h1, h2, h3]

end w526329

end w947660

end
