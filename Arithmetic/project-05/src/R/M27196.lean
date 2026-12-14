import Mathlib
import R.M97060
import R.M29553
import R.M12810
import R.M44920

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660.w315883

abbrev w432399 := ∀ X : Scheme.{u}, Closeds ↥X → X.IdealSheafData

structure w240048 (W : Scheme.{u}) where
  S1 : Set ↥W
  w649985 : Set ↥W
  w026136 : ↥W
  w486531 : ↥W
  pt : ↥W
  w243931 : IsClosed S1
  w895027 : IsClosed w649985
  w717779 : IsIrreducible S1
  w699475 : IsIrreducible w649985
  w476734 : IsGenericPoint w026136 S1
  w072383 : IsGenericPoint w486531 w649985
  w306245 : pt ∈ S1
  w194159 : pt ∈ w649985

def w529250 {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) : Prop :=
  ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι

theorem w783211 {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) :
    w529250 I J x ↔ ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := Iff.rfl

theorem w457621 {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W}
    (h : w529250 I J x) : w529250 J I x := by
  obtain ⟨U, hU, w214820⟩ := h
  exact ⟨U, hU, w214820.symm⟩

structure w391966 (V : w432399.{u}) : Prop where
  w646332 : ∀ (W : Scheme.{u}) (U : W.Opens) (I J : W.IdealSheafData)
      (y : ↥(U.toScheme)), w529250 I J (U.ι.base y) →
      w529250 (I.comap U.ι) (J.comap U.ι) y
  w578147 : ∀ (W : Scheme.{u}) (I J K : W.IdealSheafData) (x : ↥W),
      w529250 I J x → w529250 J K x → w529250 I K x
  w918994 : ∀ (W X : Scheme.{u}) (f : X ⟶ W) (I J : W.IdealSheafData),
      (I * J).comap f = I.comap f * J.comap f
  base_comp : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X),
      (f ≫ g).base x = g.base (f.base x)
  isClosed_support : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      IsClosed (I.support : Set ↥W)
  w101563 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Topology.IsClosedEmbedding ⇑I.subschemeι.base
  w789881 : ∀ (W : Scheme.{u}) (U : W.Opens), Topology.IsEmbedding ⇑U.ι.base
  w340944 : ∀ (W : Scheme.{u}) (U : W.Opens), IsOpen (U : Set ↥W)
  w682443 : ∀ (W : Scheme.{u}) (U : W.Opens) (I : W.IdealSheafData)
      (y : ↥(U.toScheme)), w900427 (I.comap U.ι) y = w900427 I (U.ι.base y)
  w563547 : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
      w529250 I J x → w900427 I x = w900427 J x
  w536769 : ∀ (k : Type u) [Field k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (D : (U.toScheme).IdealSheafData),
      w208929 (U.ι ≫ p) D →
      ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
        IsGenericPoint y (T : Set ↥(D.subscheme)) →
        (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
        w900427 (V D.subscheme T) y = 1
  range_ι : ∀ (W : Scheme.{u}) (U : W.Opens), Set.range ⇑U.ι.base = (U : Set ↥W)
  range_subschemeι : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Set.range ⇑I.subschemeι.base = (I.support : Set ↥W)
  support_mul : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData),
      ((I * J).support : Set ↥W) = (I.support : Set ↥W) ∪ (J.support : Set ↥W)
  w148031 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      w378854 I →
      ∀ T ∈ irreducibleComponents ↥W, ¬ T ⊆ (I.support : Set ↥W)
  w898731 : ∀ (W : Scheme.{u}) (T : Closeds ↥W),
      ((V W T).support : Set ↥W) = (T : Set ↥W)
  top_mul : ∀ (W : Scheme.{u}) (I : W.IdealSheafData), (⊤ : W.IdealSheafData) * I = I
  w288071 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.Opens)
      (D : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (T' : Closeds ↥(D.subscheme))
      (y : ↥(D.subscheme)),
      (T' : Set ↥(D.subscheme)) = (D.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
      (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (D.support : Set ↥(U.toScheme)) →
      w529250 I (V W T) ((D.subschemeι ≫ U.ι).base y) →
      w529250 ((I.comap U.ι).comap D.subschemeι) (V D.subscheme T') y
  w829596 : ∀ (W : Scheme.{u}) (T : Closeds ↥W) (U : W.Opens)
      (T' : Closeds ↥(U.toScheme)),
      (T' : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      (V W T).comap U.ι = V U.toScheme T'

theorem w289650 {V : w432399.{u}} (hV : w391966 V)
    {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W} (h : w529250 I J x) :
    x ∈ (I.support : Set ↥W) ↔ x ∈ (J.support : Set ↥W) := by
  have h1 := hV.w563547 W I J x h
  constructor
  · intro hx
    have hx' : (1 : ℕ∞) ≤ w900427 I x := (w723165 I x).2 hx
    refine (w723165 J x).1 ?_
    rw [← h1]
    exact hx'
  · intro hx
    have hx' : (1 : ℕ∞) ≤ w900427 J x := (w723165 J x).2 hx
    refine (w723165 I x).1 ?_
    rw [h1]
    exact hx'

def w428741 (V : w432399.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (_p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ C : w240048 W, m = 1 → C.S1 ⊆ (Z.support : Set ↥W) →
    C.w486531 ∉ (Z.support : Set ↥W) → C.w026136 ∉ Mem → C.w486531 ∉ Mem →
    w529250 I (V W ⟨C.S1, C.w243931⟩) C.w026136 → w900427 I C.w026136 = 1 →
    C.w486531 ∈ (I.support : Set ↥W) → False

def w051835 (V : w432399.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  w428741 V W p N μ Mem Z

theorem w628480 (V : w432399.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) :
    w051835 V W p N μ Mem Z ↔ w428741 V W p N μ Mem Z := Iff.rfl

theorem w481300 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) :
    Topology.IsInducing ⇑(D.subschemeι ≫ U.ι).base := by
  have h1 : Topology.IsInducing ⇑D.subschemeι.base :=
    (hV.w101563 U.toScheme D).toIsEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑U.ι.base := (hV.w789881 W U).toIsInducing
  have w990265 : ⇑(D.subschemeι ≫ U.ι).base = ⇑U.ι.base ∘ ⇑D.subschemeι.base := by
    funext y
    exact hV.base_comp _ _ _ D.subschemeι U.ι y
  rw [w990265]
  exact h2.comp h1

theorem w456726 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (ξ : ↥W) (hξ : IsGenericPoint ξ T) (y : ↥(D.subscheme))
    (hy : (D.subschemeι ≫ U.ι).base y = ξ) :
    IsGenericPoint y ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  w172683 (w481300 hV W U D) hξ hy

theorem w842746 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : IsClosed T) :
    IsClosed ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  hT.preimage (w481300 hV W U D).continuous

theorem w588405 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : U.ι.base ⁻¹' T ⊆ (D.support : Set ↥(U.toScheme)))
    (x : ↥W) (hxU : x ∈ (U : Set ↥W)) (w254762 : x ∈ T) :
    ∃ y : ↥(D.subscheme), (D.subschemeι ≫ U.ι).base y = x := by
  have hx : x ∈ Set.range ⇑U.ι.base := by
    rw [hV.range_ι W U]
    exact hxU
  obtain ⟨y₀, hy₀⟩ := hx
  have w889835 : y₀ ∈ (D.support : Set ↥(U.toScheme)) := by
    refine hT ?_
    have h' : U.ι.base y₀ ∈ T := by
      rw [hy₀]
      exact w254762
    exact h'
  have w270105 : y₀ ∈ Set.range ⇑D.subschemeι.base := by
    rw [hV.range_subschemeι U.toScheme D]
    exact w889835
  obtain ⟨y, hy⟩ := w270105
  refine ⟨y, ?_⟩
  rw [hV.base_comp _ _ _ D.subschemeι U.ι y, hy, hy₀]

theorem w320091 {V : w432399.{u}} (hV : w391966 V)
    (W : Scheme.{u}) (N Z : W.IdealSheafData) (C : w240048 W) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (w719162 : C.pt ∈ (U : Set ↥W)) (w040119 : C.pt ∈ (Z.support : Set ↥W))
    (w208075 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (w055025 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hopen : IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (w640063 : C.w486531 ∉ (Z.support : Set ↥W))
    (w488881 : C.w486531 ∈ (N.support : Set ↥W)) : False := by
  have w263691 : IsOpen ((U : Set ↥W)) := hV.w340944 W U
  have w970586 : C.w486531 ∈ (U : Set ↥W) :=
    (C.w072383.mem_open_set_iff w263691).mpr ⟨C.pt, C.w194159, w719162⟩
  have w118618 : ⇑U.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← w799235]
    exact w208075
  have w858904 : ⇑U.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← w799235]
    exact w055025
  obtain ⟨w253539, hy0⟩ := w588405 hV W U H (Z.support : Set ↥W) w118618 C.pt w719162 w040119
  obtain ⟨y2, hy2⟩ := w588405 hV W U H (N.support : Set ↥W) w858904 C.w486531 w970586 w488881
  have w258076 : IsGenericPoint y2 ((H.subschemeι ≫ U.ι).base ⁻¹' C.w649985) :=
    w456726 hV W U H C.w649985 C.w486531 C.w072383 y2 hy2
  have w171892 : IsClosed (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) :=
    (hV.isClosed_support U.toScheme (Z.comap U.ι)).preimage
      (hV.w101563 U.toScheme H).continuous
  have hA : IsClopen (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) := ⟨w171892, hopen⟩
  have hirr : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.w649985) := by
    rw [← w258076.def]
    exact isIrreducible_singleton.closure
  have w028241 : w253539 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
    rw [w799235]
    show U.ι.base (H.subschemeι.base w253539) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H.subschemeι U.ι w253539, hy0]
    exact w040119
  have w639997 : w253539 ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.w649985 := by
    show (H.subschemeι ≫ U.ι).base w253539 ∈ C.w649985
    rw [hy0]
    exact C.w194159
  have hsub := hirr.isPreirreducible.isPreconnected.subset_isClopen hA ⟨w253539, w639997, w028241⟩
  have w883532 : y2 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) :=
    hsub w258076.mem
  apply w640063
  rw [w799235] at w883532
  have h' : U.ι.base (H.subschemeι.base y2) ∈ (Z.support : Set ↥W) := w883532
  rw [← hV.base_comp _ _ _ H.subschemeι U.ι y2, hy2] at h'
  exact h'

private theorem w013646 {V : w432399.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : (Z.support : Set ↥W) ⊆ Mem) :
    w428741 V W p I m Mem Z := by
  intro C _ hS1 _ w396168 _ _ _ _
  exact w396168 (h (hS1 C.w476734.mem))

private theorem w227104 {V : w432399.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (hm : 2 ≤ m) :
    w428741 V W p I m Mem Z := by
  intro _ hm1 _ _ _ _ _ _ _
  omega

private theorem w782390 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (w952903 : m ≤ μ)
    (w512847 : (Z.support : Set ↥W) ⊆ w185976 N μ)
    (ih : w428741 V W p N μ Mem Z) : w428741 V W p I m Mem Z := by
  intro C hm1 hS1 w640063 w396168 w520141 w763468 w472461 w736667
  have w905165 : C.w026136 ∈ C.S1 := C.w476734.mem
  have hM1 : C.w026136 ∉ (M.support : Set ↥W) := fun hh => w396168 (hM hh)
  have hM2 : C.w486531 ∉ (M.support : Set ↥W) := fun hh => w520141 (hM hh)
  obtain ⟨Uc, w643315, w117726⟩ : ∃ Uc : W.Opens, C.w026136 ∈ Uc ∧ M.comap Uc.ι = ⊤ :=
    ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hM1,
      w754318 M _ disjoint_compl_left⟩
  have w298942 : w529250 I N C.w026136 :=
    ⟨Uc, w643315, by rw [hI, hV.w918994, w117726, hV.top_mul]⟩
  have hAN : w529250 N (V W ⟨C.S1, C.w243931⟩) C.w026136 :=
    hV.w578147 W N I (V W ⟨C.S1, C.w243931⟩) C.w026136 (w457621 w298942) w763468
  have w646646 : w900427 M C.w026136 = 0 := (w392610 M C.w026136).2 hM1
  have hle : w900427 N C.w026136 ≤ 1 := by
    have h2 := w926251 M N C.w026136
    rw [w646646, zero_add, ← hI, w472461] at h2
    exact h2
  have w556110 : (μ : ℕ∞) ≤ w900427 N C.w026136 := (w995370 N μ C.w026136).1 (w512847 (hS1 w905165))
  have w014110 : μ ≤ 1 := by exact_mod_cast le_trans w556110 hle
  have hμ1 : μ = 1 := by omega
  have w665803 : w900427 N C.w026136 = 1 := by
    refine le_antisymm hle ?_
    rw [hμ1] at w556110
    exact_mod_cast w556110
  have w357070 : C.w486531 ∈ (N.support : Set ↥W) := by
    rw [hI, hV.support_mul] at w736667
    rcases (Set.mem_union _ _ _).1 w736667 with h' | h'
    · exact absurd h' hM2
    · exact h'
  exact ih C hμ1 hS1 w640063 w396168 w520141 hAN w665803 w357070

private theorem w949239 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U₀ : W.Opens) (C : w240048 W) (w719162 : C.pt ∈ (U₀ : Set ↥W))
    (key : w428741 V U₀.toScheme (U₀.ι ≫ p) (I.comap U₀.ι) m (⇑U₀.ι.base ⁻¹' Mem)
      (Z.comap U₀.ι))
    (hm1 : m = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (w640063 : C.w486531 ∉ (Z.support : Set ↥W))
    (w396168 : C.w026136 ∉ Mem) (w520141 : C.w486531 ∉ Mem)
    (w763468 : w529250 I (V W ⟨C.S1, C.w243931⟩) C.w026136) (w472461 : w900427 I C.w026136 = 1)
    (w736667 : C.w486531 ∈ (I.support : Set ↥W)) : False := by
  have w263691 : IsOpen ((U₀ : Set ↥W)) := hV.w340944 W U₀
  have w097506 : C.w026136 ∈ (U₀ : Set ↥W) :=
    (C.w476734.mem_open_set_iff w263691).mpr ⟨C.pt, C.w306245, w719162⟩
  have w970586 : C.w486531 ∈ (U₀ : Set ↥W) :=
    (C.w072383.mem_open_set_iff w263691).mpr ⟨C.pt, C.w194159, w719162⟩
  have hrange : Set.range ⇑U₀.ι.base = (U₀ : Set ↥W) := hV.range_ι W U₀
  obtain ⟨x1, hx1⟩ : ∃ y, U₀.ι.base y = C.w026136 := by
    rw [← Set.mem_range, hrange]; exact w097506
  obtain ⟨w838305, hx2⟩ : ∃ y, U₀.ι.base y = C.w486531 := by
    rw [← Set.mem_range, hrange]; exact w970586
  obtain ⟨x0, hx0⟩ : ∃ y, U₀.ι.base y = C.pt := by
    rw [← Set.mem_range, hrange]; exact w719162
  have hcont : Continuous ⇑U₀.ι.base := (hV.w789881 W U₀).continuous
  have hg1 : IsGenericPoint x1 (⇑U₀.ι.base ⁻¹' C.S1) :=
    w172683 (hV.w789881 W U₀).toIsInducing C.w476734 hx1
  have hg2 : IsGenericPoint w838305 (⇑U₀.ι.base ⁻¹' C.w649985) :=
    w172683 (hV.w789881 W U₀).toIsInducing C.w072383 hx2
  refine key
    { S1 := ⇑U₀.ι.base ⁻¹' C.S1
      w649985 := ⇑U₀.ι.base ⁻¹' C.w649985
      w026136 := x1
      w486531 := w838305
      pt := x0
      w243931 := C.w243931.preimage hcont
      w895027 := C.w895027.preimage hcont
      w717779 := by
        rw [← hg1.def]
        exact isIrreducible_singleton.closure
      w699475 := by
        rw [← hg2.def]
        exact isIrreducible_singleton.closure
      w476734 := hg1
      w072383 := hg2
      w306245 := by
        show U₀.ι.base x0 ∈ C.S1
        rw [hx0]; exact C.w306245
      w194159 := by
        show U₀.ι.base x0 ∈ C.w649985
        rw [hx0]; exact C.w194159 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [w799235]
    exact Set.preimage_mono hS1
  · rw [w799235]
    intro hcon
    apply w640063
    have h' : U₀.ι.base w838305 ∈ (Z.support : Set ↥W) := hcon
    rwa [hx2] at h'
  · intro hcon
    apply w396168
    have h' : U₀.ι.base x1 ∈ Mem := hcon
    rwa [hx1] at h'
  · intro hcon
    apply w520141
    have h' : U₀.ι.base w838305 ∈ Mem := hcon
    rwa [hx2] at h'
  · have h1 : w529250 I (V W ⟨C.S1, C.w243931⟩) (U₀.ι.base x1) := by
      rw [hx1]; exact w763468
    have h2 := hV.w646332 W U₀ I (V W ⟨C.S1, C.w243931⟩) x1 h1
    rw [hV.w829596 W ⟨C.S1, C.w243931⟩ U₀
      ⟨⇑U₀.ι.base ⁻¹' C.S1, C.w243931.preimage hcont⟩ rfl] at h2
    exact h2
  · show w900427 (I.comap U₀.ι) x1 = 1
    rw [hV.w682443 W U₀ I x1, hx1]
    exact w472461
  · show w838305 ∈ ((I.comap U₀.ι).support : Set ↥(U₀.toScheme))
    rw [w799235]
    show U₀.ι.base w838305 ∈ (I.support : Set ↥W)
    rw [hx2]
    exact w736667

private theorem w900594 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      w428741 V (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    w428741 V W p I m Mem Z := by
  intro C hm1 hS1 w640063 w396168 w520141 w763468 w472461 w736667
  have hz : C.pt ∈ Z.support := hS1 C.w306245
  exact w949239 hV (U C.pt hz) C (hU C.pt hz) (ih C.pt hz) hm1 hS1 w640063
    w396168 w520141 w763468 w472461 w736667

private theorem w384098 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (C : w240048 W) (U₀ : W.Opens) (H₀ : (U₀.toScheme).IdealSheafData)
    (w094256 : (H₀.subscheme).IdealSheafData)
    (w719162 : C.pt ∈ (U₀ : Set ↥W))
    (hH : w208929 (U₀.ι ≫ p) H₀)
    (w055025 : ((N.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (w208075 : ((Z.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hcomp : w378854 w094256)
    (hloc : ∀ x : ↥(H₀.subscheme), (H₀.subschemeι ≫ U₀.ι).base x ∉ Mem →
      ∃ V' : (H₀.subscheme).Opens, x ∈ V' ∧
        w094256.comap V'.ι = ((N.comap U₀.ι).comap H₀.subschemeι).comap V'.ι)
    (key : w428741 V H₀.subscheme (H₀.subschemeι ≫ (U₀.ι ≫ p)) w094256 μ
      (⇑(H₀.subschemeι ≫ U₀.ι).base ⁻¹' Mem) ((Z.comap U₀.ι).comap H₀.subschemeι))
    (hm1 : μ = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (w640063 : C.w486531 ∉ (Z.support : Set ↥W))
    (w396168 : C.w026136 ∉ Mem) (w520141 : C.w486531 ∉ Mem)
    (w763468 : w529250 N (V W ⟨C.S1, C.w243931⟩) C.w026136) (w661588 : w900427 N C.w026136 = 1)
    (w488881 : C.w486531 ∈ (N.support : Set ↥W)) : False := by
  have w040119 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.w306245
  have w263691 : IsOpen ((U₀ : Set ↥W)) := hV.w340944 W U₀
  have w097506 : C.w026136 ∈ (U₀ : Set ↥W) :=
    (C.w476734.mem_open_set_iff w263691).mpr ⟨C.pt, C.w306245, w719162⟩
  have w970586 : C.w486531 ∈ (U₀ : Set ↥W) :=
    (C.w072383.mem_open_set_iff w263691).mpr ⟨C.pt, C.w194159, w719162⟩
  have w118618 : ⇑U₀.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← w799235]
    exact w208075
  have w858904 : ⇑U₀.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← w799235]
    exact w055025
  obtain ⟨w223984, hy1⟩ := w588405 hV W U₀ H₀ (Z.support : Set ↥W) w118618 C.w026136 w097506
    (hS1 C.w476734.mem)
  obtain ⟨w253539, hy0⟩ := w588405 hV W U₀ H₀ (Z.support : Set ↥W) w118618 C.pt w719162 w040119
  obtain ⟨y2, hy2⟩ := w588405 hV W U₀ H₀ (N.support : Set ↥W) w858904 C.w486531 w970586
    w488881
  have w093507 : IsGenericPoint w223984 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    w456726 hV W U₀ H₀ C.S1 C.w026136 C.w476734 w223984 hy1
  have w258076 : IsGenericPoint y2 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.w649985) :=
    w456726 hV W U₀ H₀ C.w649985 C.w486531 C.w072383 y2 hy2
  have w375063 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    w842746 hV W U₀ H₀ C.S1 C.w243931
  have w147230 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.w649985) :=
    w842746 hV W U₀ H₀ C.w649985 C.w895027
  have hA1 : w529250 w094256 ((N.comap U₀.ι).comap H₀.subschemeι) w223984 := by
    refine hloc w223984 ?_
    rw [hy1]
    exact w396168
  have hA2 : w529250 ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩) w223984 := by
    refine hV.w288071 W N U₀ H₀ ⟨C.S1, C.w243931⟩
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩ w223984 rfl ?_ ?_
    · exact fun a ha => w118618 (Set.preimage_mono hS1 ha)
    · rw [hy1]
      exact w763468
  have w427030 : w529250 w094256 (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩) w223984 :=
    hV.w578147 H₀.subscheme w094256 ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩) w223984 hA1 hA2
  have w365422 : w223984 ∈ (w094256.support : Set ↥(H₀.subscheme)) := by
    refine (w289650 hV w427030).2 ?_
    rw [hV.w898731]
    exact w093507.mem
  have w851195 : ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) ∉
      irreducibleComponents ↥(H₀.subscheme) := by
    intro hmem
    refine hV.w148031 H₀.subscheme w094256 hcomp _ hmem ?_
    rw [← w093507.def]
    exact (hV.isClosed_support H₀.subscheme w094256).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr w365422)
  have w331515 : w900427 (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩) w223984 = 1 :=
    hV.w536769 k W p U₀ H₀ hH
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩ w223984 w093507 w851195
  have w621433 : w900427 w094256 w223984 = 1 := by
    rw [hV.w563547 H₀.subscheme w094256
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, w375063⟩) w223984 w427030]
    exact w331515
  have w451314 : w529250 w094256 ((N.comap U₀.ι).comap H₀.subschemeι) y2 := by
    refine hloc y2 ?_
    rw [hy2]
    exact w520141
  have w560726 : y2 ∈ (w094256.support : Set ↥(H₀.subscheme)) := by
    refine (w289650 hV w451314).2 ?_
    rw [w799235, w799235]
    show U₀.ι.base (H₀.subschemeι.base y2) ∈ (N.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2]
    exact w488881
  refine key
    { S1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1
      w649985 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.w649985
      w026136 := w223984
      w486531 := y2
      pt := w253539
      w243931 := w375063
      w895027 := w147230
      w717779 := by
        rw [← w093507.def]
        exact isIrreducible_singleton.closure
      w699475 := by
        rw [← w258076.def]
        exact isIrreducible_singleton.closure
      w476734 := w093507
      w072383 := w258076
      w306245 := by
        show (H₀.subschemeι ≫ U₀.ι).base w253539 ∈ C.S1
        rw [hy0]; exact C.w306245
      w194159 := by
        show (H₀.subschemeι ≫ U₀.ι).base w253539 ∈ C.w649985
        rw [hy0]; exact C.w194159 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [w799235, w799235]
    intro a ha
    show U₀.ι.base (H₀.subschemeι.base a) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι a]
    exact hS1 ha
  · rw [w799235, w799235]
    intro hcon
    apply w640063
    have h' : U₀.ι.base (H₀.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hcon
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2] at h'
    exact h'
  · intro hcon
    apply w396168
    have h' : (H₀.subschemeι ≫ U₀.ι).base w223984 ∈ Mem := hcon
    rwa [hy1] at h'
  · intro hcon
    apply w520141
    have h' : (H₀.subschemeι ≫ U₀.ι).base y2 ∈ Mem := hcon
    rwa [hy2] at h'
  · exact w427030
  · exact w621433
  · exact w560726

private theorem w370943 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), ((U z hz).toScheme).IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), w208929 ((U z hz).ι ≫ p) (H z hz))
    (w055025 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (w208075 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (((H z hz)).subscheme).IdealSheafData)
    (w979399 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme))))
    (w948225 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some w094256 → w378854 w094256)
    (w218904 : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some w094256 → ∀ x : ↥((H z hz).subscheme),
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V' : ((H z hz).subscheme).Opens, x ∈ V' ∧
          w094256.comap V'.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V'.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (w094256 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some w094256 →
      w428741 V ((H z hz).subscheme) ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) w094256 μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    w428741 V W p N μ Mem Z := by
  intro C hm1 hS1 w640063 w396168 w520141 w763468 w472461 w488881
  have hz : C.pt ∈ Z.support := hS1 C.w306245
  have w040119 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.w306245
  rcases w303204 : J C.pt hz with _ | w094256
  · exact w320091 hV W N Z C (U C.pt hz) (H C.pt hz) (hU C.pt hz) w040119
      (w208075 C.pt hz) (w055025 C.pt hz) (w979399 C.pt hz w303204) w640063 w488881
  · exact w384098 hV C (U C.pt hz) (H C.pt hz) w094256 (hU C.pt hz) (hH C.pt hz)
      (w055025 C.pt hz) (w208075 C.pt hz) (w948225 C.pt hz w094256 w303204) (w218904 C.pt hz w094256 w303204)
      (ih C.pt hz w094256 w303204) hm1 hS1 w640063 w396168 w520141 w763468 w472461 w488881

theorem w791839 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : w515323 W p I m Mem Z) : w428741 V W p I m Mem Z := by
  refine w515323.rec
    (motive_1 := fun W' p' I' m' w149007 Z' _ => w428741 V W' p' I' m' w149007 Z')
    (motive_2 := fun W' p' N' μ' w149007 Z' _ => w428741 V W' p' N' μ' w149007 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' w149007 Z' hmem
    exact w013646 I' m' hmem
  · intro W' p' I' m' w149007 Z' hm
    exact w227104 I' m' hm
  · intro W' p' I' m' w149007 Z' M' N' μ' hI' hM' w460291 hZ' w981760 w595052
    exact w782390 hV M' N' μ' hI' hM' w460291 hZ' w595052
  · intro W' p' I' m' w149007 Z' U' hU' w981760 w595052
    exact w900594 hV U' hU' w595052
  · intro W' p' N' μ' w149007 Z' hmem
    exact w013646 N' μ' hmem
  · intro W' p' N' μ' w149007 Z' w952903
    exact w227104 N' μ' w952903
  · intro W' p' N' μ' w149007 Z' U' hU' w981760 w595052
    exact w900594 hV U' hU' w595052
  · intro W' p' N' μ' w149007 Z' U' hU' H' w837062 w898121 w639264 J' w877180 w313737 w960063 w943299 w595052
    exact w370943 hV U' hU' H' w837062 w898121 w639264 J' w877180 w313737 w960063 w595052

theorem w917845 {V : w432399.{u}} (hV : w391966 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : w082766 W p N μ Mem Z) : w051835 V W p N μ Mem Z := by
  show w428741 V W p N μ Mem Z
  refine w082766.rec
    (motive_1 := fun W' p' I' m' w149007 Z' _ => w428741 V W' p' I' m' w149007 Z')
    (motive_2 := fun W' p' N' μ' w149007 Z' _ => w428741 V W' p' N' μ' w149007 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' w149007 Z' hmem
    exact w013646 I' m' hmem
  · intro W' p' I' m' w149007 Z' hm
    exact w227104 I' m' hm
  · intro W' p' I' m' w149007 Z' M' N' μ' hI' hM' w460291 hZ' w981760 w595052
    exact w782390 hV M' N' μ' hI' hM' w460291 hZ' w595052
  · intro W' p' I' m' w149007 Z' U' hU' w981760 w595052
    exact w900594 hV U' hU' w595052
  · intro W' p' N' μ' w149007 Z' hmem
    exact w013646 N' μ' hmem
  · intro W' p' N' μ' w149007 Z' w952903
    exact w227104 N' μ' w952903
  · intro W' p' N' μ' w149007 Z' U' hU' w981760 w595052
    exact w900594 hV U' hU' w595052
  · intro W' p' N' μ' w149007 Z' U' hU' H' w837062 w898121 w639264 J' w877180 w313737 w960063 w943299 w595052
    exact w370943 hV U' hU' H' w837062 w898121 w639264 J' w877180 w313737 w960063 w595052

end w947660.w315883
