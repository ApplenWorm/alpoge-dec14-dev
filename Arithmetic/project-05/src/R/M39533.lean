import Mathlib
import R.M25534
import R.M86799
import R.M97060
import R.M93428
import R.M90830
import R.M29553
import R.M12810
import R.M10459
import R.M91027
import R.M50372
import R.M19502
import R.M59561
import R.M17238
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

private def w436694 {Y : Scheme.{u}} {k : Type u} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {V : Y.Opens} {m : ℕ} (c : w624375 q V m)
    (w553300 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map)) :
    w624375 (V.ι ≫ q) (⊤ : V.toScheme.Opens) m where
  map := (⊤ : V.toScheme.Opens).ι ≫ c.map
  w876678 := by rw [Category.assoc, c.w876678]
  w790410 := w553300

private theorem w536757 {Y : Scheme.{u}} {k : Type u} [Field k]
    {q : Y ⟶ Spec (CommRingCat.of k)} {V : Y.Opens} {m : ℕ} (c : w624375 q V m)
    (w553300 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ c.map))
    (S : Finset (Fin m)) :
    w360251 (c.w230504 S) (⊤ : V.toScheme.Opens) = (w436694 c w553300).w230504 S := by
  simp only [w830706, w624375.w165618]
  exact (Scheme.IdealSheafData.comap_comp _ _ _).symm

private theorem w733597 {Z : Scheme.{u}} {k : Type u} [Field k]
    (p : Z ⟶ Spec (CommRingCat.of k)) (w512847 : IsAffineOpen (⊤ : Z.Opens)) {m : ℕ}
    (c : w624375 p (⊤ : Z.Opens) m) (j : Fin m) (D : Z.IdealSheafData)
    (hD : w360251 D (⊤ : Z.Opens) = c.w230504 {j})
    (hsupp : ∀ y : ↥Z, y ∈ D.support) (y₀ : ↥Z) : False := by
  have hnzd := w224341 w512847 c j
  have hno : ∀ y : ↥Z, y ∉ Z.basicOpen (c.v724479 j) := by
    intro y hy
    have hu := (Z.mem_basicOpen (c.v724479 j) y trivial).mp hy
    have h1 : w787969 D y ≠ ⊤ := (w784718 D y).mp (hsupp y)
    apply h1
    rw [w858588 p w512847 c j D hD y trivial, Ideal.span_singleton_eq_top]
    exact hu
  have hnil : IsNilpotent (c.v724479 j) := by
    rw [Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact w512847.isCompact]
    refine le_antisymm ?_ bot_le
    intro y hy
    exact absurd hy (hno y)
  obtain ⟨n, hn⟩ := hnil
  have w313712 : (1 : ↑(Z.presheaf.obj (Opposite.op (⊤ : Z.Opens)))) = 0 :=
    (mem_nonZeroDivisors_iff.mp (pow_mem hnzd n)).2 1 (by rw [one_mul, hn])
  have h1 : w787969 D y₀ ≠ ⊤ := (w784718 D y₀).mp (hsupp y₀)
  apply h1
  rw [w858588 p w512847 c j D hD y₀ trivial, Ideal.eq_top_iff_one]
  have w595676 : (1 : ↑(Z.presheaf.stalk y₀)) = 0 := by
    have h := congrArg (CommRingCat.Hom.hom (Z.presheaf.germ (⊤ : Z.Opens) y₀ trivial)) w313712
    simp at h
  rw [w595676]
  exact Submodule.zero_mem _

theorem w693049 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (K : Y.IdealSheafData)
    (hfin : (irreducibleComponents ↥Y).Finite)
    (hloc : ∀ y : ↥Y, y ∈ K.support → ∃ (U : Y.Opens) (_ : y ∈ U) (m : ℕ)
      (ch : w624375 q U m) (S : Finset (Fin m)),
      S.Nonempty ∧ w360251 K U = ch.w230504 S) :
    w378854 K := by
  rw [w027300]
  intro T hT w894881
  have w081320 : IsIrreducible T := hT.1
  have w524222 : (irreducibleComponents ↥Y \ {T}).Finite := hfin.subset Set.sdiff_subset
  have w004387 : IsClosed (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion w524222
      (fun s hs => isClosed_of_mem_irreducibleComponents s hs.1)
  have w916612 : ∀ z : ↥Y, z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) → z ∈ T := by
    intro z hz
    by_cases w214820 : irreducibleComponent z = T
    · rw [← w214820]
      exact mem_irreducibleComponent
    · exact (hz (Set.mem_sUnion.mpr ⟨irreducibleComponent z,
        ⟨irreducibleComponent_mem_irreducibleComponents z,
          fun hmem => w214820 (Set.mem_singleton_iff.mp hmem)⟩,
        mem_irreducibleComponent⟩)).elim
  obtain ⟨x, w254762, w538510⟩ :
      ∃ x : ↥Y, x ∈ T ∧ x ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) := by
    by_contra hcon
    push Not at hcon
    have hsub : T ⊆ ⋃₀ ((w524222.toFinset : Finset (Set ↥Y)) : Set (Set ↥Y)) := by
      intro t ht
      rw [Set.Finite.coe_toFinset]
      exact hcon t ht
    obtain ⟨C, w485066, w807069⟩ := isIrreducible_iff_sUnion_isClosed.mp w081320 w524222.toFinset
      (fun C hC => isClosed_of_mem_irreducibleComponents C (w524222.mem_toFinset.mp hC).1) hsub
    have hC := w524222.mem_toFinset.mp w485066
    exact hC.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm (hT.2 hC.1.1 w807069) w807069))
  obtain ⟨U, hxU, m, ch, S, w901280, hKU⟩ := hloc x (w894881 w254762)
  obtain ⟨j, w839087⟩ := w901280
  have w692410 : IsOpen ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) :=
    U.isOpen.inter w004387.isOpen_compl
  obtain ⟨V, w440107, hxV, w525143⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨(U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ, w692410⟩ : Y.Opens) from
      ⟨hxU, w538510⟩)
  have w069016 : (V : Set ↥Y) ⊆ ((U : Set ↥Y) ∩ (⋃₀ (irreducibleComponents ↥Y \ {T}))ᶜ) := w525143
  have hVU : V ≤ U := fun z hz => (w069016 hz).1
  have w613849 : ∀ z : ↥Y, z ∈ V → z ∉ (⋃₀ (irreducibleComponents ↥Y \ {T})) :=
    fun z hz => (w069016 hz).2
  have hKV : w360251 K V = (ch.v243971 hVU).w230504 S :=
    w575961 hVU ch K S hKU
  have : IsAffine V.toScheme := w440107
  have w054966 : IsAffineOpen (⊤ : V.toScheme.Opens) := isAffineOpen_top V.toScheme
  have w553300 : AlgebraicGeometry.Etale ((⊤ : V.toScheme.Opens).ι ≫ (ch.v243971 hVU).map) := by
    have : AlgebraicGeometry.Etale (ch.v243971 hVU).map := (ch.v243971 hVU).w790410
    infer_instance
  have w264864 : ∀ y : ↥V.toScheme, (V.ι).base y ∈ V := by
    intro y
    have h : ((V.ι).base y) ∈ (V : Set ↥Y) := by
      rw [← Scheme.Opens.range_ι V]
      exact ⟨y, rfl⟩
    exact h
  have hsupp : ∀ y : ↥V.toScheme,
      y ∈ ((ch.v243971 hVU).w230504 ({j} : Finset (Fin m))).support := by
    intro y
    have hyV : (V.ι).base y ∈ V := w264864 y
    have hyT : (V.ι).base y ∈ T := w916612 _ (w613849 _ hyV)
    have hmem : (V.ι).base y ∈ (K.support : Set ↥Y) := w894881 hyT
    have h2 : y ∈ ((K.comap V.ι).support : Set ↥V.toScheme) := by
      rw [w799235 V.ι K]
      exact hmem
    have h3 : y ∈ ((ch.v243971 hVU).w230504 S).support := by
      rw [← hKV, w830706]
      exact h2
    rw [← w723165] at h3 ⊢
    exact le_trans h3 (w599721
      ((ch.v243971 hVU).w119224 (Finset.singleton_subset_iff.mpr w839087)) y)
  have y₀ : ↥V.toScheme := (⟨x, hxV⟩ : ↥V)
  exact w733597 (V.ι ≫ q) w054966 (w436694 (ch.v243971 hVU) w553300) j
    ((ch.v243971 hVU).w230504 ({j} : Finset (Fin m)))
    (w536757 (ch.v243971 hVU) w553300 ({j} : Finset (Fin m))) hsupp y₀

namespace w526329

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev w794843 (C : w526329 p τ I c) : Scheme.{u} :=
  C.w345594.w065798.subscheme

abbrev w860604 (C : w526329 p τ I c) :
    C.w794843 ⟶ Spec (CommRingCat.of k) :=
  C.w345594.w065798.subschemeι ≫ C.proj ≫ p

theorem w540467 (C : w526329 p τ I c) :
    AlgebraicGeometry.Smooth C.w860604 :=
  ((w887372 (C.proj ≫ p) C.w345594.w065798).mp
    C.w995428).2

theorem w356456 (C : w526329 p τ I c) :
    w059955 C.w860604 ([] : List C.w794843.IdealSheafData) := by
  have : AlgebraicGeometry.Smooth C.w860604 := C.w540467
  exact w215506 C.w860604

theorem w258376 (C : w526329 p τ I c) : IsAffine C.w794843 := by
  have : IsAffine C.w345594.v333875 := C.w520761
  exact isAffine_of_isAffineHom C.w345594.w065798.subschemeι

instance w585697 (C : w526329 p τ I c) : IsAffine C.w794843 :=
  C.w258376

theorem w277426 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    IsAffine C.w245282 := by
  have : IsAffine C.w345594.v333875 := C.w520761
  have := C.w439967
  exact isAffine_of_isAffineHom C.w023789

instance w699940 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    IsAffine C.w245282 :=
  C.w277426

theorem w838738 (C : w526329 p τ I c)
    [TopologicalSpace.NoetherianSpace ↥C.w345594.v333875] :
    w378854 C.w345594.w065798 := by
  refine w693049 (C.proj ≫ p) C.w345594.w065798
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨i, hi⟩ := C.w345594.w930951 y
  rcases C.w927919 i with htop | ⟨n, ch, j, hch⟩
  · exfalso
    have h1 : w360251 C.w345594.w065798 (C.w345594.w615074 i) = ⊤ := by
      rw [w302673.w308291.w521422, htop]
      simp
    exact w042609 _ _ h1 y hi hy
  · refine ⟨C.w345594.w615074 i, hi, n, C.w345594.w286156 i ch, {j},
      ⟨j, Finset.mem_singleton_self j⟩, ?_⟩
    rw [w302673.w308291.w521422, hch,
      w302673.w308291.w934427]

theorem w608450 (C : w526329 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.w778591 ≤ C.w500246 := by
  rw [C.w734226]
  exact w626933 C.w778591 (I.comap C.w762513)

theorem w324051 (C : w526329 p τ I c)
    [IsClosedImmersion τ] :
    (C.w500246.support : Set ↥C.w794843) ⊆
      ((Scheme.Hom.ker C.w778591).support : Set ↥C.w794843) := by
  intro x hx
  have hx' : x ∈ C.w500246.support := hx
  rw [w784718] at hx'
  show x ∈ (Scheme.Hom.ker C.w778591).support
  rw [w784718]
  intro w441061
  have h1 := w249284 (w608450 C) x
  rw [w441061, top_le_iff] at h1
  exact hx' h1

theorem w687790 (C : w526329 p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.w794843]
    (hloc : ∀ x : ↥C.w245282, ∃ (W : C.w794843.Opens)
      (_ : C.w778591.base x ∈ W) (m : ℕ) (ch : w624375 C.w860604 W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ w360251 (Scheme.Hom.ker C.w778591) W = ch.w230504 S) :
    w378854 (Scheme.Hom.ker C.w778591) := by
  refine w693049 C.w860604 (Scheme.Hom.ker C.w778591)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x : ↥C.w245282, C.w778591.base x = y := by
    have hr : ((Scheme.Hom.ker C.w778591).support : Set ↥C.w794843)
        = Set.range (⇑C.w778591) := by
      rw [Scheme.Hom.support_ker]
      exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
        C.w778591).isClosed_range.closure_eq
    have hy' : y ∈ Set.range (⇑C.w778591) := by
      rw [← hr]; exact hy
    exact hy'
  obtain ⟨W, hW, m, ch, S, hS, hres⟩ := hloc x
  exact ⟨W, hx ▸ hW, m, ch, S, hS, hres⟩

theorem w090243 (C : w526329 p τ I c) [IsClosedImmersion τ]
    [TopologicalSpace.NoetherianSpace ↥C.w794843]
    (hloc : ∀ x : ↥C.w245282, ∃ (W : C.w794843.Opens)
      (_ : C.w778591.base x ∈ W) (m : ℕ) (ch : w624375 C.w860604 W m)
      (S : Finset (Fin m)),
      S.Nonempty ∧ w360251 (Scheme.Hom.ker C.w778591) W = ch.w230504 S) :
    w378854 C.w500246 := by
  have w441061 := C.w687790 hloc
  rw [w027300] at w441061 ⊢
  intro T hT w894881
  exact w441061 T hT (w894881.trans (C.w324051))

theorem w247897 (C : w526329 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [TopologicalSpace.NoetherianSpace ↥C.w345594.v333875]
    [Nonempty ↥C.w794843] :
    w217395 C.w794843 < w217395 C.w345594.v333875 := by
  have : AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := C.w961802
  have : AlgebraicGeometry.QuasiCompact (C.proj ≫ p) := C.w998695
  have w441061 : w378854 (Scheme.Hom.ker C.w345594.w065798.subschemeι) := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact C.w838738
  exact w462732 (C.proj ≫ p)
    C.w345594.w065798.subschemeι w441061

end w526329

end w947660

end
