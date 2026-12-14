import Mathlib
import R.M92452
import R.M26590
import R.M90830
import R.M29553
import R.M55916
import R.M95754
import R.M29073
import R.M21671
import R.M18840
import R.M99909
import R.M80962

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

structure w070234 (k : Type u) [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData)
    (H₁ H₂ : P.IdealSheafData) (pt : P) where
  W : Scheme.{u}
  f₁ : W ⟶ P
  f₂ : W ⟶ P
  w : W
  [w949835 : IsAffine W]
  [w579716 : Etale f₁]
  [w327139 : Etale f₂]
  [w762904 : LocallyOfFiniteType (f₁ ≫ p)]
  w880486 : f₁.base w = pt
  w804362 : f₂.base w = pt
  w676487 : A.comap f₁ = A.comap f₂
  w840059 : H₁.comap f₁ = H₂.comap f₂
  w864142 : ∀ J ∈ N, J.comap f₁ = J.comap f₂
  comp_p : f₁ ≫ p = f₂ ≫ p
  w995004 :
    (@w054139 k _ _ W (f₁ ≫ p) w762904 (A.comap f₁) μ).subschemeι ≫ f₁ =
      (@w054139 k _ _ W (f₁ ≫ p) w762904 (A.comap f₁) μ).subschemeι ≫ f₂

private theorem w535814 {R S : Type*} [CommRing R] [CommRing S]
    (σ : R →+* S) (τ : S →+* R) (w850144 : τ.comp σ = RingHom.id R)
    {A B : Ideal R} (w428092 : Ideal.map σ A = Ideal.map σ B) : A = B := by
  have h2 := congrArg (Ideal.map τ) w428092
  rwa [Ideal.map_map, Ideal.map_map, w850144, Ideal.map_id, Ideal.map_id] at h2

theorem w716105 {X : Scheme.{u}} {ι : Type u} (Y : ι → Scheme.{u})
    (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
    (hcov : (⋃ i, Set.range ⇑(f i).base) = Set.univ)
    (I J : X.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by
  have key : ∀ x : X, w787969 I x = w787969 J x := by
    intro x
    have hx : x ∈ (⋃ i, Set.range ⇑(f i).base) := by
      rw [hcov]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy⟩ := Set.mem_range.mp hi
    subst hy
    have hiso : IsIso ((f i).stalkMap y) := inferInstance
    have hinv : (inv ((f i).stalkMap y)).hom.comp ((f i).stalkMap y).hom
        = RingHom.id (X.presheaf.stalk ((f i).base y)) := by
      rw [← CommRingCat.hom_comp, IsIso.hom_inv_id, CommRingCat.hom_id]
    have w428092 : Ideal.map ((f i).stalkMap y).hom (w787969 I ((f i).base y))
        = Ideal.map ((f i).stalkMap y).hom (w787969 J ((f i).base y)) := by
      rw [← w653483 (f i) I y, ← w653483 (f i) J y, h i]
    exact w535814 _ _ hinv w428092
  refine le_antisymm ?_ ?_
  · exact (w199821 I J).mpr fun x => le_of_eq (key x)
  · exact (w199821 J I).mpr fun x => le_of_eq (key x).symm

private theorem w985444 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    I.comap f = Scheme.Hom.ker (Limits.pullback.fst f I.subschemeι) := rfl

open CategoryTheory.Limits in
private theorem w119718 {ι : Type u} (X : ι → Scheme.{u}) :
    (⋃ i, Set.range ⇑(Sigma.ι X i).base) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk X).surjective x
  have hx' : (Sigma.ι X i).base y = x := by simpa using hx
  exact Set.mem_iUnion.mpr ⟨i, ⟨y, hx'⟩⟩

private theorem w617417 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p q : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (hpq : p = q) (r : ℕ)
    (I J : X.IdealSheafData) (hIJ : I = J) :
    w636749 k p r I = w636749 k q r J := by
  subst hpq
  subst hIJ
  rfl

private theorem w193326 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hcov : ∀ x : ↥X, ∃ i, x ∈ U i) {Q : Scheme.{u}} (a b : X ⟶ Q)
    (hab : ∀ i, (U i).ι ≫ a = (U i).ι ≫ b) : a = b := by
  have hc : ∀ x : ↥X, ∃ i, ∃ y : ↥((U i).toScheme), ((U i).ι).base y = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  exact Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers ι (fun i => (U i).toScheme) (fun i => (U i).ι) hc) a b
    (fun i => hab i)

open CategoryTheory.Limits in
private theorem w853052 {ι : Type u} (w696482 : ι → Scheme.{u})
    {Q : Scheme.{u}} (M : (∐ w696482).IdealSheafData) (a b : (∐ w696482) ⟶ Q)
    (h : ∀ i, (M.comap (Sigma.ι w696482 i)).subschemeι ≫ Sigma.ι w696482 i ≫ a
            = (M.comap (Sigma.ι w696482 i)).subschemeι ≫ Sigma.ι w696482 i ≫ b) :
    M.subschemeι ≫ a = M.subschemeι ≫ b := by
  refine w193326
    (fun i => M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange) ?_ _ _ ?_
  · intro x
    have hx : M.subschemeι.base x ∈ (⋃ i, Set.range ⇑(Sigma.ι w696482 i).base) := by
      rw [w119718]
      trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi⟩
  · intro i
    have hrange : Set.range ⇑((M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).ι
          ≫ M.subschemeι).base ⊆ Set.range ⇑(Sigma.ι w696482 i).base := by
      rintro y ⟨z, rfl⟩
      exact z.2
    obtain ⟨α, hα⟩ : ∃ α : (M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).toScheme ⟶ w696482 i,
        α ≫ Sigma.ι w696482 i
          = (M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).ι ≫ M.subschemeι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ hrange⟩
    obtain ⟨β, hβ⟩ : ∃ β : (M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).toScheme
          ⟶ pullback (Sigma.ι w696482 i) M.subschemeι,
        β ≫ pullback.fst (Sigma.ι w696482 i) M.subschemeι = α :=
      ⟨pullback.lift α ((M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).ι) hα,
        pullback.lift_fst _ _ _⟩
    have w441061 : Scheme.Hom.ker ((M.comap (Sigma.ι w696482 i)).subschemeι)
        ≤ Scheme.Hom.ker (pullback.fst (Sigma.ι w696482 i) M.subschemeι) := by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact le_of_eq (w985444 (Sigma.ι w696482 i) M)
    obtain ⟨u, hu⟩ : ∃ u : pullback (Sigma.ι w696482 i) M.subschemeι
          ⟶ (M.comap (Sigma.ι w696482 i)).subscheme,
        u ≫ (M.comap (Sigma.ι w696482 i)).subschemeι
          = pullback.fst (Sigma.ι w696482 i) M.subschemeι :=
      ⟨IsClosedImmersion.lift _ _ w441061, IsClosedImmersion.lift_fac _ _ w441061⟩
    have w267534 : (M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).ι ≫ M.subschemeι
        = (β ≫ u) ≫ ((M.comap (Sigma.ι w696482 i)).subschemeι ≫ Sigma.ι w696482 i) := by
      simp only [Category.assoc]
      rw [← Category.assoc u, hu, ← Category.assoc, hβ, hα]
    have e1 : ((M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).ι ≫ M.subschemeι) ≫ a
        = ((M.subschemeι ⁻¹ᵁ (Sigma.ι w696482 i).opensRange).ι ≫ M.subschemeι) ≫ b := by
      rw [w267534]
      simp only [Category.assoc]
      rw [h i]
    simpa only [Category.assoc] using e1

open CategoryTheory.Limits in
private theorem w323673 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ) (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    {ι : Type u} [Finite ι] (w715738 : ι → ↥P)
    (c : ∀ i, w070234 k p A μ N H₁ H₂ (w715738 i))
    (hcov : w185976 A μ ⊆ ⋃ i, (Set.range ⇑(c i).f₁.base ∩ Set.range ⇑(c i).f₂.base)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (w974165 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      w185976 A μ ⊆ Set.range ⇑g₁.base ∧
      w185976 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@w054139 k _ _ V (g₁ ≫ p) w974165 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@w054139 k _ _ V (g₁ ≫ p) w974165 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have w799750 : ∀ i, IsAffine (c i).W := fun i => (c i).w949835
  have w427583 : ∀ i, Etale (c i).f₁ := fun i => (c i).w579716
  have w136280 : ∀ i, Etale (c i).f₂ := fun i => (c i).w327139
  have w417083 : ∀ i, LocallyOfFiniteType ((c i).f₁ ≫ p) := fun i => (c i).w762904
  have w642795 : ∀ i, IsOpenImmersion (Sigma.ι (fun j => (c j).W) i) := fun i => inferInstance
  have w440107 : IsAffine (∐ fun i => (c i).W) := inferInstance
  have he₁ : Etale (Sigma.desc fun i => (c i).f₁) :=
    w427068 (fun i => (c i).f₁) fun i => (c i).w579716
  have he₂ : Etale (Sigma.desc fun i => (c i).f₂) :=
    w427068 (fun i => (c i).f₂) fun i => (c i).w327139
  have w974165 : LocallyOfFiniteType ((Sigma.desc fun i => (c i).f₁) ≫ p) := inferInstance
  have w499112 : CompactSpace ↥(∐ fun i => (c i).W) := inferInstance
  have hss : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have hqc : QuasiCompact ((Sigma.desc fun i => (c i).f₁) ≫ p) := by
    apply AlgebraicGeometry.w375541
  refine ⟨∐ (fun i => (c i).W), Sigma.desc (fun i => (c i).f₁), Sigma.desc (fun i => (c i).f₂),
    he₁, he₂, hqc, w974165, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    simp only [← Category.assoc, Sigma.ι_desc]
    exact (c i).comp_p
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.1
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₁).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hy)
    obtain ⟨w, hw⟩ := hi.2
    refine ⟨(Sigma.ι (fun j => (c j).W) i).base w, ?_⟩
    show (Sigma.ι (fun j => (c j).W) i ≫ Sigma.desc fun j => (c j).f₂).base w = y
    rw [Sigma.ι_desc]
    exact hw
  · refine w716105 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (w119718 _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).w676487
  · refine w716105 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (w119718 _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).w840059
  · refine List.map_congr_left fun J w513829 => ?_
    refine w716105 (fun i => (c i).W)
      (fun i => Sigma.ι (fun j => (c j).W) i) (w119718 _) _ _ fun i => ?_
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).w864142 J w513829
  · have w406952 : ∀ i, (@w054139 k _ _ (∐ fun j => (c j).W)
          ((Sigma.desc fun j => (c j).f₁) ≫ p) w974165
          (A.comap (Sigma.desc fun j => (c j).f₁)) μ).comap (Sigma.ι (fun j => (c j).W) i)
        = @w054139 k _ _ (c i).W ((c i).f₁ ≫ p) (w417083 i) (A.comap (c i).f₁) μ := by
      intro i
      rw [w716219, w716219,
        ← w042610 k ((Sigma.desc fun j => (c j).f₁) ≫ p)
          (Sigma.ι (fun j => (c j).W) i) (μ - 1) (A.comap (Sigma.desc fun j => (c j).f₁))]
      refine w617417 k _ _ ?_ (μ - 1) _ _ ?_
      · rw [← Category.assoc, Sigma.ι_desc]
      · rw [← Scheme.IdealSheafData.comap_comp, Sigma.ι_desc]
    refine w853052 _ _ _ _ fun i => ?_
    rw [w406952 i, Sigma.ι_desc, Sigma.ι_desc]
    exact (c i).w995004

theorem w606735 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (A : P.IdealSheafData) (μ : ℕ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (hloc : ∀ pt ∈ w185976 A μ, Nonempty (w070234 k p A μ N H₁ H₂ pt)) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (w974165 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      w185976 A μ ⊆ Set.range ⇑g₁.base ∧
      w185976 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@w054139 k _ _ V (g₁ ≫ p) w974165 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@w054139 k _ _ V (g₁ ≫ p) w974165 (A.comap g₁) μ).subschemeι ≫ g₂ := by
  classical
  have hsub : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have w319633 : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have w860387 : CompactSpace ↥P := by
    constructor
    have h := (‹QuasiCompact p›).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    rwa [Set.preimage_univ] at h
  have hcomp : IsCompact (w185976 A μ) := (w016028 k p A μ).isCompact
  have c : ∀ x : ↥(w185976 A μ), w070234 k p A μ N H₁ H₂ x.1 :=
    fun x => Classical.choice (hloc x.1 x.2)
  have hopen : ∀ x : ↥(w185976 A μ),
      IsOpen (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro x
    have := (c x).w579716
    have := (c x).w327139
    exact (c x).f₁.isOpenMap.isOpen_range.inter (c x).f₂.isOpenMap.isOpen_range
  have w804401 : w185976 A μ ⊆ ⋃ x : ↥(w185976 A μ),
      (Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).w880486⟩,
      ⟨(c ⟨y, hy⟩).w, (c ⟨y, hy⟩).w804362⟩⟩⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover
    (fun x : ↥(w185976 A μ) => Set.range ⇑(c x).f₁.base ∩ Set.range ⇑(c x).f₂.base)
    hopen w804401
  refine w323673 p A μ N H₁ H₂
    (fun i : {x : ↥(w185976 A μ) // x ∈ T} => (i.1 : ↥P)) (fun i => c i.1) ?_
  intro y hy
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨w254762, hmem⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨x, w254762⟩, hmem⟩

end w947660
