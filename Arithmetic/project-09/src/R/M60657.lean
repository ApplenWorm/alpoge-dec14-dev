import Mathlib
import R.M25534
import R.M98547
import R.M43716
import R.M89764
import R.M29553
import R.M21731
import R.M17658
import R.M12810
import R.M91866
import R.M27196
import R.M10459
import R.M91027
import R.M17238
import R.M01475
import R.M88987
import R.M19847
import R.M69250
import R.M37177
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w252935 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace w534533

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]

def v462320 (S : w534533 k Y w864074) : ∀ (i : ℕ), ↥(S.v538031 i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.w034668 i).base x ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) ∧
        v462320 S i ((S.w034668 i).base x)

@[simp] theorem w279641 (S : w534533 k Y w864074) (x : ↥(S.v538031 0)) : S.v462320 0 x := trivial

@[simp] theorem w937407 (S : w534533 k Y w864074) (i : ℕ) (x : ↥(S.v538031 (i + 1))) :
    S.v462320 (i + 1) x ↔
      ((S.w034668 i).base x ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)) ∧
        S.v462320 i ((S.w034668 i).base x)) :=
  Iff.rfl

private theorem w347576 [AlgebraicGeometry.IsReduced Y]
    (S : w534533 k Y w864074)
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) :
    ∀ (i : ℕ), i ≤ S.v725453 → ∀ C : Set ↥(S.w917469 i),
      C ∈ irreducibleComponents ↥(S.w917469 i) →
      ∀ ξ : ↥(S.w917469 i), IsGenericPoint ξ C →
      S.v462320 i ((S.w440371 i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.w279641 _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.v725453 := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', w018422, hfr⟩ := S.w478564 hN i hi' C hC ξ hξ
    have key : (S.w440371 i).base ((S.w630109 i).base ξ)
        = (S.w034668 i).base ((S.w440371 (i + 1)).base ξ) := by
      have h : (S.w630109 i ≫ S.w440371 i).base ξ
          = (S.w440371 (i + 1) ≫ S.w034668 i).base ξ := by
        rw [S.w744473 i]
      simpa using h
    refine (S.w937407 i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.w425429 i C' hC' hfr _ w018422
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ w018422

theorem w218428 [AlgebraicGeometry.IsReduced Y] (S : w534533 k Y w864074)
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (i : ℕ) (hi : i ≤ S.v725453)
    (C : Set ↥(S.w917469 i)) (hC : C ∈ irreducibleComponents ↥(S.w917469 i))
    (ξ : ↥(S.w917469 i)) (hξ : IsGenericPoint ξ C) :
    S.v462320 i ((S.w440371 i).base ξ) :=
  w347576 S hN i hi C hC ξ hξ

theorem w050457 (S : w534533 k Y w864074) (i : ℕ) (hi : i < S.v725453)
    (U : (S.v538031 (i + 1)).Opens)
    (hU : (U : Set ↥(S.v538031 (i + 1))) ⊆
      ⇑(S.w034668 i).base ⁻¹' ((S.w469396 i : (S.v538031 i).Opens) : Set ↥(S.v538031 i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.w034668 i) := by
  have : CategoryTheory.IsIso (S.w034668 i ∣_ S.w469396 i) :=
    S.w321736 i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.w034668 i ∣_ S.w469396 i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.w034668 i).base).obj (S.w469396 i) := by
    intro x hx
    exact hU hx
  have key : (S.v538031 (i + 1)).homOfLE hle ≫
      ((S.w034668 i ∣_ S.w469396 i) ≫ (S.w469396 i).ι) = U.ι ≫ S.w034668 i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem w132649 (S : w534533 k Y w864074) (i : ℕ)
    (C : Set ↥(S.w917469 (i + 1))) (η : ↥(S.w917469 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.w917469 i)) (w018422 : IsGenericPoint ((S.w630109 i).base η) C')
    (x : ↥(S.v538031 (i + 1))) (hx : x ∈ ⇑(S.w440371 (i + 1)).base '' C) :
    (S.w034668 i).base x ∈ ⇑(S.w440371 i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.w630109 i).base := (S.w630109 i).base.hom.continuous
  have w564544 : closure ({η} : Set ↥(S.w917469 (i + 1))) = C := hη
  have w744764 : closure ({(S.w630109 i).base η} : Set ↥(S.w917469 i)) = C' := w018422
  have hclosed : IsClosed (⇑(S.w630109 i).base ⁻¹' C') := by
    rw [← w744764]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.w630109 i).base ⁻¹' C' := by
    rw [← w564544]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← w744764]
    exact subset_closure rfl
  refine ⟨(S.w630109 i).base c, hsub hc, ?_⟩
  have key : ((S.w630109 i) ≫ (S.w440371 i)).base c
      = ((S.w440371 (i + 1)) ≫ (S.w034668 i)).base c := by
    rw [S.w744473 i]
  simpa using key

private theorem w521508 {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (w423963 : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [w252935 V.ι π (⟨x, hx⟩ : ↥V), w252935 V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := w423963.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem w611982 [AlgebraicGeometry.IsReduced Y]
    (S : w534533 k Y w864074) (i : ℕ) (hi : i < S.v725453)
    (C : Set ↥(S.w917469 (i + 1))) (η : ↥(S.w917469 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.w917469 i)) (w018422 : IsGenericPoint ((S.w630109 i).base η) C')
    (x : ↥(S.v538031 (i + 1)))
    (hx : (S.w034668 i).base x ∉ ((S.w558126 i).support : Set ↥(S.v538031 i)))
    (hmem : (S.w034668 i).base x ∈ ⇑(S.w440371 i).base '' C') :
    x ∈ ⇑(S.w440371 (i + 1)).base '' C := by
  have w919611 : IsGenericPoint ((S.w440371 (i + 1)).base η) (⇑(S.w440371 (i + 1)).base '' C) :=
    w947660.w215152 (S.w654728 (i + 1)) hη
  have w328706 : IsGenericPoint ((S.w440371 i).base ((S.w630109 i).base η))
      (⇑(S.w440371 i).base '' C') :=
    w947660.w215152 (S.w654728 i) w018422
  have w999408 : closure ({(S.w440371 (i + 1)).base η} : Set ↥(S.v538031 (i + 1)))
      = ⇑(S.w440371 (i + 1)).base '' C := w919611
  have w683811 : closure ({(S.w440371 i).base ((S.w630109 i).base η)} : Set ↥(S.v538031 i))
      = ⇑(S.w440371 i).base '' C' := w328706
  have key : (S.w440371 i).base ((S.w630109 i).base η)
      = (S.w034668 i).base ((S.w440371 (i + 1)).base η) := by
    have h : (S.w630109 i ≫ S.w440371 i).base η
        = (S.w440371 (i + 1) ≫ S.w034668 i).base η := by
      rw [S.w744473 i]
    simpa using h
  have w016587 : (S.w034668 i).base x ∈
      closure ({(S.w034668 i).base ((S.w440371 (i + 1)).base η)} : Set ↥(S.v538031 i)) := by
    rw [← key, w683811]
    exact hmem
  have hy₀ : (S.w034668 i).base ((S.w440371 (i + 1)).base η) ∉
      ((S.w558126 i).support : Set ↥(S.v538031 i)) := by
    intro w942640
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr w942640)
      ((S.w558126 i).support).2 w016587)
  obtain ⟨V, w885043⟩ : ∃ V : (S.v538031 (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.w034668 i).base).obj (S.w469396 i) := ⟨_, rfl⟩
  have w069016 : (V : Set ↥(S.v538031 (i + 1))) ⊆
      ⇑(S.w034668 i).base ⁻¹'
        ((S.w469396 i : (S.v538031 i).Opens) : Set ↥(S.v538031 i)) := by
    rw [w885043]
    intro y hy
    exact hy
  have w642795 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.w034668 i) :=
    S.w050457 i hi V w069016
  have hxV : x ∈ V := by
    rw [w885043]
    exact hx
  have hyV : (S.w440371 (i + 1)).base η ∈ V := by
    rw [w885043]
    exact hy₀
  have w137697 := w521508 (S.w034668 i) V
    (V.ι ≫ S.w034668 i).isOpenEmbedding hxV hyV w016587
  rw [← w999408]
  exact w137697

theorem w125198 [AlgebraicGeometry.IsReduced Y]
    (S : w534533 k Y w864074)
    (w865784 : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (i : ℕ) (hi : i < S.v725453)
    (C : Set ↥(S.w917469 (i + 1))) (η : ↥(S.w917469 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.w917469 i)) (w018422 : IsGenericPoint ((S.w630109 i).base η) C')
    (x : ↥(S.v538031 (i + 1)))
    (hx : (S.w034668 i).base x ∉ ((S.w558126 i).support : Set ↥(S.v538031 i))) :
    ((S.w034668 i).base x ∈ ⇑(S.w440371 i).base '' C') ↔ (x ∈ ⇑(S.w440371 (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact w611982 S i hi C η hη C' w018422 x hx hmem
  · intro hxC
    exact w132649 S i C η hη C' w018422 x hxC

end w534533

namespace w315883

theorem w334762 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [w947660.w799235] at hx
  exact hx

def w346371 : w432399.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem w856065 {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem w174054 {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (w856065 h (fun a => (V.2.fromSpec).base a) hg)

theorem w593099 {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    w529250 (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (w783211 _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine w174054 Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem w343019 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have w730649 : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [w730649, ← Ideal.one_eq_top, one_mul]

theorem w412356 {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine w343019 _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  [AlgebraicGeometry.QuasiCompact w864074]

omit [AlgebraicGeometry.QuasiCompact w864074] in
theorem w737462 (D : w716446 k Y w864074) (A : w940945.{u}) :
    ∀ i ≤ (D.w386473 A).v725453,
      AlgebraicGeometry.IsNoetherian ((D.w386473 A).v538031 i) :=
  fun i hi => (D.w386473 A).w842751 i hi

private theorem w613508 (D : w716446 k Y w864074)
    (A : w940945.{u}) :
    ∀ (i : ℕ), i ≤ (D.w386473 A).v725453 →
      ∀ E : ((w625821 k Y w864074 D A).v482225 i).IdealSheafData,
        E ∈ (w625821 k Y w864074 D A).boundary i →
        ∀ x : ↥((D.w386473 A).v538031 i),
          x ∈ (E.support : Set ↥((w625821 k Y w864074 D A).v482225 i)) →
          ¬ (D.w386473 A).v462320 i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx w005232
      rw [(w625821 k Y w864074 D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx w005232
      have hilt : i < (w625821 k Y w864074 D A).length := hi
      rw [(w625821 k Y w864074 D A).w728793 i hilt, List.mem_append] at hE
      have w754823 := ((D.w386473 A).w937407 i x).mp w005232
      rcases hE with hE | hE
      · obtain ⟨E', w745764, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((w625821 k Y w864074 D A).w058096 i)).support :
            Set ↥((w625821 k Y w864074 D A).v482225 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (w947660.w828430
              ((w625821 k Y w864074 D A).w058096 i)
              ((w625821 k Y w864074 D A).center i) E') hx
        have w145499 : ((w625821 k Y w864074 D A).w058096 i).base x ∈
            (E'.support : Set ↥((w625821 k Y w864074 D A).v482225 i)) :=
          w334762 ((w625821 k Y w864074 D A).w058096 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' w745764 _ w145499 w754823.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(w625821 k Y w864074 D A).w354559 i] at hx
        have w145499 : ((w625821 k Y w864074 D A).w058096 i).base x ∈
            (((w625821 k Y w864074 D A).center i).support :
              Set ↥((w625821 k Y w864074 D A).v482225 i)) :=
          w334762 ((w625821 k Y w864074 D A).w058096 i)
            ((w625821 k Y w864074 D A).center i) x hx
        exact w754823.1 w145499

theorem w401859 (D : w716446 k Y w864074) (A : w940945.{u})
    (i : ℕ) (hi : i ≤ (D.w386473 A).v725453)
    (E : ((w625821 k Y w864074 D A).v482225 i).IdealSheafData)
    (hE : E ∈ (w625821 k Y w864074 D A).boundary i)
    (x : ↥((D.w386473 A).v538031 i))
    (hx : x ∈ (E.support : Set ↥((w625821 k Y w864074 D A).v482225 i))) :
    ¬ (D.w386473 A).v462320 i x :=
  w613508 D A i hi E hE x hx

private theorem w349900 {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem w048000 {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := w349900 h2.symm
  rw [h3]
  exact w947660.w375493 (j ≫ e.inv) e.hom

private theorem w824602 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have w062432 : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) w062432
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem w597672 {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact w824602 f

theorem w722117 [AlgebraicGeometry.IsReduced Y]
    (D : w716446 k Y w864074) (A : w940945.{u})
    (w005232 : IsClosed (Set.range ⇑((D.w386473 A).w440371 0).base)) :
    (w625821 k Y w864074 D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.w386473 A).w440371 0).base, w005232⟩ :
          TopologicalSpace.Closeds ↥((D.w386473 A).v538031 0)) := by
  have hB : (D.w386473 A).w673570 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (w625821 k Y w864074 D A).isoZero.inv) :=
    w534533.w714133 (D.w386473 A)
  have hA : (w625821 k Y w864074 D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (w625821 k Y w864074 D A).isoZero.inv) := by
    rw [w165114.w263128, w947660.w129261.w019596]
    exact w048000 D.emb (w625821 k Y w864074 D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.w386473 A).w440371 0).base, w005232⟩ :
      TopologicalSpace.Closeds ↥((D.w386473 A).v538031 0))
      = ((D.w386473 A).w673570 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.w386473 A).w673570 0))
  have w062432 : ((D.w386473 A).w673570 0).radical = (D.w386473 A).w673570 0 :=
    w597672 ((D.w386473 A).w673570 0)
      (D.emb ≫ (w625821 k Y w864074 D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.w386473 A).w440371 0).base, w005232⟩ :
        TopologicalSpace.Closeds ↥((D.w386473 A).v538031 0))
      = (D.w386473 A).w673570 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact w062432
  exact hA.trans (hB.symm.trans key.symm)

def w227624 (D : w716446 k Y w864074) (A : w940945.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.w386473 A).w917469 i),
  ∀ ξ : ↥((D.w386473 A).w917469 i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.w386473 A).w440371 i).base '' C),
    w529250 ((w625821 k Y w864074 D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 A).w440371 i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i)))
        (((D.w386473 A).w440371 i).base ξ) ∧
      w900427 ((w625821 k Y w864074 D A).ideal i)
        (((D.w386473 A).w440371 i).base ξ) = 1

private theorem w796183 {X : Scheme.{u}} (x : ↥X)
    (w291879 : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := w291879.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem w708329 {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem w637793 {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← w252935 e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← w252935 e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem w026169 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u})
    (ξ : ↥((D.w386473 A).w917469 0)) :
    ¬ IsField ↑(((D.w386473 A).v538031 0).presheaf.stalk
      (((D.w386473 A).w440371 0).base ξ)) := by
  intro w291879
  have hB : (D.w386473 A).w673570 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (w625821 k Y w864074 D A).isoZero.inv) :=
    w534533.w714133 (D.w386473 A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (w625821 k Y w864074 D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (w625821 k Y w864074 D A).isoZero.inv) :=
    w048000 D.emb (w625821 k Y w864074 D A).isoZero
  have w431031 : ((D.w386473 A).w440371 0).base ξ ∈
      ((((D.w386473 A).w673570 0).support) : Set ↥((D.w386473 A).v538031 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.w386473 A).w673570 0)]
    exact ⟨ξ, rfl⟩
  have hz : (w625821 k Y w864074 D A).isoZero.hom.base
        (((D.w386473 A).w440371 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.w210473) := by
    refine w334762 (w625821 k Y w864074 D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact w431031
  have w002003 : ∀ y, y ⤳ ((D.w386473 A).w440371 0).base ξ
      → y = ((D.w386473 A).w440371 0).base ξ :=
    fun y hy => w796183 _ w291879 y hy
  have hcomp := w708329
    ((w625821 k Y w864074 D A).isoZero.hom.base (((D.w386473 A).w440371 0).base ξ))
    (w637793 (w625821 k Y w864074 D A).isoZero
      (((D.w386473 A).w440371 0).base ξ) w002003)
  exact D.w607529 _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem w730621 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u}) :
    w227624 D A 0 := by
  classical
  intro C hC ξ hξ w746262
  have : AlgebraicGeometry.IsLocallyNoetherian ((w625821 k Y w864074 D A).v482225 0) :=
    ((D.w386473 A).w842751 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.w386473 A).w917469 0) :=
    (D.w386473 A).w416817 (w737462 D A) 0
      (Nat.zero_le _)
  have w246726 := (D.w386473 A).w654728 0
  have w843856 : IsClosed (Set.range ⇑((D.w386473 A).w440371 0).base) := w246726.isClosed_range
  have w469856 := w722117 D A w843856
  set w839332 : Set ↥((D.w386473 A).v538031 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.w386473 A).w917469 0) \ {C}),
      ⇑((D.w386473 A).w440371 0).base '' C'' with w420561
  have hfin : (irreducibleComponents ↥((D.w386473 A).w917469 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have w914715 : IsClosed w839332 := by
    rw [w420561]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      w246726.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.w386473 A).w440371 0).base ξ ∈ w839332ᶜ := by
    intro hmem
    rw [w420561] at hmem
    obtain ⟨C'', w171334, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, w693874, hz⟩ := hxim
    have w596079 : z = ξ := w246726.injective hz
    subst w596079
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr w693874)
        (isClosed_of_mem_irreducibleComponents C'' w171334.1)
    exact w171334.2 (subset_antisymm (hC.2 w171334.1.1 hsub) hsub)
  have w133056 : (Set.range ⇑((D.w386473 A).w440371 0).base) ∩ w839332ᶜ
      = (⇑((D.w386473 A).w440371 0).base '' C) ∩ w839332ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [w420561]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.w386473 A).w440371 0).base ξ)
      (⇑((D.w386473 A).w440371 0).base '' C) :=
    w947660.w215152 w246726 hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.w386473 A).w440371 0).base))
      (⇑((D.w386473 A).w440371 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ w246726.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨w070255, w751357⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.w386473 A).w440371 0).base ⁻¹' b) :=
        w947660.w459638 w246726.isEmbedding w070255 w751357
      have w535141 : C ⊆ ⇑((D.w386473 A).w440371 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre w535141
      obtain ⟨z, rfl⟩ := w751357 hy
      exact ⟨z, hle hy, rfl⟩
  have w291879 := w026169 D A ξ
  refine ⟨?_, ?_⟩
  · rw [w469856]
    exact w593099 _ _ ⟨w839332ᶜ, w914715.isOpen_compl⟩ _ hxU w133056
  · rw [w469856]
    exact w947660.w966410 _ _ _ hmax hgen w291879

private theorem w726499 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.w386473 A).v725453) (ih : w227624 D A i) :
    w227624 D A (i + 1) := by
  classical
  intro C hC η w647853 w746262
  have hN := w737462 D A
  have hi' : i < (D.w386473 A).v725453 := Nat.lt_of_succ_le hi
  have hilt : i < (w625821 k Y w864074 D A).length := hi'
  obtain ⟨C', w955584, w018422, hfr⟩ :=
    (D.w386473 A).w478564 hN i hi' C hC η w647853
  have w834627 : IsClosed (⇑((D.w386473 A).w440371 i).base '' C') :=
    ((D.w386473 A).w654728 i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' w955584)
  obtain ⟨w535100, w472461⟩ := ih C' w955584 _ w018422 w834627
  obtain ⟨V, hxV, w833412⟩ := (w783211 _ _ _).mp w535100
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.w386473 A).v538031 i).Opens, V' = V := ⟨V, rfl⟩
  have w036682 : ((D.w386473 A).w440371 i).base (((D.w386473 A).w630109 i).base η)
      = ((D.w386473 A).w034668 i).base (((D.w386473 A).w440371 (i + 1)).base η) := by
    have h : ((D.w386473 A).w630109 i ≫ (D.w386473 A).w440371 i).base η
        = ((D.w386473 A).w440371 (i + 1) ≫ (D.w386473 A).w034668 i).base η := by
      rw [(D.w386473 A).w744473 i]
    simpa using h
  have hnot :=
    (D.w386473 A).w425429 i C' w955584 hfr _ w018422
  have w074868 : ((D.w386473 A).w440371 i).base (((D.w386473 A).w630109 i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have w550291 : ((w625821 k Y w864074 D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 A).w440371 i).base '' C', w834627⟩ :
            TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i))).comap V'.ι := by
    rw [hV']; exact w833412
  obtain ⟨U, w119769⟩ : ∃ U : ((D.w386473 A).v538031 (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.w386473 A).w034668 i).base).obj
        (V' ⊓ (D.w386473 A).w469396 i) := ⟨_, rfl⟩
  have w455757 : (U : Set ↥((D.w386473 A).v538031 (i + 1))) ⊆
      ⇑((D.w386473 A).w034668 i).base ⁻¹'
        (((D.w386473 A).w469396 i : ((D.w386473 A).v538031 i).Opens) :
          Set ↥((D.w386473 A).v538031 i)) := by
    rw [w119769]
    intro y hy
    exact hy.2
  have w775804 : ∀ y : ↥U, ((D.w386473 A).w034668 i).base (U.ι.base y) ∉
      (((D.w386473 A).w558126 i).support :
        Set ↥((D.w386473 A).v538031 i)) := by
    intro y
    exact w455757 y.2
  have hxU : ((D.w386473 A).w440371 (i + 1)).base η ∈ U := by
    rw [w119769]
    have h1 : ((D.w386473 A).w034668 i).base
        (((D.w386473 A).w440371 (i + 1)).base η) ∈ V' := by
      rw [← w036682]; exact w074868
    have h2 : ((D.w386473 A).w034668 i).base
        (((D.w386473 A).w440371 (i + 1)).base η)
        ∈ (D.w386473 A).w469396 i := by
      rw [← w036682]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.w386473 A).w034668 i) :=
    w534533.w050457 (D.w386473 A) i hi' U w455757
  have w647923 : ((w625821 k Y w864074 D A).w504989 i).comap U.ι = ⊤ := by
    refine w947660.w754318 _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(w625821 k Y w864074 D A).w354559 i] at hmem
    exact absurd (w334762
      ((w625821 k Y w864074 D A).w058096 i) _ y hmem) (w455757 hy)
  have w513829 : ((w625821 k Y w864074 D A).ideal (i + 1)).comap U.ι
      = ((w625821 k Y w864074 D A).ideal i).comap
          (U.ι ≫ (D.w386473 A).w034668 i) :=
    w412356 _ U _ _ _
      ((w625821 k Y w864074 D A).w723795 i hilt) w647923
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.w386473 A).w034668 i).base).obj V' := by
    rw [w119769]
    intro y hy
    exact hy.1
  have w376816 : ((w625821 k Y w864074 D A).ideal i).comap
        (U.ι ≫ (D.w386473 A).w034668 i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 A).w440371 i).base '' C', w834627⟩ :
            TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i))).comap
          (U.ι ≫ (D.w386473 A).w034668 i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.w849769
      ((D.w386473 A).w034668 i) V' U hle _ _ w550291
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.w386473 A).w440371 i).base '' C', w834627⟩ :
          TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i))).comap
        (U.ι ≫ (D.w386473 A).w034668 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (w947660.w902464 U.ι
            (⟨⇑((D.w386473 A).w440371 (i + 1)).base '' C, w746262⟩ :
              TopologicalSpace.Closeds ↥((D.w386473 A).v538031 (i + 1)))) := by
    refine w947660.w459512
      (U.ι ≫ (D.w386473 A).w034668 i) _ _ ?_
    ext y
    have hcb := w252935 U.ι ((D.w386473 A).w034668 i) y
    have hiff := w534533.w125198
      (D.w386473 A) hN i hi' C η w647853 C' w018422 (U.ι.base y) (w775804 y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.w386473 A).w440371 (i + 1)).base '' C := hy
      have hy2 : ((D.w386473 A).w034668 i).base (U.ι.base y)
          ∈ ⇑((D.w386473 A).w440371 i).base '' C' := hiff.mpr hy1
      have w722886 : (U.ι ≫ (D.w386473 A).w034668 i).base y
          ∈ ⇑((D.w386473 A).w440371 i).base '' C' := by
        rw [hcb]; exact hy2
      exact w722886
    · intro hy
      have hy1 : (U.ι ≫ (D.w386473 A).w034668 i).base y
          ∈ ⇑((D.w386473 A).w440371 i).base '' C' := hy
      have hy2 : ((D.w386473 A).w034668 i).base (U.ι.base y)
          ∈ ⇑((D.w386473 A).w440371 i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(w783211 _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact w513829.trans (w376816.trans (hLHS.trans
      (w947660.w498932 U.ι
        (⟨⇑((D.w386473 A).w440371 (i + 1)).base '' C, w746262⟩ :
          TopologicalSpace.Closeds ↥((D.w386473 A).v538031 (i + 1)))).symm))
  · have e1 := w947660.w602465 U.ι
      ((w625821 k Y w864074 D A).ideal (i + 1))
      (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := w947660.w602465
      (U.ι ≫ (D.w386473 A).w034668 i) ((w625821 k Y w864074 D A).ideal i)
      (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U)
    have w136777 : (U.ι ≫ (D.w386473 A).w034668 i).base
        (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.w386473 A).w440371 i).base (((D.w386473 A).w630109 i).base η) := by
      rw [w252935 U.ι ((D.w386473 A).w034668 i)
        (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U)]
      exact w036682.symm
    calc w947660.w900427 ((w625821 k Y w864074 D A).ideal (i + 1))
          (((D.w386473 A).w440371 (i + 1)).base η)
        = w947660.w900427 (((w625821 k Y w864074 D A).ideal (i + 1)).comap U.ι)
            (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = w947660.w900427 (((w625821 k Y w864074 D A).ideal i).comap
            (U.ι ≫ (D.w386473 A).w034668 i))
            (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U) := by rw [w513829]
      _ = w947660.w900427 ((w625821 k Y w864074 D A).ideal i)
            ((U.ι ≫ (D.w386473 A).w034668 i).base
              (⟨((D.w386473 A).w440371 (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = w947660.w900427 ((w625821 k Y w864074 D A).ideal i)
            (((D.w386473 A).w440371 i).base
              (((D.w386473 A).w630109 i).base η)) := by rw [w136777]
      _ = 1 := w472461

private theorem w208931 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u}) :
    ∀ i : ℕ, i ≤ (D.w386473 A).v725453 → w227624 D A i := by
  intro i
  induction i with
  | zero => intro _; exact w730621 D A
  | succ i ih => intro hi; exact w726499 D A i hi (ih (Nat.le_of_succ_le hi))

theorem w522232 [AlgebraicGeometry.IsReduced Y] (D : w716446 k Y w864074)
    (A : w940945.{u}) (i : ℕ) (hi : i ≤ (D.w386473 A).v725453) :
    w227624 D A i :=
  w208931 D A i hi

theorem w526340 (A : w940945.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
        TopologicalSpace.NoetherianSpace ↥((D.w386473 A).w917469 i) := by
  intro k _ _ Y _ _ w864074 _ _ D i hi
  exact (D.w386473 A).w416817 (w737462 D A) i hi

theorem w357947 (A : w940945.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
        Topology.IsClosedEmbedding ⇑((D.w386473 A).w440371 i).base := by
  intro k _ _ Y _ _ w864074 _ _ D i _
  exact (D.w386473 A).w654728 i

theorem w988729 (A : w940945.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
      ∀ C ∈ irreducibleComponents ↥((D.w386473 A).w917469 i),
      ∀ ξ : ↥((D.w386473 A).w917469 i), IsGenericPoint ξ C →
      ∀ E ∈ (w625821 k Y w864074 D A).boundary i,
        ((D.w386473 A).w440371 i).base ξ ∉
          (E.support : Set ↥((w625821 k Y w864074 D A).v482225 i)) := by
  intro k _ _ Y _ _ w864074 _ _ D i hi C hC ξ hξ E hE hx
  exact w401859 D A i hi E hE _ hx
    (w534533.w218428 (D.w386473 A)
      (w737462 D A) i hi C hC ξ hξ)

theorem w805808 (A : w940945.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
      [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (i : ℕ),
      i ≤ (D.w386473 A).v725453 →
      ∀ C ∈ irreducibleComponents ↥((D.w386473 A).w917469 i),
      ∀ ξ : ↥((D.w386473 A).w917469 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.w386473 A).w440371 i).base '' C),
        w529250 ((w625821 k Y w864074 D A).ideal i)
            (w346371 ((D.w386473 A).v538031 i)
              ⟨⇑((D.w386473 A).w440371 i).base '' C, hC⟩)
            (((D.w386473 A).w440371 i).base ξ) ∧
          w900427 ((w625821 k Y w864074 D A).ideal i)
            (((D.w386473 A).w440371 i).base ξ) = 1 := by
  intro k _ _ Y _ _ w864074 _ _ D i hi C hC ξ hξ w746262
  exact w522232 D A i hi C hC ξ hξ w746262

theorem w926534 (A : w940945.{u}) :
    w545558 w346371 A :=
  { w416817 := w526340 A
    w654728 := w357947 A
    w257514 := w988729 A
    w919757 := w805808 A }

theorem w685776 [AlgebraicGeometry.IsReduced Y]
    (D : w716446 k Y w864074) (A : w940945.{u}) (i : ℕ) (hi : i ≤ (D.w386473 A).v725453)
    (C : Set ↥((D.w386473 A).w917469 i))
    (hC : C ∈ irreducibleComponents ↥((D.w386473 A).w917469 i))
    (E : ((w625821 k Y w864074 D A).v482225 i).IdealSheafData)
    (hE : E ∈ (w625821 k Y w864074 D A).boundary i) :
    ¬ (⇑((D.w386473 A).w440371 i).base '' C ⊆
        (E.support : Set ↥((w625821 k Y w864074 D A).v482225 i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact w988729 A k Y w864074 D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end w315883

end w947660

end
