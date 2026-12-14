import Mathlib
import R.M92452
import R.M09175
import R.M25534
import R.M98547
import R.M18867
import R.M64701
import R.M86477
import R.M98253
import R.M04576
import R.M86067
import R.M84508
import R.M64189
import R.M19847
import R.M20159
import R.M05136
import R.M31313
import R.M95276
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

namespace w367756

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {w453090 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType w453090]
  {S : w534533 k Y w864074} {S' : w534533 k' Y' w453090}

private theorem w146215 {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem w060957 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.w679184 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.w481659.v105279 hσ =
      S'.w034668 j ≫ F.w679184 j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.w605512 j hj
  have key : S.w481659.v105279 hσ' ≫ S.w034668 (F.reindex j) = S.w481659.v105279 hσ := by
    rw [show S.w034668 (F.reindex j) = S.w481659.v105279 (Nat.le_succ (F.reindex j)) from
        S.w481659.w576399 _, S.w481659.w579160]
  have hw := (F.w309828 j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem w742078 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.w012863 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.w346166 hσ =
      S'.w630109 j ≫ F.w012863 j (le_of_lt hj) := by
  have : Mono (S.w440371 (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.w440371 (F.reindex j))]
  have e1 : (F.w012863 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.w346166 hσ) ≫
        S.w440371 (F.reindex j)
      = S'.w440371 (j + 1) ≫ (S'.w034668 j ≫ F.w679184 j (le_of_lt hj)) := by
    rw [Category.assoc, S.w956922, ← Category.assoc, F.w369690,
      Category.assoc, F.w060957 j hj hσ]
  have e2 : (S'.w630109 j ≫ F.w012863 j (le_of_lt hj)) ≫ S.w440371 (F.reindex j)
      = S'.w440371 (j + 1) ≫ (S'.w034668 j ≫ F.w679184 j (le_of_lt hj)) := by
    rw [Category.assoc, F.w369690, ← Category.assoc, S'.w744473, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem w767351 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.v725453) :
    (coprod.inr : S'.w150375 j ⟶ S'.w755321 j) ≫ F.w361944 j hj =
      F.w890011 j hj ≫
        (coprod.inr : S.w150375 (F.reindex j) ⟶ S.w755321 (F.reindex j)) := by
  simp [w367756.w361944]

private theorem w425974 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.v735209 j ≫ F.w361944 j (le_of_lt hj) =
      F.w361944 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.w021518 hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.w917469 (j + 1) ⟶ S'.w755321 (j + 1)) ≫
          (S'.v735209 j ≫ F.w361944 j (le_of_lt hj))
        = S'.w630109 j ≫ F.w012863 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.w711537, Category.assoc, F.w575846]
    have e2 : (coprod.inl : S'.w917469 (j + 1) ⟶ S'.w755321 (j + 1)) ≫
          (F.w361944 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.w021518 hσ)
        = S'.w630109 j ≫ F.w012863 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.w575846, Category.assoc, S.w178304,
        ← Category.assoc, F.w742078 j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.w322912 (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.w369097 (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.w369097 j (le_of_lt hj) s hlt
      have h2 := S.w304156 (F.w487469 hlt (le_of_lt hj)) hσ
      have h3 := S.w463744 hσ
      have w911673 := S'.w894464 j (F.w361944 j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.w832621 s j hlt]
      simp only [Category.assoc]
      rw [w911673, h4, h3]
    · subst heq
      have h1 := F.w369097 (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.w866113 hσ (le_refl (F.reindex s))
          (F.w605512 s hj), S.w791984]
      rw [S'.w833599 s]
      simp only [Category.id_comp]
      rw [S'.w032925 s (F.w361944 s (le_of_lt hj)),
        F.w575846, F.w837808 s hj coprod.inl]

private theorem w954071 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.v725453) :
    S'.w421159 i = (S.w421159 (F.reindex i)).comap (F.w361944 i hi.le) := by
  apply w947660.w419059
  · have l1 : (S'.w421159 i).comap
        (coprod.inl : S'.w917469 i ⟶ S'.w755321 i) = S'.w531818 i := by
      rw [S'.w580292, w947660.w568833,
        Scheme.IdealSheafData.ker_subschemeι]
    have w079641 : (S.w421159 (F.reindex i)).comap
        (coprod.inl : S.w917469 (F.reindex i) ⟶ S.w755321 (F.reindex i))
        = S.w531818 (F.reindex i) := by
      rw [S.w580292, w947660.w568833,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.w575846,
      Scheme.IdealSheafData.comap_comp, w079641, ← F.w401874 i hi]
  · have r1 : (S'.w421159 i).comap
        (coprod.inr : S'.w150375 i ⟶ S'.w755321 i) = ⊤ := by
      rw [S'.w580292]
      exact w947660.w177595 _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.w767351,
      Scheme.IdealSheafData.comap_comp, S.w580292,
      w947660.w177595]
    simp

private theorem w359957 (F : w367756 S S') (h : S.w336351) (i : ℕ)
    (hi : i < S.v725453) (w585681 : ∀ j, j < S'.v725453 → F.reindex j ≠ i) :
    ((S.w344573 h).center i).comap (pullback.snd F.w099340 ((S.w344573 h).w011900 i)) = ⊤ := by
  rw [w947660.w534533.w298130]
  apply w947660.w764008
  intro x hx
  rw [S.w580292] at hx
  have hmem : (pullback.snd F.w099340 ((S.w344573 h).w011900 i)) x ∈
      closure (Set.range
        (⇑((S.w531818 i).subschemeι ≫
          (coprod.inl : S.w917469 i ⟶ S.w755321 i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.w531818 i).subschemeι ≫ (coprod.inl : S.w917469 i ⟶ S.w755321 i)))
      ⊆ (⇑(coprod.inl : S.w917469 i ⟶ S.w755321 i)) ''
        (↑(S.w531818 i).support : Set (S.w917469 i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.w531818 i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.w917469 i ⟶ S.w755321 i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.w917469 i ⟶ S.w755321 i)
  have w167183 : IsClosed (↑(S.w531818 i).support : Set (S.w917469 i)) :=
    (S.w531818 i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.w917469 i ⟶ S.w755321 i)) ''
      (↑(S.w531818 i).support : Set (S.w917469 i))) :=
    hce.isClosedMap _ w167183
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have w158765 : (S.w440371 i) a ∈ (↑(S.w558126 i).support : Set (S.v538031 i)) :=
    S.w400109 i ha
  set b := (pullback.fst F.w099340 ((S.w344573 h).w011900 i)) x with hb
  have w500537 := w146215 (pullback.condition (f := F.w099340)
    (g := (S.w344573 h).w011900 i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at w500537
  have w598901 : ((S.w344573 h).w011900 i) ((coprod.inl : S.w917469 i ⟶ S.w755321 i) a)
      = (S.w606796 i) a :=
    w146215 (w947660.w209150 S h i) a
  have w246726 := w146215 F.w925206.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at w246726
  have hae := w146215 (S.w310671 i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have w119278 : F.w664440 (S'.emb b) = (S.w481659.w011900 i) ((S.w440371 i) a) := by
    rw [← w246726, ← hae, ← w598901, hax, ← w500537]
  obtain ⟨z, w922698, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.w440371 i) a) w119278
  have hcs := F.w373990 i hi (fun j hj => w585681 j hj)
    (pullback F.w664440 (S.w481659.w011900 i))
    (pullback.snd F.w664440 (S.w481659.w011900 i))
    (pullback.fst F.w664440 (S.w481659.w011900 i))
    ((IsPullback.of_hasPullback F.w664440 (S.w481659.w011900 i)).flip)
  have w333658 : (pullback.snd F.w664440 (S.w481659.w011900 i)) z ∈
      (S.w558126 i).support := by
    rw [hz2]; exact w158765
  have hz : z ∈ ((S.w558126 i).comap
      (pullback.snd F.w664440 (S.w481659.w011900 i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact w333658
  rw [hcs] at hz
  simp at hz
  exact hz

private def w662747 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.w336351) (h' : S'.w336351)
    (i : ℕ) (hi : i ≤ (S'.w344573 h').length) :
    (S'.w344573 h').v482225 i ≅ pullback F.w099340 ((S.w344573 h).w011900 (F.reindex i)) :=
  ((F.w410723 h h' i
    (by rwa [w947660.w534533.w689804] at hi)).flip).isoPullback

private theorem w461285 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.w336351) (h' : S'.w336351)
    (i : ℕ) (hi : i ≤ (S'.w344573 h').length) :
    (F.w662747 h h' i hi).hom ≫ pullback.fst F.w099340 ((S.w344573 h).w011900 (F.reindex i))
      = (S'.w344573 h').w011900 i :=
  IsPullback.isoPullback_hom_fst _

private theorem w562078 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.w336351) (h' : S'.w336351)
    (i : ℕ) (hi : i ≤ (S'.w344573 h').length) :
    (F.w662747 h h' i hi).hom ≫ pullback.snd F.w099340 ((S.w344573 h).w011900 (F.reindex i))
      = F.w361944 i (by rwa [w947660.w534533.w689804] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem w385275 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.w336351) (h' : S'.w336351) :
    w097340 F.w099340 (S'.w344573 h') (S.w344573 h) := by
  refine ⟨F.reindex, fun i hi => F.w662747 h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [w947660.w534533.w689804] at hi ⊢
    exact F.w035633 i hi
  · intro i j hj hij
    rw [w947660.w534533.w689804] at hj
    exact F.w213310 hij hj
  · rw [w947660.w534533.w689804, w947660.w534533.w689804]
    exact F.w076408
  · intro i hi hns
    have hi' : i < S.v725453 := by rwa [w947660.w534533.w689804] at hi
    have w585681 : ∀ j, j < S'.v725453 → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [w947660.w534533.w689804], he⟩
    rintro ⟨x, hx⟩
    rw [F.w359957 h i hi' w585681] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.w461285 h h' i hi
  · intro i hi hr
    have hi' : i < S'.v725453 := by rwa [w947660.w534533.w689804] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.w461285, Category.assoc,
        w129261.w238499, F.w461285,
        w129261.w576399, w129261.w258410]
    · rw [Category.assoc, F.w562078, Category.assoc,
        w129261.w823853, ← Category.assoc, F.w562078,
        w947660.w542214, w947660.w643684]
      exact F.w425974 i hi' hr
  · intro i hi
    have hi' : i < S'.v725453 := by rwa [w947660.w534533.w689804] at hi
    rw [F.w562078, w947660.w534533.w298130, w947660.w534533.w298130]
    exact F.w954071 i hi'

theorem w170922 (F : w367756 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.w336351) (h' : S'.w336351) :
    w543961 F.w099340 (S'.w124268 h') (S.w124268 h) :=
  (F.w385275 h h').w460277

end w367756

end w947660

end
