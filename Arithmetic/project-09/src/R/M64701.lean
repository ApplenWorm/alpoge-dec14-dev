import Mathlib
import R.M94334
import R.M98547
import R.M78301
import R.M83154
import R.M87596
import R.M04974
import R.M19847
import R.M37177
import R.M20159
import R.M31313
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {w453090 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType w453090]

structure w367756 (S : w534533 k Y w864074) (S' : w534533 k' Y' w453090) where
  w664440 : S'.w210473 ⟶ S.w210473
  w581895 : AlgebraicGeometry.Flat w664440
  w099340 : Y' ⟶ Y
  w925206 : IsPullback w099340 S'.emb S.emb w664440
  reindex : ℕ → ℕ
  w679184 : ∀ j : ℕ, j ≤ S'.v725453 → (S'.v538031 j ⟶ S.v538031 (reindex j))
  w035633 : ∀ j : ℕ, j < S'.v725453 → reindex j < S.v725453
  w605512 : ∀ j : ℕ, j < S'.v725453 → reindex j < reindex (j + 1)
  w076408 : reindex S'.v725453 = S.v725453
  w097497 : ∀ (j : ℕ) (hj : j ≤ S'.v725453),
    IsPullback (w679184 j hj) (S'.w481659.w011900 j)
      (S.w481659.w011900 (reindex j)) w664440
  w881278 : ∀ (j : ℕ) (hj : j ≤ S'.v725453) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.v725453 → reindex j' ≠ m) →
    IsPullback (w679184 j hj ≫ S.w481659.v105279 hi) (S'.w481659.w011900 j)
      (S.w481659.w011900 i) w664440
  w309828 : ∀ (j : ℕ) (hj : j < S'.v725453) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (w679184 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.w481659.v105279 hσ)
      (S'.w034668 j) (S.w034668 (reindex j)) (w679184 j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.v725453),
    S'.w558126 j = (S.w558126 (reindex j)).comap (w679184 j (Nat.le_of_lt hj))
  w373990 : ∀ i, i < S.v725453 → (∀ j, j < S'.v725453 → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.v538031 i) (p : P ⟶ S'.w210473),
      IsPullback q p (S.w481659.w011900 i) w664440 → (S.w558126 i).comap q = ⊤

namespace w367756

variable {S : w534533 k Y w864074} {S' : w534533 k' Y' w453090}

instance w206770 (F : w367756 S S') :
    AlgebraicGeometry.Flat F.w664440 := F.w581895

private theorem w434096
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem w213310 (F : w367756 S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.v725453) :
    F.reindex i < F.reindex j :=
  w434096 (σ := F.reindex) (N := S'.v725453)
    F.w605512 j hj i hij

theorem w187265 (F : w367756 S S') {j : ℕ} (hj : j ≤ S'.v725453) :
    F.reindex j ≤ S.v725453 := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.w076408
  · exact le_of_lt (F.w035633 j h)

theorem w755527 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    AlgebraicGeometry.Flat (F.w679184 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.w097497 j hj).flip F.w581895

theorem w713252 (F : w367756 S S') [AlgebraicGeometry.Smooth F.w664440]
    (j : ℕ) (hj : j ≤ S'.v725453) :
    AlgebraicGeometry.Smooth (F.w679184 j hj) := by
  have hsq : IsPullback (F.w679184 j hj) (S'.w481659.w011900 j)
      (S.w481659.w011900 (F.reindex j)) F.w664440 := F.w097497 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem w937593 (F : w367756 S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.v725453) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.w213310 h0 (le_of_lt hj))
  omega

theorem w107766 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.v725453) :
    F.reindex j' ≠ m := by
  intro w214820
  rcases Nat.lt_or_ge j' (j + 1) with hlt | w112245
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.w213310 h (le_of_lt hj))
      · have w610183 : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst w610183
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le w112245 with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.w213310 h (le_of_lt hj'))
    omega

private theorem w651023 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.v725453 → F.reindex j' ≠ m) →
      (S.w673570 i).comap (F.w679184 j hj ≫ S.w481659.v105279 hi)
        = (S.w673570 (F.reindex j)).comap (F.w679184 j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have w278394 : i = F.reindex j := by omega
      subst w278394
      rw [S.w481659.w711817 hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum w585681
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.v725453 := F.w187265 hj
      have hiS : i + 1 ≤ S.v725453 := le_trans hi1 hlen
      have := S.w842751 (i + 1) hiS
      have w213212 := ih (i + 1) hi1 (by omega)
        (fun m hm w304552 j' hj' => w585681 m (by omega) w304552 j' hj')
      have w127870 : S.w481659.v105279 hi1 ≫ S.w034668 i = S.w481659.v105279 hi := by
        have h := S.w481659.w579160 (Nat.le_succ i) hi1
        rw [← S.w481659.w576399] at h
        exact h
      have htop : (S.w558126 i).comap (F.w679184 j hj ≫ S.w481659.v105279 hi) = ⊤ :=
        F.w373990 i (by omega) (fun j' hj' => w585681 i le_rfl (by omega) j' hj')
          (S'.v538031 j) (F.w679184 j hj ≫ S.w481659.v105279 hi)
          (S'.w481659.w011900 j) (F.w881278 j hj i hi w585681)
      have hg : ((S.w558126 i).comap (S.w034668 i)).comap
          (F.w679184 j hj ≫ S.w481659.v105279 hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, w127870]
        exact htop
      have hst := w709069 (S.w034668 i)
        (S.w558126 i) (S.w673570 i) (F.w679184 j hj ≫ S.w481659.v105279 hi1) hg
      rw [← w213212, S.w557306 i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        w127870]

theorem w145286 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    S'.w673570 j = (S.w673570 (F.reindex j)).comap (F.w679184 j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have w585681 : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.v725453 → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.w937593 m hm j' hj'
      have w036682 := w651023 F 0 hj (F.reindex 0) 0 h0 (by omega) w585681
      have w378092 : IsPullback (F.w679184 0 hj ≫ S.w481659.v105279 h0)
          (S'.w481659.w011900 0) (S.w481659.w011900 0) F.w664440 :=
        F.w881278 0 hj 0 h0 w585681
      have hcomm : S'.w481659.isoZero.inv ≫ (F.w679184 0 hj ≫ S.w481659.v105279 h0)
          = F.w664440 ≫ S.w481659.isoZero.inv := by
        have h1 := w378092.w
        rw [S.w481659.w019596, S'.w481659.w019596] at h1
        have h2 : (S'.w481659.isoZero.inv ≫ (F.w679184 0 hj ≫ S.w481659.v105279 h0)) ≫
            S.w481659.isoZero.hom
            = (F.w664440 ≫ S.w481659.isoZero.inv) ≫ S.w481659.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.w481659.isoZero.hom).mp h2
      have hD : IsPullback F.w664440 S'.w481659.isoZero.inv S.w481659.isoZero.inv
          (F.w679184 0 hj ≫ S.w481659.v105279 h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.w099340 (S'.emb ≫ S'.w481659.isoZero.inv)
          (S.emb ≫ S.w481659.isoZero.inv) (F.w679184 0 hj ≫ S.w481659.v105279 h0) :=
        F.w925206.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.w481659.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.w481659.isoZero.inv) :=
        w836150 hC
      have : AlgebraicGeometry.Flat (F.w679184 0 hj ≫ S.w481659.v105279 h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) w378092.flip inferInstance
      rw [← w036682, S'.w714133, S.w714133]
      exact w900051 hC
  | succ n ih =>
      intro hj
      have hn : n < S'.v725453 := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.v725453 := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.w605512 n hn
      have hlen : F.reindex (n + 1) ≤ S.v725453 := F.w187265 hj
      have w213212 := ih hnle
      have w221870 : S'.w558126 n
          = (S.w558126 (F.reindex n)).comap (F.w679184 n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.w679184 n hnle) := F.w755527 n hnle
      have := S.w842751 (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.w842751 (n + 1) hj
      have hst := w711354
        (S.w034668 (F.reindex n)) (F.w679184 n hnle) (S'.w034668 n)
        (F.w679184 (n + 1) hj ≫ S.w481659.v105279 hσ)
        (F.w309828 n hn hσ) (S.w558126 (F.reindex n))
        (S.w673570 (F.reindex n))
        (S.w481659.w836267 (F.reindex n) (F.w035633 n hn))
      have w921398 : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.v725453 → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.w107766 n hn m (by omega) h2 j' hj'
      have w036682 := w651023 F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) w921398
      rw [← w036682, S.w557306 (F.reindex n), hst, ← w213212, ← w221870]
      exact S'.w557306 n

private theorem w895297
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem w718432
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have w441061 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq w441061.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq w441061
  exact w895297 g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem w724714
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (w513829 : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst w513829
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := w718432 (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem w808644 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    ∃ g : S'.w917469 j ⟶ S.w917469 (F.reindex j),
      g ≫ S.w440371 (F.reindex j) = S'.w440371 j ≫ F.w679184 j hj ∧
        IsPullback g (S'.w440371 j) (S.w440371 (F.reindex j)) (F.w679184 j hj) := by
  have w513829 : S'.w673570 j
      = Scheme.Hom.ker (pullback.fst (F.w679184 j hj)
          (S.w673570 (F.reindex j)).subschemeι) := F.w145286 j hj
  exact w724714 (F.w679184 j hj)
    (S.w673570 (F.reindex j)) (S'.w673570 j) w513829

def w012863 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    S'.w917469 j ⟶ S.w917469 (F.reindex j) :=
  (F.w808644 j hj).choose

theorem w369690 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    F.w012863 j hj ≫ S.w440371 (F.reindex j) = S'.w440371 j ≫ F.w679184 j hj :=
  (F.w808644 j hj).choose_spec.1

theorem w698086 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    IsPullback (F.w012863 j hj) (S'.w440371 j) (S.w440371 (F.reindex j))
      (F.w679184 j hj) :=
  (F.w808644 j hj).choose_spec.2

theorem w921367 (F : w367756 S S') (j : ℕ) (hj : j ≤ S'.v725453) :
    AlgebraicGeometry.Flat (F.w012863 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.w698086 j hj).flip (F.w755527 j hj)

theorem w509966 (F : w367756 S S') [AlgebraicGeometry.Smooth F.w664440]
    (j : ℕ) (hj : j ≤ S'.v725453) :
    AlgebraicGeometry.Smooth (F.w012863 j hj) := by
  have : AlgebraicGeometry.Smooth (F.w679184 j hj) := F.w713252 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.w698086 j hj).flip inferInstance

end w367756

def w152626 (S : w534533 k Y w864074) (S' : w534533 k' Y' w453090)
    (f : S'.w210473 ⟶ S.w210473) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : w543961 f S'.w481659 S.w481659) :
    w367756 S S' where
  w664440 := f
  w581895 := inferInstance
  w099340 := b
  w925206 := hb
  reindex := (w543961.w289363 f hpb).choose
  w679184 := (w543961.w289363 f hpb).choose_spec.choose
  w035633 := (w543961.w289363 f hpb).choose_spec.choose_spec.1
  w605512 := (w543961.w289363 f hpb).choose_spec.choose_spec.2.1
  w076408 := (w543961.w289363 f hpb).choose_spec.choose_spec.2.2.1
  w097497 := (w543961.w289363 f hpb).choose_spec.choose_spec.2.2.2.1
  w881278 := (w543961.w289363 f hpb).choose_spec.choose_spec.2.2.2.2.1
  w309828 :=
    (w543961.w289363 f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (w543961.w289363 f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  w373990 :=
    (w543961.w289363 f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end w947660

end
