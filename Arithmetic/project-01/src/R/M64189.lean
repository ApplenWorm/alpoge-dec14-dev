import Mathlib
import R.M92452
import R.M94334
import R.M30114
import R.M98547
import R.M84508
import R.M19847
import R.M95276
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace w947660

def w097340 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : w129261 X')
    (s : w129261 X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.v482225 i ≅ pullback φ (s.w011900 (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.w011900 i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.w011900 (r i)) = s'.w011900 i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.w058096 i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.v890150 φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.w011900 (r i))))

private theorem w353667 {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro w713276
    by_contra hx
    refine w713276 (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem w153926 {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have w513829 : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [w513829, hc, Scheme.IdealSheafData.comap_top]

private theorem w438104 {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem w098548 {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem w560455 {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem w317229 {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def w004278 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem w569963 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    w004278 φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem w534780 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    w004278 φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def w748613 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := w004278 φ f g θ hθ
  inv := w004278 φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, w569963, w569963, Category.id_comp]
    · rw [Category.assoc, w534780, ← Category.assoc, w534780, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, w569963, w569963, Category.id_comp]
    · rw [Category.assoc, w534780, ← Category.assoc, w534780, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem w861316 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (w748613 φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  w569963 φ f g θ hθ

private theorem w565534 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (w748613 φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  w534780 φ f g θ hθ

private theorem w024782 {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ w748613 φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, w861316]
  · rw [Iso.trans_hom, Category.assoc, w565534]

private theorem w526168 {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have w036682 : (J.comap (pullback.snd φ g)).comap (w748613 φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, w565534, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← w036682, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← w036682]
    exact w153926 (w748613 φ f g θ hθ) _ h

private theorem w671013 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : w129261 X)
    (i : ℕ) :
    ((s.center (s.w728054 i)).comap (pullback.snd φ (s.w011900 (s.w728054 i))) ≠ ⊤) ↔
      ((s.w284677.center i).comap (pullback.snd φ (s.w284677.w011900 i)) ≠ ⊤) :=
  w526168 φ (s.w011900 (s.w728054 i)) (s.w284677.w011900 i) (Iso.refl _)
    ((Category.id_comp (s.w284677.w011900 i)).trans (s.w967018 i))
    (s.center (s.w728054 i)) (s.w284677.center i) (Scheme.IdealSheafData.comap_id _)

private theorem w266683 {X : Scheme.{u}} (s : w129261 X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.v482225 hab)).hom ≫ s.w011900 b = s.w011900 a := by
  subst hab
  simp

private theorem w551902 {X : Scheme.{u}} (s : w129261 X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.v482225 hab)).hom = s.center a := by
  subst hab
  simp

private theorem w249122 {X : Scheme.{u}} (s : w129261 X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.v105279 hpq ≫ (eqToIso (congrArg s.v482225 hp)).hom
      = (eqToIso (congrArg s.v482225 hq)).hom ≫ s.v105279 hpq' := by
  subst hp
  subst hq
  simp

private theorem w922867 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : w129261 X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.w011900 b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.w011900 a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem w854432 {X X' : Scheme.{u}} (s : w129261 X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.v890150 φ h = 𝟙 (pullback φ (s.w011900 i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.v705613, Category.id_comp]
  · rw [s.v605790, s.w711817, Category.comp_id, Category.id_comp]

private theorem w167624 {X X' : Scheme.{u}} (s : w129261 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.v890150 φ hbc ≫ s.v890150 φ hab = s.v890150 φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.v705613, s.v705613, s.v705613]
  · rw [Category.assoc, s.v605790, ← Category.assoc, s.v605790, Category.assoc,
      s.w579160, s.v605790]

private theorem w303093 {X X' : Scheme.{u}} (s : w129261 X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.w011900 a) ⟶ W) :
    s.v890150 φ hbc ≫ s.v890150 φ hab ≫ k
      = s.v890150 φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, w167624]

private theorem w640012 {X X' : Scheme.{u}} (s : w129261 X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.v482225 i ⟶ W) :
    s.v890150 φ h ≫ pullback.snd φ (s.w011900 i) ≫ k
      = pullback.snd φ (s.w011900 i') ≫ s.v105279 h ≫ k := by
  rw [← Category.assoc, s.v605790, Category.assoc]

namespace w097340

theorem w460277 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : w129261 X'}
    {s : w129261 X} (h : w097340 φ s' s) :
    w543961 φ s'.w284677 s.w284677 := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.w935166 → s'.w728054 j ≤ s'.length := fun j hj =>
    s'.w048164 hj
  have w095506 : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have w127870 : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.w011900 (r i)) ⟶ W),
      s'.v105279 hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.v890150 φ (w095506 i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.w711817, Category.id_comp, w854432, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have w930122 : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have w358995 : r m ≤ r (m + 1) := w095506 m (m + 1) (Nat.le_succ m) hi
      have w424931 : s'.w058096 m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.v890150 φ w358995 := w911673 m w930122 w358995
      have w554030 : s'.v105279 (hm.trans (Nat.le_succ m)) = s'.w058096 m ≫ s'.v105279 hm := by
        rw [s'.w576399]
        exact (s'.w579160 hm (Nat.le_succ m)).symm
      rw [w554030, Category.assoc, ih hm' k, ← Category.assoc, w424931, Category.assoc,
        w303093]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.w935166 → s.w728054 k = r (s'.w728054 j) := by
    intro j
    rcases lt_trichotomy j s'.w935166 with hj | hj | hj
    · have ha : s'.w728054 j < s'.length := s'.w530093 hj
      have hc : s'.center (s'.w728054 j) ≠ ⊤ := s'.w060257 hj
      have w009678 : s.center (r (s'.w728054 j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.w728054 j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, w053627⟩ := s.w280504 (h1 _ ha) w009678
      exact ⟨k, fun _ => w053627⟩
    · refine ⟨s.w935166, fun _ => ?_⟩
      rw [s.w273661, hj, s'.w273661, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.w935166),
      (eqToIso (congrArg s.v482225 (hμ j hj).symm)).hom ≫ s.w284677.w011900 (μ j)
        = s.w011900 (r (s'.w728054 j)) := by
    intro j hj
    exact w438104 ((eqToIso (congrArg s.v482225 (hμ j hj).symm)).hom)
      (s.w967018 (μ j)) (w266683 s (hμ j hj).symm)
  have w169809 : ∀ (j : ℕ) (hj : j ≤ s'.w935166),
      ∃ v : s'.w284677.v482225 j ≅ pullback φ (s.w284677.w011900 (μ j)),
        v.hom ≫ pullback.fst φ (s.w284677.w011900 (μ j))
            = (e (s'.w728054 j) (hle j hj)).hom ≫
                pullback.fst φ (s.w011900 (r (s'.w728054 j))) ∧
        v.hom ≫ pullback.snd φ (s.w284677.w011900 (μ j))
            = (e (s'.w728054 j) (hle j hj)).hom ≫
                pullback.snd φ (s.w011900 (r (s'.w728054 j))) ≫
                  (eqToIso (congrArg s.v482225 (hμ j hj).symm)).hom := by
    intro j hj
    exact w024782 φ (s.w011900 (r (s'.w728054 j))) (s.w284677.w011900 (μ j))
      (e (s'.w728054 j) (hle j hj)) (eqToIso (congrArg s.v482225 (hμ j hj).symm)) (hθ j hj)
  choose E w319882 w256539 using w169809
  have w757278 : ∀ (j : ℕ) (hj : j ≤ s'.w935166),
      (E j hj).hom ≫ pullback.fst φ (s.w284677.w011900 (μ j)) = s'.w284677.w011900 j := by
    intro j hj
    exact ((w319882 j hj).trans (h5 (s'.w728054 j) (hle j hj))).trans
      (s'.w967018 j).symm
  unfold w543961
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.w728054 (μ j) < s.w728054 s.w935166 := by
      rw [hh, s.w273661]
      exact h1 (s'.w728054 j) (s'.w530093 hj)
    exact s.w318040.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.w935166 := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.w728054 (μ j) < s.w728054 (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.w728054 j) (s'.w728054 k) (hle k hk) (s'.w318040 hjk)
    exact s.w318040.lt_iff_lt.mp hlt
  · have hh : s.w728054 (μ s'.w935166) = s.w728054 s.w935166 := by
      rw [hμ s'.w935166 le_rfl, s'.w273661, h3, s.w273661]
    exact s.w318040.injective hh
  · intro i hi
    have hi' : i < s.w935166 := hi
    have w935669 : s.w728054 i < s.length := s.w530093 hi'
    constructor
    · intro hx
      have w713276 : (s.center (s.w728054 i)).comap
          (pullback.snd φ (s.w011900 (s.w728054 i))) ≠ ⊤ :=
        (w671013 φ s i).mpr ((w353667 _).mpr hx)
      obtain ⟨w271445, hj0, w645533⟩ : ∃ j < s'.length, r j = s.w728054 i := by
        by_contra hcon
        exact h4 (s.w728054 i) w935669 hcon ((w353667 _).mp w713276)
      have hK : (s.center (r w271445)).comap (pullback.snd φ (s.w011900 (r w271445))) ≠ ⊤ :=
        w922867 φ s w645533 w713276
      have w362383 : s'.center w271445 ≠ ⊤ := by
        rw [h7 w271445 hj0, Scheme.IdealSheafData.comap_comp]
        exact w153926 (e w271445 (le_of_lt hj0)) _ hK
      obtain ⟨k, w578897, w053627⟩ := s'.w280504 hj0 w362383
      refine ⟨k, w578897, ?_⟩
      apply s.w318040.injective
      rw [hμ k (le_of_lt w578897), w053627]
      exact w645533
    · rintro ⟨j, hj, rfl⟩
      refine (w353667 _).mp ((w671013 φ s (μ j)).mp ?_)
      refine w922867 φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.w060257 hj ?_
      rw [h7 (s'.w728054 j) (s'.w530093 hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => w757278 i hi
  · intro j hj hr
    have hj1 : j ≤ s'.w935166 := le_of_lt hj
    have hj2 : j + 1 ≤ s'.w935166 := hj
    have w577376 : s'.w728054 (j + 1) ≤ s'.length := hle (j + 1) hj2
    have w424931 : s'.w728054 j ≤ s'.w728054 (j + 1) := le_of_lt (s'.w045674 j)
    have w227885 : r (s'.w728054 j) ≤ r (s'.w728054 (j + 1)) :=
      w095506 (s'.w728054 j) (s'.w728054 (j + 1)) w424931 w577376
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.w284677.w058096 j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.w284677.w011900 (μ j)) = s'.w284677.w011900 (j + 1) := by
        rw [Category.assoc, w757278 j hj1]
        exact (s'.w284677.w877406 j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.w284677.v890150 φ hr)
          ≫ pullback.fst φ (s.w284677.w011900 (μ j)) = s'.w284677.w011900 (j + 1) := by
        rw [Category.assoc, w129261.v705613, w757278 (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.w284677.w058096 j) (E j hj1).hom
            (pullback.snd φ (s.w284677.w011900 (μ j)))).trans
          (((whisker_eq (s'.w284677.w058096 j) (w256539 j hj1)).trans
              (eq_whisker (s'.w402886 j) _)).trans
            ((w127870 (s'.w728054 j) (s'.w728054 (j + 1)) w424931 w577376 _).trans
              ((whisker_eq _ (w640012 s φ w227885 _)).trans
                (whisker_eq _ (whisker_eq _
                  (w249122 s (hμ j hj1).symm (hμ (j + 1) hj2).symm w227885
                    (s.w568717 hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.w284677.v890150 φ hr)
            (pullback.snd φ (s.w284677.w011900 (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (w129261.v605790 s.w284677 φ hr)).trans
            ((w098548 (w256539 (j + 1) hj2) (s.w284677.v105279 hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.w511506 hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.w935166 := le_of_lt hj
    have haj : s'.w728054 j < s'.length := s'.w530093 hj
    refine Eq.trans ?_ (w560455 (w256539 j hj1) (s.center (s.w728054 (μ j)))).symm
    have hA := (w551902 s (hμ j hj1).symm).symm
    have hB := w317229 (pullback.snd φ (s.w011900 (r (s'.w728054 j)))) hA
    have hC := w317229 (e (s'.w728054 j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.w728054 j))).comap
          ((e (s'.w728054 j) (hle j hj1)).hom ≫
            pullback.snd φ (s.w011900 (r (s'.w728054 j))))
        = ((s.center (r (s'.w728054 j))).comap
            (pullback.snd φ (s.w011900 (r (s'.w728054 j))))).comap
              (e (s'.w728054 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have w238992 : (s.center (s.w728054 (μ j))).comap
          ((e (s'.w728054 j) (hle j hj1)).hom ≫
            pullback.snd φ (s.w011900 (r (s'.w728054 j))) ≫
              (eqToIso (congrArg s.v482225 (hμ j hj1).symm)).hom)
        = ((s.center (s.w728054 (μ j))).comap
            (pullback.snd φ (s.w011900 (r (s'.w728054 j))) ≫
              (eqToIso (congrArg s.v482225 (hμ j hj1).symm)).hom)).comap
                (e (s'.w728054 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have w392273 : ((s.center (s.w728054 (μ j))).comap
          (pullback.snd φ (s.w011900 (r (s'.w728054 j))) ≫
            (eqToIso (congrArg s.v482225 (hμ j hj1).symm)).hom)).comap
              (e (s'.w728054 j) (hle j hj1)).hom
        = (((s.center (s.w728054 (μ j))).comap
            (eqToIso (congrArg s.v482225 (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.w011900 (r (s'.w728054 j))))).comap
                (e (s'.w728054 j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.w728054 j) haj).trans hD).trans hC).trans (w238992.trans w392273).symm

end w097340

namespace w543961

theorem w628263 {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : w129261 X'}
    {s : w129261 X} (h : w543961 φ s' s) :
    w097340 φ s' s := by
  unfold w543961 at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, w911673, h7⟩ := h
  unfold w097340
  refine ⟨r, e, h1, h2, h3, ?_, h5, w911673, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end w543961

end w947660
