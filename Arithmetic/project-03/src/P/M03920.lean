import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

namespace w314513

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : w864268 k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev v482225 (𝒩 : w611878 A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev v892529 (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def v926054 (X : Over (Spec (.of R))) : Over.mk ((v892529 k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : w611878 A R)

def v749107 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ v482225 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.w630204) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma v849161 {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.w630204 = v.left ≫ 𝒩.w630204) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma w309249 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : v749107 𝒩 P = v749107 𝒩 Q) : P = Q :=
  v849161 𝒩 (congrArg CommaMorphism.left h)

def w341874 {X : Over (Spec (.of R))} (h : X ⟶ v482225 𝒩) : v892529 k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma w053667 {X : Over (Spec (.of R))} (h : X ⟶ v482225 𝒩) :
    (w341874 𝒩 h).left ≫ 𝒩.w630204 = pullback.fst _ _ ≫ h.left := by
  simp [w341874]

lemma w113864 {X : Over (Spec (.of R))} (h : X ⟶ v482225 𝒩) : v749107 𝒩 (w341874 𝒩 h) = v926054 X ≫ h := by
  ext; simp [v749107, v926054]

variable {𝒩}

lemma v584265 (hN : 𝒩.w119823) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ v482225 𝒩}
    (h : v926054 (k := k) X ≫ f = v926054 X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (w341874 𝒩 f).left (Over.w (w341874 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (w053667 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (w053667 𝒩 f).symm⟩]

lemma w473982 (hN : 𝒩.w119823) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ v482225 𝒩}
    (h : w341874 𝒩 f = w341874 𝒩 g) : f = g :=
  v584265 hN (by rw [← w113864, ← w113864, h])

lemma w714782 (hN : 𝒩.w119823) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : v892529 k X ⟶ A.toOver) : ∃ f : X ⟶ v482225 𝒩, w341874 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, v849161 𝒩 (by rw [w053667]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : w864268 k}

instance w797664 {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance w042380 {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance w041034 (𝒩 : w611878 A R) : Smooth (v482225 𝒩).hom := 𝒩.smooth

variable {𝒩 : w611878 A R}

lemma w637367 (hB : w118625) [law : GrpObj (v482225 𝒩)] (hL : w408901 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    v749107 𝒩 (P * Q) = v749107 𝒩 P * v749107 𝒩 Q ∧ v749107 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = v749107 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma w006868 (hB : w118625) [law : GrpObj (v482225 𝒩)] (hL : w408901 𝒩 law) :
    v926054 (k := k) (v482225 𝒩 ⊗ v482225 𝒩) ≫ μ = v749107 𝒩 (w341874 𝒩 (fst _ _) * w341874 𝒩 (snd _ _)) := by
  rw [(w637367 hB hL _ _).1, w113864, w113864, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma w556583 (hN : 𝒩.w119823) (hB : w118625) (l₁ l₂ : GrpObj (v482225 𝒩))
    (h₁ : w408901 𝒩 l₁) (h₂ : w408901 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply v584265 (k := k) hN
  rw [w006868 (law := l₁) hB h₁, w006868 (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : w864268 k}
  {𝒩 : w611878 A R}

def v888293 {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : v892529 k X ⟶ v892529 k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma w795863 {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ v482225 𝒩) :
    w341874 𝒩 (h ≫ f) = v888293 h ≫ w341874 𝒩 f :=
  v849161 𝒩 (by
    simp only [v888293, Over.comp_left, Over.homMk_left, Category.assoc, w053667]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.w119823) (X : Over (Spec (.of R))) [Smooth X.hom] (u : v892529 k X ⟶ A.toOver) :
    X ⟶ v482225 𝒩 :=
  (w714782 hN u).choose

lemma w216495 (hN : 𝒩.w119823) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : v892529 k X ⟶ A.toOver) : w341874 𝒩 (ext' hN X u) = u :=
  (w714782 hN u).choose_spec

def w396624 (hN : 𝒩.w119823) : 𝟙_ _ ⟶ v482225 𝒩 := ext' hN _ 1

def w924081 (hN : 𝒩.w119823) : v482225 𝒩 ⊗ v482225 𝒩 ⟶ v482225 𝒩 :=
  ext' hN _ (w341874 𝒩 (fst _ _) * w341874 𝒩 (snd _ _))

def w252600 (hN : 𝒩.w119823) : v482225 𝒩 ⟶ v482225 𝒩 := ext' hN _ (w341874 𝒩 (𝟙 _))⁻¹

lemma w923044 (hN : 𝒩.w119823) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    w341874 𝒩 (h ≫ w396624 hN) = 1 := by
  rw [w795863, w396624, w216495, MonObj.comp_one]

lemma w053698 (hN : 𝒩.w119823) {X : Over (Spec (.of R))} (h : X ⟶ v482225 𝒩 ⊗ v482225 𝒩) :
    w341874 𝒩 (h ≫ w924081 hN) = w341874 𝒩 (h ≫ fst _ _) * w341874 𝒩 (h ≫ snd _ _) := by
  rw [w795863, w924081, w216495, MonObj.comp_mul, ← w795863, ← w795863]

lemma w949156 (hN : 𝒩.w119823) {X : Over (Spec (.of R))} (h : X ⟶ v482225 𝒩) :
    w341874 𝒩 (h ≫ w252600 hN) = (w341874 𝒩 h)⁻¹ := by
  rw [w795863, w252600, w216495, GrpObj.comp_inv, ← w795863, Category.comp_id]

abbrev v008408 (hN : 𝒩.w119823) : GrpObj (v482225 𝒩) where
  one := w396624 hN
  mul := w924081 hN
  inv := w252600 hN
  one_mul := w473982 hN (by
    rw [w053698, whiskerRight_fst, whiskerRight_snd, w923044, _root_.one_mul, leftUnitor_hom])
  mul_one := w473982 hN (by
    rw [w053698, whiskerLeft_fst, whiskerLeft_snd, w923044, _root_.mul_one, rightUnitor_hom])
  mul_assoc := w473982 hN (by
    rw [w053698, whiskerRight_fst, whiskerRight_snd, w053698, ← Category.assoc, w053698,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      w053698, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := w473982 hN (by
    rw [w053698, lift_fst, lift_snd, w923044, ← Category.id_comp (w252600 hN), w949156,
      inv_mul_cancel])
  right_inv := w473982 hN (by
    rw [w053698, lift_fst, lift_snd, w923044, ← Category.id_comp (w252600 hN), w949156,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : w864268 k}
  {𝒩 : w611878 A R}

def v879687 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ v892529 k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma w882121 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ v482225 𝒩) : v749107 𝒩 (v879687 L ≫ w341874 𝒩 f) = L ≫ f := by
  ext
  simp only [v749107, v879687, Over.comp_left, Over.homMk_left, Category.assoc, w053667]
  rw [pullback.lift_fst_assoc]

lemma w812539 (hN : 𝒩.w119823) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := v008408 hN; v749107 𝒩 (P * Q) = v749107 𝒩 P * v749107 𝒩 Q := by
  let := v008408 hN
  have hP : v879687 (lift (v749107 𝒩 P) (v749107 𝒩 Q)) ≫ w341874 𝒩 (fst _ _) = P :=
    w309249 𝒩 (by rw [w882121, lift_fst])
  have hQ : v879687 (lift (v749107 𝒩 P) (v749107 𝒩 Q)) ≫ w341874 𝒩 (snd _ _) = Q :=
    w309249 𝒩 (by rw [w882121, lift_snd])
  have e : v749107 𝒩 P * v749107 𝒩 Q = v749107 𝒩 (v879687 (lift (v749107 𝒩 P) (v749107 𝒩 Q)) ≫ w341874 𝒩 (w924081 hN)) :=
    (w882121 _ (w924081 hN)).symm
  rw [e, w924081, w216495, MonObj.comp_mul, hP, hQ]

lemma w468589 (hN : 𝒩.w119823) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := v008408 hN; v749107 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := v008408 hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ v482225 𝒩) = v749107 𝒩 (v879687 (toUnit _) ≫ w341874 𝒩 (w396624 hN)) :=
    (w882121 _ (w396624 hN)).symm
  rw [e, w396624, w216495, MonObj.comp_one]

variable (𝒩) in
def w425015 [GrpObj (v482225 𝒩)] : A.toOver ⟶ (v288993 (algebraMap R k) (Grp.mk (v482225 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma w972631 (hB : w118625) (hN : 𝒩.w119823) : w408901 𝒩 (v008408 hN) := by
  let := v008408 hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (v288993 (algebraMap R k) (Grp.mk (v482225 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ v482225 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ w425015 𝒩) = v749107 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (v482225 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [w425015, v749107, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have w933276 : η ≫ w425015 𝒩 = η[(v288993 (algebraMap R k) (Grp.mk (v482225 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (w468589 hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have w121695 : μ ≫ w425015 𝒩 =
      (w425015 𝒩 ⊗ₘ w425015 𝒩) ≫ μ[(v288993 (algebraMap R k) (Grp.mk (v482225 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact w812539 hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := v288993 (algebraMap R k) (Grp.mk (v482225 𝒩)))
    (w425015 𝒩) w933276 w121695, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end w314513

theorem w008170 : w421869 := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨w314513.v008408 hN, w314513.w972631 hB hN,
    fun l hl => w314513.w556583 hN hB l _ hl (w314513.w972631 hB hN)⟩

end w439130.w611278.w732448
