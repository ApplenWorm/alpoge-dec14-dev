import Mathlib
import R.M25534
import R.M61719
import R.M66304
import R.M28711
import R.M97060
import R.M09307
import R.M29553
import R.M91027
import R.M20857
import R.M40691
import R.M10244
import R.M51575
import R.M14553
import R.M28606
import R.M88987
import R.M07460
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w027093

variable (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)

def w189907 (U₀ : (s.tow129261.v482225 0).Opens) :
    (t : ℕ) → (s.tow129261.v482225 t).Opens
  | 0 => U₀
  | t + 1 => s.tow129261.w058096 t ⁻¹ᵁ w189907 U₀ t

@[simp]
theorem w699333 (U₀ : (s.tow129261.v482225 0).Opens) :
    w189907 T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem w649799 (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    w189907 T j hj I₀ E₀ s U₀ (t + 1) =
      s.tow129261.w058096 t ⁻¹ᵁ w189907 T j hj I₀ E₀ s U₀ t := rfl

def w603241 (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    (↑(w189907 T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(w189907 T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.tow129261.w058096 t ∣_ w189907 T j hj I₀ E₀ s U₀ t

theorem w805000 (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    w603241 T j hj I₀ E₀ s U₀ t ≫ (w189907 T j hj I₀ E₀ s U₀ t).ι =
      (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.tow129261.w058096 t :=
  AlgebraicGeometry.morphismRestrict_ι (s.tow129261.w058096 t)
    (w189907 T j hj I₀ E₀ s U₀ t)

theorem w948111 (U₀ : (s.tow129261.v482225 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0)))) (t : ℕ) :
    IsClosed ((w189907 T j hj I₀ E₀ s U₀ t : Set ↥(s.tow129261.v482225 t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((w189907 T j hj I₀ E₀ s U₀ n : Set ↥(s.tow129261.v482225 n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.tow129261.w058096 n ⁻¹ᵁ
              (⟨(w189907 T j hj I₀ E₀ s U₀ n : Set ↥(s.tow129261.v482225 n))ᶜ, hV⟩ :
                (s.tow129261.v482225 n).Opens)) : (s.tow129261.v482225 (n + 1)).Opens) :
            Set ↥(s.tow129261.v482225 (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have w825371 : IsOpen ((w189907 T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.tow129261.v482225 (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp w825371

theorem w474378 (U₀ : (s.tow129261.v482225 0).Opens)
    (hV : (w053637 T j hj I₀ E₀).v225906) (t : ℕ) (ht : t ≤ s.tow129261.length) :
    AlgebraicGeometry.Smooth ((w189907 T j hj I₀ E₀ s U₀ t).ι ≫ s.w468724 t) := by
  have : AlgebraicGeometry.Smooth (s.w468724 t) :=
    w570236.w440928 w653086 hV s t ht
  infer_instance

theorem w482925 (U₀ : (s.tow129261.v482225 0).Opens)
    (_hV : (w053637 T j hj I₀ E₀).v225906) (t : ℕ) (ht : t < s.tow129261.length) :
    (((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      w185976 ((s.ideal t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (w189907 T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.tow129261.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (w189907 T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.tow129261.center t).support : Set ↥(s.tow129261.v482225 t)) := hy1
  have hc : (w189907 T j hj I₀ E₀ s U₀ t).ι.base y ∈ w185976 (s.ideal t) T.mult :=
    s.w425098 t ht hy2
  have w472461 : (T.mult : ℕ∞) ≤
      w900427 (s.ideal t) ((w189907 T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (w995370 _ _ _).1 hc
  refine (w995370 _ _ _).2 ?_
  rw [w602465]
  exact w472461

theorem w281771 (U₀ : (s.tow129261.v482225 0).Opens)
    (hV : (w053637 T j hj I₀ E₀).v225906) (t : ℕ) (ht : t < s.tow129261.length) :
    w537593 ((w189907 T j hj I₀ E₀ s U₀ t).ι ≫ s.w468724 t)
      ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (w189907 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.w468724 t) :=
    w570236.w440928 w653086 hV s t (le_of_lt ht)
  have w459613 : w537593 (s.w468724 t) (s.tow129261.center t) (s.boundary t) := by
    rw [w570236.w636240]
    exact s.w164846 t ht
  exact w462677 (s.w468724 t) (w189907 T j hj I₀ E₀ s U₀ t).ι
    (s.tow129261.center t) (s.boundary t) w459613

theorem w347850 (U₀ : (s.tow129261.v482225 0).Opens)
    (hV : (w053637 T j hj I₀ E₀).v225906) (t : ℕ) (ht : t < s.tow129261.length) :
    List.map (fun D => D.comap (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (w138317 (w603241 T j hj I₀ E₀ s U₀ t)
            ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (w189907 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [w642662 (w603241 T j hj I₀ E₀ s U₀ t)
            ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 (t + 1)) :=
    w570236.w052950 w653086 hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.tow129261.v482225 (t + 1)) := inferInstance
  have hex : (w642662 (s.tow129261.w058096 t) (s.tow129261.center t)).comap
        (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι =
      w642662 (w603241 T j hj I₀ E₀ s U₀ t)
        ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι) :=
    w040769 (s.tow129261.w058096 t) (s.tow129261.center t)
      (w189907 T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.tow129261.v482225 t).IdealSheafData,
      (w138317 (s.tow129261.w058096 t) (s.tow129261.center t) D).comap
          (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι =
        w138317 (w603241 T j hj I₀ E₀ s U₀ t)
          ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (w189907 T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    w216377 (s.tow129261.w058096 t) (s.tow129261.center t) D
      (w189907 T j hj I₀ E₀ s U₀ t)
  rw [s.w014886 t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section w133915

variable (hres : w818840.{u}) (hno : w662383.{u})

def w478324 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    (↑(w189907 T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (w663906 hres hno T j hj I₀ E₀ s hpr).obj t :=
  (w189907 T j hj I₀ E₀ s U₀ t).ι ≫ w217601 hres hno T j hj I₀ E₀ s hpr t

theorem w474858 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    w478324 T j hj I₀ E₀ s hres hno hpr U₀ t =
      (w189907 T j hj I₀ E₀ s U₀ t).ι ≫ w217601 hres hno T j hj I₀ E₀ s hpr t := rfl

theorem w781446 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (w189907 T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.w933296 (w189907 T j hj I₀ E₀ s U₀ t)
      (w948111 T j hj I₀ E₀ s U₀ hU t)
  have w246726 : AlgebraicGeometry.IsClosedImmersion (w217601 hres hno T j hj I₀ E₀ s hpr t) :=
    w125138 hres hno T j hj I₀ E₀ s hpr t
  rw [w474858]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι w246726

theorem w043404 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).map t =
      w603241 T j hj I₀ E₀ s U₀ t ≫ w478324 T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := w169098 hres hno T j hj I₀ E₀ s hpr t
  have h2 := w805000 T j hj I₀ E₀ s U₀ t
  have e1 : w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).map t =
      (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [w474858]
    exact Category.assoc _ _ _
  have e2 : (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (w663906 hres hno T j hj I₀ E₀ s hpr).map t) =
      (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.tow129261.w058096 t ≫ w217601 hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have w694113 : (w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.tow129261.w058096 t ≫ w217601 hres hno T j hj I₀ E₀ s hpr t) =
      ((w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.tow129261.w058096 t) ≫
        w217601 hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have w033666 : ((w189907 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.tow129261.w058096 t) ≫
        w217601 hres hno T j hj I₀ E₀ s hpr t =
      (w603241 T j hj I₀ E₀ s U₀ t ≫ (w189907 T j hj I₀ E₀ s U₀ t).ι) ≫
        w217601 hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ w217601 hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have w574061 : (w603241 T j hj I₀ E₀ s U₀ t ≫ (w189907 T j hj I₀ E₀ s U₀ t).ι) ≫
        w217601 hres hno T j hj I₀ E₀ s hpr t =
      w603241 T j hj I₀ E₀ s U₀ t ≫ w478324 T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [w474858]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (w694113.trans (w033666.trans w574061)))

theorem w167954 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens) (t : ℕ) :
    w478324 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t =
      (w189907 T j hj I₀ E₀ s U₀ t).ι ≫ s.w468724 t := by
  have h1 : w217601 hres hno T j hj I₀ E₀ s hpr t ≫
      (w663906 hres hno T j hj I₀ E₀ s hpr).proj t =
      s.tow129261.w011900 t ≫ w714788 T j hj I₀ E₀ :=
    w081321 hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.tow129261.w011900 t ≫ w714788 T j hj I₀ E₀) ≫ T.w011900 = s.w468724 t :=
    (Category.assoc (s.tow129261.w011900 t) (w714788 T j hj I₀ E₀) T.w011900).trans
      (w570236.w636240 s t).symm
  have h3 : (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
      (w663906 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.w011900 = s.w468724 t := by
    rw [h1]
    exact h2
  have key : w217601 hres hno T j hj I₀ E₀ s hpr t ≫
      w186301 hres hno T j hj I₀ E₀ s hpr t = s.w468724 t :=
    (Category.assoc (w217601 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).proj t) T.w011900).symm.trans h3
  have e1 : w478324 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        w186301 hres hno T j hj I₀ E₀ s hpr t =
      (w189907 T j hj I₀ E₀ s U₀ t).ι ≫
        (w217601 hres hno T j hj I₀ E₀ s hpr t ≫
          w186301 hres hno T j hj I₀ E₀ s hpr t) := by
    rw [w474858]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (w189907 T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem w611233 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0)))) (t : ℕ)
    (ht : t < s.tow129261.length) :
    Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (w519411.w673309 s).tow389887.length = s.tow129261.length := by
    rw [w519411.w544967, w389887.w196063]
  have w714513 : t < (w519411.w673309 s).tow389887.length := by
    rw [hlen]; exact ht
  have w669565 : t + 1 ≤ (w519411.w673309 s).tow389887.length := w714513
  have : AlgebraicGeometry.IsNoetherian
      ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    w792703 (T.boundary.get ⟨j, hj⟩).subschemeι
      (w519411.w673309 s).tow389887 hres hno hpr (t + 1) w669565
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((w663906 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have w441061 : Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      w138317 ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
        ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (w217601 hres hno T j hj I₀ E₀ s hpr t)) :=
    w149782 (T.boundary.get ⟨j, hj⟩).subschemeι
      (w519411.w673309 s).tow389887 hres hno hpr t w714513
  have h := w334104
      (w217601 hres hno T j hj I₀ E₀ s hpr t)
      (w217601 hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.tow129261.w058096 t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).map t)
      (w169098 hres hno T j hj I₀ E₀ s hpr t)
      ((w663906 hres hno T j hj I₀ E₀ s hpr).center t)
      (w189907 T j hj I₀ E₀ s U₀ t) (w948111 T j hj I₀ E₀ s U₀ hU t) w441061
  rw [w474858, w474858, w649799]
  exact h

private theorem w884001 (U₀ : (s.tow129261.v482225 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0))) :
    ∀ t : ℕ, t ≤ s.tow129261.length →
      (((s.ideal t).support : Set ↥(s.tow129261.v482225 t))) ⊆
        ((w189907 T j hj I₀ E₀ s U₀ t : Set ↥(s.tow129261.v482225 t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.tow129261.length := hn
      have h1 := s.w051137 n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.tow129261.w058096 n).base x ∈
          (((s.ideal n).support : Set ↥(s.tow129261.v482225 n))) := h1 hx
      exact h2 hx1

private theorem w166814 (U₀ : (s.tow129261.v482225 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (t : ℕ) (ht : t < s.tow129261.length) :
    (((s.tow129261.center t).support : Set ↥(s.tow129261.v482225 t))) ⊆
      ((w189907 T j hj I₀ E₀ s U₀ t : Set ↥(s.tow129261.v482225 t))) := by
  intro x hx
  have h1 : x ∈ w185976 (s.ideal t) T.mult := s.w425098 t ht hx
  have h2 : x ∈ w185976 (s.ideal t) 1 :=
    w178857 (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (w344998 _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.tow129261.v482225 t))) := h3
  exact w884001 T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem w310263 {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (w513829 : w896909 ι J = Z) :
    w896909 (ι ≫ emb) J = w896909 emb Z := by
  subst w513829
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem w682433 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (U₀ : (s.tow129261.v482225 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.tow129261.v482225 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.tow129261.v482225 0))) ⊆
      (U₀ : Set ↥(s.tow129261.v482225 0)))
    (t : ℕ) (ht : t < s.tow129261.length) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).center t =
      w896909 (w478324 T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι) := by
  have w005232 : IsClosed ((w189907 T j hj I₀ E₀ s U₀ t : Set ↥(s.tow129261.v482225 t))) :=
    w948111 T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (w189907 T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.w933296 _ w005232
  have hsub : (((s.tow129261.center t).support : Set ↥(s.tow129261.v482225 t))) ⊆
      ((w189907 T j hj I₀ E₀ s U₀ t : Set ↥(s.tow129261.v482225 t))) :=
    w166814 T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : w896909 (w189907 T j hj I₀ E₀ s U₀ t).ι
        ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
      = s.tow129261.center t :=
    w564538 (s.tow129261.center t)
      (w189907 T j hj I₀ E₀ s U₀ t) w005232 hsub
  rw [w800443, w474858]
  exact (w310263 (w189907 T j hj I₀ E₀ s U₀ t).ι
    (w217601 hres hno T j hj I₀ E₀ s hpr t)
    ((s.tow129261.center t).comap (w189907 T j hj I₀ E₀ s U₀ t).ι)
    (s.tow129261.center t) h1).symm

end w133915

end w027093

end w947660

end
