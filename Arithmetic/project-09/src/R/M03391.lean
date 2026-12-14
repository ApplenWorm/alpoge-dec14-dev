import Mathlib
import R.M29553
import R.M91027
import R.M44920
import R.M37205
import R.M63285
import R.M50169
import R.M28420
import R.M99844
import R.M81764
import R.M44066
import R.M29997
import R.M44529
import R.M37079
import R.M20838
import R.M63390
import R.M04777
import R.M01475
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

section w556219

abbrev w476539 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : w933046.{u} :=
  w414024 T s (w461359 T s) (T.mult * w735689 T s)

theorem w900895 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    ∀ x ∈ w185976 (s.ideal s.length) T.mult,
      w900427 (w679905 T s) x ≤ ((w735689 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := w648899 hG hT s
  intro x hx
  have h := w373815 (w679905 T s) hB
    (w185976 (s.ideal s.length) T.mult) hx
  exact h

theorem w726538 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w383044 T s) :
    ∀ x : ↥(s.obj s.length),
      w900427 (w461359 T s) x ≤ ((T.mult * w735689 T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ w735689 T s := (w120052 T s).mp hcont
  have hT' : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have w472461 := w900895 hG hT s
  intro x
  exact (w843783 hT' hs w472461).2 x

theorem w956789 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w383044 T s) :
    (w476539 T s).v225906 := by
  have h1 : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have w573381 : 1 ≤ w735689 T s := (w120052 T s).mp hcont
  have w472461 : ∀ x ∈ w185976 (s.ideal s.length) T.mult,
      w900427 (w679905 T s) x ≤ ((w735689 T s : ℕ) : ℕ∞) :=
    w900895 hG hT s
  exact (w843783 h1 w573381 w472461).1

theorem w193108 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    w900427 (J.comap (eqToHom h)) x = w900427 J ((eqToHom h).base x) := by
  subst h
  simp

end w556219

section Round

theorem w075112 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (A : w015599.{u}) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w383044 T s) :
    (w519411.w673309
          (w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
            (w732371 hG hT s _ _))).tow389887.w817765
      (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ w735689 T s := (w120052 T s).mp hcont
  have hT' : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have hsplit := w460010 hG hT s
  have w472461 := w900895 hG hT s
  exact w907025 hG hT' hsplit hs w472461
    (w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
      (w732371 hG hT s _ _))

def w861325 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (A : w015599.{u}) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w383044 T s) :
    w519411 (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  w389887.w796055
    (w519411.w673309
        (w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
          (w732371 hG hT s _ _))).tow389887
    (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length)
    (w075112 hG hT A s hcont)

@[simp]
theorem w928383 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (A : w015599.{u}) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w383044 T s) :
    (w861325 hG hT A s hcont).length =
      (w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
        (w732371 hG hT s _ _)).length :=
  rfl

private theorem w768177 {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (w513829 : w185976 (J.comap e.hom) c = ∅) : w185976 J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := w452055 k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, w513829] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem w878978 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w383044 T s) :
    0 < (w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
      (w732371 hG hT s _ _)).length := by
  have w573381 : 1 ≤ w735689 T s := (w120052 T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have w772896 : (w476539 T s).v225906 := w956789 hG hT s hcont
  have w259850 : (w476539 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w461359 T s) (T.mult * w735689 T s)) hdim
  have w371766 : (w476539 T s).w498137 :=
    (w933046.w078772 _).mpr (w726538 hG hT s hcont)
  have w645851 : w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
      (w732371 hG hT s (w461359 T s) (T.mult * w735689 T s)) =
      A (w476539 T s) := rfl
  rw [w645851]
  rcases Nat.eq_zero_or_pos (A (w476539 T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have w387345 : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.w011900) := w772896.smooth
    have hres := (w570236.w643998 (A (w476539 T s))).mp
      (hspec.w127779 (w476539 T s) w772896 w259850 w371766)
    rw [w570236.w433139, h0, w570236.w263128] at hres
    have hempty : w185976 (w461359 T s) (T.mult * w735689 T s) = ∅ :=
      w768177 (s.proj s.length ≫ T.w011900)
        (A (w476539 T s)).isoZero (w461359 T s) (T.mult * w735689 T s) hres
    have w197508 := (w518353 T.base (s.proj s.length ≫ T.w011900)
      (w679905 T s) (s.ideal s.length) hm w573381).mp hempty
    obtain ⟨w488775, w259668⟩ := w648899 hG hT s
    have hlt := w474620 (w679905 T s) w259668
      (w185976 (s.ideal s.length) T.mult) w573381 w197508
    have hpi : w735689 T s =
        w479661 (w679905 T s) (w185976 (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem w998983 (hG : w649854.{u}) (hinv : w863653.{u})
    {T : w933046.{u}} (hT : T.v225906) (A : w015599.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w383044 T s) :
    w194352 hinv T (w726988 T A) s =
      s.v986445 (w861325 hG hT A s hcont) hinv := by
  exact w063499 hinv T (w726988 T A) s (w461359 T s)
    (T.mult * w735689 T s) (w732371 hG hT s _ _)
    (w075112 hG hT A s hcont)

private noncomputable def w941201 {k : Type u} [Field k] (μ : ℕ)
    (D : w626797 k) : ℕ :=
  w479661 (w610157 D.boundary D.ideal) (w185976 D.ideal μ)

private theorem w278574 {k : Type u} [Field k] (μ : ℕ)
    (D : w626797 k) {A : Scheme.{u}} (h : A = D.w678970) :
    w941201 μ (D.v412612 (eqToIso h)) = w941201 μ D := by
  subst h
  exact congrArg (w941201 μ) (w626797.w406634 D)

private noncomputable def w154091 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) (A : w015599.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w570236 (s.proj s.length ≫ T.w011900) (w461359 T s)
      (T.mult * w735689 T s) (s.boundary s.length) :=
  w055030 T (w726988 T A) s (w461359 T s) (T.mult * w735689 T s)
    (w732371 hG hT s _ _)

private theorem w159601 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (A : w015599.{u}) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w383044 T s) : ∀ i : ℕ,
    (w861325 hG hT A s hcont).ideal i
      = w570236.w509121 (w154091 hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [w570236.w585524, ← ih]
      rfl

theorem w056446 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w383044 T s) :
    w735689 T (w194352 hinv T (w726988 T A) s) < w735689 T s := by
  have hs1 : 1 ≤ w735689 T s := (w120052 T s).mp hcont
  have ht : 0 < (w861325 hG hT A s hcont).length :=
    w878978 hG hspec hT hdim s hcont
  have w944431 : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have hsplit := w460010 hG hT s
  have w472461 := w900895 hG hT s
  have w126696 : (w861325 hG hT A s hcont).boundary (w861325 hG hT A s hcont).length
      = (w154091 hG hT A s).boundary
          (w154091 hG hT A s).length := by
    exact w660809 (w154091 hG hT A s)
      (w154091 hG hT A s).length le_rfl
  have w884570 : (w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length
      = w570236.w509121 (w154091 hG hT A s) (s.ideal s.length)
          T.mult (w154091 hG hT A s).length := by
    exact w159601 hG hT A s hcont (w861325 hG hT A s hcont).length
  have w457051 : (w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length
      = w570236.w509121 (w154091 hG hT A s)
          (w414024 T s (s.ideal s.length) T.mult).ideal
          (w414024 T s (s.ideal s.length) T.mult).mult
          (w154091 hG hT A s).length := by
    exact w884570
  have hempty : w185976 ((w154091 hG hT A s).ideal
      (w154091 hG hT A s).length) (T.mult * w735689 T s) = ∅ := by
    have hres := hspec.w127779 (w476539 T s) (w956789 hG hT s hcont)
      (le_trans (w732371 hG hT s (w461359 T s) (T.mult * w735689 T s)) hdim)
      ((w933046.w078772 _).mpr (w726538 hG hT s hcont))
    have h2 := (w570236.w643998 _).mp hres
    rw [w570236.w433139] at h2
    exact h2
  have w262220 := w554165 hG w944431 hsplit hs1 w472461
    (w154091 hG hT A s) hempty
  have hlt : ∀ x ∈ w185976 (w570236.w509121 (w154091 hG hT A s)
        (s.ideal s.length) T.mult (w154091 hG hT A s).length) T.mult,
      w900427 (w570236.w082377 (w154091 hG hT A s)
        (w679905 T s) (w735689 T s)
        (w154091 hG hT A s).length) x
        < ((w735689 T s : ℕ) : ℕ∞) := by
    exact w262220
  have w217862 := (w499247 hG w944431 hsplit hs1 w472461 (w154091 hG hT A s)
    (w154091 hG hT A s).length le_rfl).2.1
  have w592597 : w879862
      ((w861325 hG hT A s hcont).boundary (w861325 hG hT A s hcont).length)
      ((w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length)
      (w570236.w550706 (w154091 hG hT A s)
        (w626947 (s.boundary s.length) (s.ideal s.length)) T.mult (w735689 T s)
        (w154091 hG hT A s).length)
      (w570236.w082377 (w154091 hG hT A s) (w679905 T s)
        (w735689 T s) (w154091 hG hT A s).length) := by
    rw [w126696, w457051]
    exact w217862
  have hT' := w722408 hG w944431 (w861325 hG hT A s hcont)
  have w501504 := hG.w847870 _ hT' _ _ w592597
  have hNM : w610157
      ((w861325 hG hT A s hcont).boundary (w861325 hG hT A s hcont).length)
      ((w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length)
      = w570236.w082377 (w154091 hG hT A s) (w679905 T s)
          (w735689 T s) (w154091 hG hT A s).length := by
    exact w501504
  obtain ⟨w488775, w259668⟩ := w648899 hG w944431 (w861325 hG hT A s hcont)
  have w423595 : ∀ x : ↥((w154091 hG hT A s).v482225
        (w154091 hG hT A s).length),
      w900427 (w570236.w082377 (w154091 hG hT A s)
        (w679905 T s) (w735689 T s)
        (w154091 hG hT A s).length) x ≤ (w488775 : ℕ∞) := by
    intro x
    have h0 : w900427 (w610157
        ((w861325 hG hT A s hcont).boundary (w861325 hG hT A s hcont).length)
        ((w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length)) x
          ≤ (w488775 : ℕ∞) := w259668 x
    rw [hNM] at h0
    exact h0
  have key : w735689 T (s.v986445 (w861325 hG hT A s hcont) hinv)
      = w941201 T.mult
        ((w861325 hG hT A s hcont).w767405 (w861325 hG hT A s hcont).length) := by
    have h1 : w735689 T (s.v986445 (w861325 hG hT A s hcont) hinv)
        = w941201 T.mult ((s.v986445 (w861325 hG hT A s hcont) hinv).w767405
            (s.v986445 (w861325 hG hT A s hcont) hinv).length) := rfl
    rw [h1, w519411.w855491 s (w861325 hG hT A s hcont) hinv ht]
    exact w278574 T.mult
      ((w861325 hG hT A s hcont).w767405 (w861325 hG hT A s hcont).length) _
  rw [w998983 hG hinv hT A s hcont, key]
  show w479661 (w610157
      ((w861325 hG hT A s hcont).boundary (w861325 hG hT A s hcont).length)
      ((w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length))
      (w185976 ((w861325 hG hT A s hcont).ideal (w861325 hG hT A s hcont).length)
        T.mult) < w735689 T s
  rw [hNM, w884570]
  exact w474620 _ w423595 _ hs1 hlt

private theorem w777585 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (w325226 e.hom J (e.inv y)).mpr hy2

private theorem w250657 {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : w357905 (fun D : w626797.{u} k => w474794 μ D) := by
  intro D A e hD
  exact ⟨w777585 e D.center hD.center_nonempty,
    w515323.w967483 _ _ _ _ _ _ hμ⟩

theorem w700139 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w383044 T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, w474794 T.mult (s.w767405 i)) (i : ℕ)
    (hi : i < (w194352 hinv T (w726988 T A) s).length) :
    w474794 T.mult ((w194352 hinv T (w726988 T A) s).w767405 i) := by
  have w107972 : (w476539 T s).v225906 := w956789 hG hT s hcont
  have hd : (w476539 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w461359 T s) (T.mult * w735689 T s)) hdim
  have w994911 : (w476539 T s).w498137 :=
    (w933046.w078772 (w476539 T s)).mpr
      (w726538 hG hT s hcont)
  have ht : ∀ j < (w861325 hG hT A s hcont).length,
      w474794 T.mult ((w861325 hG hT A s hcont).w767405 j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (w476539 T s) w107972 hd w994911 j hj,
      w515323.w967483 _ _ _ _ _ _ hm⟩
  rw [w998983 hG hinv hT A s hcont] at hi ⊢
  exact w519411.w096250 s (w861325 hG hT A s hcont) hinv
    (fun D => w474794 T.mult D) (w250657 hm) hs ht i hi

end Round

section Loop

theorem w946358 (hinv : w863653.{u})
    (T : w933046.{u}) (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521)
    (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary) (f : ℕ)
    (h : w383044 T (w988906 hinv T rc s₀ f)) : w383044 T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [w666212] at h
  | succ n ih =>
      intro h
      by_cases hc : w383044 T (w988906 hinv T rc s₀ n)
      · exact ih hc
      · rw [w574319 hinv T rc s₀ n hc] at h
        exact ih h

theorem w791723 (hG : w649854.{u}) (hinv : w863653.{u})
    {n : ℕ} {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (hcont : w383044 T (w299262 hinv T (w726988 T A))) : 2 ≤ T.mult := by
  have w573381 : 1 ≤ w735689 T (w299262 hinv T (w726988 T A)) :=
    (w120052 T (w299262 hinv T (w726988 T A))).mp hcont
  obtain ⟨w488775, w259668⟩ := w648899 hG hT (w299262 hinv T (w726988 T A))
  have hlt : w479661 (w679905 T (w299262 hinv T (w726988 T A)))
      (w185976 ((w299262 hinv T (w726988 T A)).ideal
        (w299262 hinv T (w726988 T A)).length) T.mult) < T.mult :=
    w474620 (w679905 T (w299262 hinv T (w726988 T A))) w259668
      (w185976 ((w299262 hinv T (w726988 T A)).ideal
        (w299262 hinv T (w726988 T A)).length) T.mult) hT.one_le_mult
      (fun x _ => w584254 hG hinv hspec hT hdim x)
  have hpi : w735689 T (w299262 hinv T (w726988 T A)) =
      w479661 (w679905 T (w299262 hinv T (w726988 T A)))
        (w185976 ((w299262 hinv T (w726988 T A)).ideal
          (w299262 hinv T (w726988 T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem w958499 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (s₀ : w519411 T.w011900 T.ideal T.mult T.boundary) (f : ℕ)
    (h : w383044 T (w988906 hinv T (w726988 T A) s₀ f)) :
    w735689 T (w988906 hinv T (w726988 T A) s₀ f) + f ≤ w735689 T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [w666212]
      omega
  | succ m ih =>
      intro h
      by_cases hc : w383044 T (w988906 hinv T (w726988 T A) s₀ m)
      · have w424931 := w529069 hinv T (w726988 T A) s₀ m hc
        have hlt : w735689 T (w988906 hinv T (w726988 T A) s₀ (m + 1)) <
            w735689 T (w988906 hinv T (w726988 T A) s₀ m) := by
          rw [w424931]
          exact w056446 hG hinv hspec hT hdim
            (w988906 hinv T (w726988 T A) s₀ m) hc
        have w680186 := ih hc
        omega
      · exfalso
        rw [w574319 hinv T (w726988 T A) s₀ m hc] at h
        exact hc h

theorem w805063 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f).length) :
    w474794 T.mult
      ((w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) f).w767405 i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [w666212] at hi ⊢
      exact w784181 hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : w383044 T
          (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m)
      · have w555952 : w383044 T (w299262 hinv T (w726988 T A)) :=
          w946358 hinv T (w726988 T A)
            (w299262 hinv T (w726988 T A)) m hc
        have hm : 2 ≤ T.mult :=
          w791723 hG hinv hspec hT hdim w555952
        rw [w529069 hinv T (w726988 T A)
          (w299262 hinv T (w726988 T A)) m hc] at hi ⊢
        exact w700139 hG hinv hspec hT hdim
          (w988906 hinv T (w726988 T A) (w299262 hinv T (w726988 T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [w574319 hinv T (w726988 T A)
          (w299262 hinv T (w726988 T A)) m hc] at hi ⊢
        exact ih i hi

theorem w178817 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) :
    ¬ w383044 T (w778981 hinv T (w726988 T A)) := by
  intro h
  rw [w955137 hinv T (w726988 T A)] at h
  have hle := w958499 hG hinv hspec hT hdim
    (w299262 hinv T (w726988 T A)) (w735689 T (w299262 hinv T (w726988 T A)) + 1) h
  omega

theorem w351504 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (w778981 hinv T (w726988 T A)).length) :
    w474794 T.mult ((w778981 hinv T (w726988 T A)).w767405 i) := by
  rw [w955137 hinv T (w726988 T A)] at hi ⊢
  exact w805063 hG hinv hspec hT hdim
    (w735689 T (w299262 hinv T (w726988 T A)) + 1) i hi

theorem w142347 (hG : w649854.{u}) (hinv : w863653.{u})
    {n : ℕ} {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) :
    ∀ x ∈ w185976 ((w778981 hinv T (w726988 T A)).ideal
        (w778981 hinv T (w726988 T A)).length) T.mult,
      w900427 (w679905 T (w778981 hinv T (w726988 T A))) x = 0 := by
  have hnc := w178817 hG hinv hspec hT hdim
  have w579418 : w735689 T (w778981 hinv T (w726988 T A)) = 0 := by
    by_contra w713276
    exact hnc ((w120052 T (w778981 hinv T (w726988 T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr w713276))
  obtain ⟨w488775, w259668⟩ := w648899 hG hT (w778981 hinv T (w726988 T A))
  have hpi : w735689 T (w778981 hinv T (w726988 T A)) =
      w479661 (w679905 T (w778981 hinv T (w726988 T A)))
        (w185976 ((w778981 hinv T (w726988 T A)).ideal
          (w778981 hinv T (w726988 T A)).length) T.mult) := rfl
  rw [hpi] at w579418
  exact (w188766 (w679905 T (w778981 hinv T (w726988 T A))) w259668
    (w185976 ((w778981 hinv T (w726988 T A)).ideal
      (w778981 hinv T (w726988 T A)).length) T.mult)).mp w579418

private theorem w928050 {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem w913190 (hG : w649854.{u}) (hinv : w863653.{u})
    {n : ℕ} {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) :
    w067216.w006461
      (w414024 T (w778981 hinv T (w726988 T A))
        ((w778981 hinv T (w726988 T A)).ideal (w778981 hinv T (w726988 T A)).length) T.mult) := by
  refine ⟨w722408 hG hT (w778981 hinv T (w726988 T A)), ?_⟩
  intro x hx
  have hx' : x ∈ w185976 ((w778981 hinv T (w726988 T A)).ideal
      (w778981 hinv T (w726988 T A)).length) T.mult := hx
  have w579418 := w142347 hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (w460010 hG hT
      (w778981 hinv T (w726988 T A))).w747109 w579418
  exact ⟨U, hxU, e, hU.trans (w928050 _ _).symm⟩

end Loop

end w947660

end
