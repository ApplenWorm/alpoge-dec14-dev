import Mathlib
import R.M25534
import R.M97060
import R.M29553
import R.M91027
import R.M53566
import R.M44920
import R.M37205
import R.M63285
import R.M50169
import R.M28420
import R.M99844
import R.M44066
import R.M44529
import R.M37079
import R.M20838
import R.M04777
import R.M01475
import R.M88987
import R.M07460
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

section Transport

theorem w994344 (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem w625719 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    w185976 (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' w185976 J c := by
  subst h
  simp

theorem w829623 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (w933046.mk k A p I m E).v225906) :
    (w933046.mk k A q J n F).v225906 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem w660809 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (w519411.w673309 s).tow389887.w512112 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [w389887.w388749]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [w389887.w107889, ih (Nat.le_of_lt hlt)]
      exact (s.w014886 i hlt).symm

end Transport

section w575480

abbrev w726988 (T : w933046.{u}) (A : w015599.{u}) :
    (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521 :=
  fun S _ => A S

private theorem w250773 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem w409221 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem w722408 (w385820 : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    (w414024 T s (s.ideal s.length) T.mult).v225906 := by
  have hlen : s.length ≤ s.w134221.length :=
    le_of_eq (w519411.w610928 s).symm
  have w387345 : Smooth (s.proj s.length ≫ T.w011900) := by
    have h := w570236.w440928 w653086 hT s.w134221
      s.length hlen
    rwa [w519411.w093766] at h
  have hnz : w378854 (s.ideal s.length) := by
    have h := w570236.w156816 w653086 hT
      s.w134221 s.length hlen
    rwa [w519411.w510445] at h
  have w937731 : w059955 (s.proj s.length ≫ T.w011900) (s.boundary s.length) := by
    have h := w570236.w958992 w653086 hT s.w134221
      s.length hlen
    rwa [w519411.w093766, w519411.w059440] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := w570236.w052950 w653086 hT s.w134221
      s.length hlen
    rwa [w519411.w967116] at h
  exact ⟨hT.charZero, w409221 _ w387345, hnz, hT.one_le_mult,
    w250773 _ hno, w387345, w937731⟩

theorem w732371 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (w414024 T s J μ).dim ≤ T.dim := by
  rw [w273412]
  have hlen : s.length ≤ s.w134221.length :=
    le_of_eq (w519411.w610928 s).symm
  have h := hG.w657666.w031506 T hT s.w134221 s.length hlen
  rwa [w519411.w967116] at h

theorem w460010 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    w879862 (s.boundary s.length) (s.ideal s.length)
      (w626947 (s.boundary s.length) (s.ideal s.length)) (w679905 T s) := by
  have h := hG.w759505 (w414024 T s (s.ideal s.length) T.mult)
    (w722408 hG hT s)
  exact h

theorem w648899 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : w519411 T.w011900 T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), w900427 (w679905 T s) x ≤ (B : ℕ∞) := by
  have w573381 := w722408 hG hT s
  have hnz : w378854 (s.ideal s.length) := w573381.w388907
  have hsplit := w460010 hG hT s
  have w407919 : w378854 (w679905 T s) :=
    hsplit.w367160 hnz
  exact hG.w657666.w798392 (w414024 T s (s.ideal s.length) T.mult) w573381
    (w679905 T s) w407919

theorem w442930 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    w900427 (w679905 T s) x ≤ ((w568880 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := w648899 hG hT s
  have h : w568880 T s = w347878 (w679905 T s) := rfl
  rw [h]
  exact w187433 (w679905 T s) hB x

abbrev w741322 (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) : w933046.{u} :=
  w414024 T s (w679905 T s) (w568880 T s)

theorem w536762 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w730499 T s) :
    (w741322 T s).v225906 := by
  have hbase : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have hsplit : w879862 (s.boundary s.length) (s.ideal s.length)
      (w626947 (s.boundary s.length) (s.ideal s.length)) (w679905 T s) :=
    w460010 hG hT s
  have w924035 : w378854 (s.ideal s.length) := hbase.w388907
  have hnz : w378854 (w679905 T s) :=
    hsplit.w367160 w924035
  have w098827 : 1 ≤ w568880 T s :=
    le_trans hT.one_le_mult ((w130027 T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.w921582, hnz, w098827, hbase.w004176, hbase.smooth,
    hbase.w240350⟩

end w575480

section Round

theorem w663684 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    (w519411.w673309
          (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
            (w732371 hG hT s _ _))).tow389887.w817765
      (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ w568880 T s := ((w130027 T s).1 hcont).1
  have hTop : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have haux : (w741322 T s).v225906 := w536762 hG hT s hcont
  have hsplit : w879862 (s.boundary s.length) (s.ideal s.length)
      (w626947 (s.boundary s.length) (s.ideal s.length)) (w679905 T s) :=
    w460010 hG hT s
  have w005108 : (w741322 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w679905 T s) (w568880 T s)) hdim
  have w994911 : (w741322 T s).w498137 :=
    (w933046.w078772 (w741322 T s)).2 fun x =>
      w442930 hG hT s x
  have w472461 := hspec.order_le (w741322 T s) haux w005108 w994911
  exact w498706 hG hTop hsplit hμ
    (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
      (w732371 hG hT s (w679905 T s) (w568880 T s))) w472461

def w957725 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    w519411 (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  w389887.w796055
    (w519411.w673309
        (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
          (w732371 hG hT s _ _))).tow389887
    (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult (s.boundary s.length)
    (w663684 hG hspec hT hdim s hcont)

@[simp]
theorem w248491 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    (w957725 hG hspec hT hdim s hcont).length =
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s _ _)).length := by
  exact w519411.w661809
    (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
      (w732371 hG hT s _ _))

private theorem w054965 {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (w713276 : (w185976 N c).Nonempty) :
    (w185976 (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := w713276
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := w452055 k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem w495836 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    0 < (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
      (w732371 hG hT s _ _)).length := by
  have haux : (w741322 T s).v225906 := w536762 hG hT s hcont
  have w005108 : (w741322 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w679905 T s) (w568880 T s)) hdim
  have w994911 : (w741322 T s).w498137 :=
    (w933046.w078772 (w741322 T s)).2 fun x =>
      w442930 hG hT s x
  have key : 0 < (A (w741322 T s)).length := by
    by_contra w579418
    have hlen : (A (w741322 T s)).length = 0 := by omega
    have hres := hspec.w127779 (w741322 T s) haux w005108 w994911
    rw [w570236.w643998] at hres
    rw [w570236.w433139] at hres
    rw [hlen] at hres
    rw [w570236.w263128] at hres
    have := haux.charZero
    have w332802 : AlgebraicGeometry.Smooth ((A (w741322 T s)).w468724 0) :=
      w570236.w440928 w653086 haux
        (A (w741322 T s)) 0 (Nat.zero_le _)
    have w713276 : (w185976 ((w741322 T s).ideal.comap
        (A (w741322 T s)).isoZero.hom) (w741322 T s).mult).Nonempty :=
      w054965 ((A (w741322 T s)).w468724 0) w332802
        (A (w741322 T s)).isoZero (w741322 T s).ideal
        (w741322 T s).mult (((w130027 T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp w713276)
  exact key

theorem w145643 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w730499 T s) :
    w869936 hinv T (w726988 T A) s =
      s.v986445 (w957725 hG hspec hT hdim s hcont) hinv := by
  have h := w063499 hinv T (w726988 T A) s (w679905 T s) (w568880 T s)
    (w732371 hG hT s (w679905 T s) (w568880 T s))
    (w663684 hG hspec hT hdim s hcont)
  exact h

private theorem w806882 {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    w610157 (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (w610157 F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [w994344]
  simp

theorem w558333 (hinv : w863653.{u}) (T : w933046.{u})
    (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (t : w519411 (s.proj s.length ≫ T.w011900) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.v986445 t hinv).obj (s.v986445 t hinv).length = t.obj t.length) :
    w679905 T (s.v986445 t hinv) =
      (w610157 (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : w626797.{u} T.base,
      D = (s.v986445 t hinv).w767405 (s.v986445 t hinv).length →
      ∀ hh : D.w678970 = t.obj t.length,
        w610157 D.boundary D.ideal =
          (w610157 (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [w519411.w855491 s t hinv ht]
    intro hh
    simp only [w626797.w895622, w626797.w695766]
    exact w806882 hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.v986445 t hinv).w767405 (s.v986445 t hinv).length) rfl h

private def w185833 {k : Type u} [Field k] (D : w626797.{u} k) : ℕ :=
  w347878 (w610157 D.boundary D.ideal)

private theorem w671984 {k : Type u} [Field k] (D : w626797.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.w678970) :
    w185833 (D.v412612 (eqToIso hY)) = w185833 D := by
  subst hY
  rw [eqToIso_refl, w626797.w406634]

private theorem w203877 {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : w879862 F J M N) : w879862 E I M N := by
  subst hE
  subst hI
  exact h

private theorem w679736 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (w519411.w673309 s).tow389887.w152738 J c i
      = w570236.w509121 s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.v482225 i).IdealSheafData =>
          v224228 (Z.comap (s.w058096 i)) (s.w504989 i) c) ih

private theorem w574707 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    0 < (w957725 hG hspec hT hdim s hcont).length := by
  rw [w248491 hG hspec hT hdim s hcont]
  exact w495836 hG hspec hT hdim s hcont

private theorem w102398 (hG : w649854.{u}) {n : ℕ}
    {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    (w957725 hG hspec hT hdim s hcont).boundary
        (w957725 hG hspec hT hdim s hcont).length
      = (A (w741322 T s)).boundary (A (w741322 T s)).length :=
  w660809 (A (w741322 T s)) (A (w741322 T s)).length le_rfl

private theorem w115242 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    (w957725 hG hspec hT hdim s hcont).ideal (w957725 hG hspec hT hdim s hcont).length
      = w570236.w509121 (A (w741322 T s))
          (w414024 T s (s.ideal s.length) T.mult).ideal
          (w414024 T s (s.ideal s.length) T.mult).mult
          (A (w741322 T s)).length :=
  w679736
    (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
      (w732371 hG hT s (w679905 T s) (w568880 T s)))
    (s.ideal s.length) T.mult
    (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
      (w732371 hG hT s (w679905 T s) (w568880 T s))).length

private theorem w374992 (hG : w649854.{u}) {n : ℕ}
    {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    w610157
        ((w957725 hG hspec hT hdim s hcont).boundary
          (w957725 hG hspec hT hdim s hcont).length)
        ((w957725 hG hspec hT hdim s hcont).ideal
          (w957725 hG hspec hT hdim s hcont).length)
      = (A (w741322 T s)).ideal (A (w741322 T s)).length := by
  have w952903 : T.mult ≤ w568880 T s := ((w130027 T s).1 hcont).1
  have hTop : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have haux : (w741322 T s).v225906 := w536762 hG hT s hcont
  have hsplit : w879862 (s.boundary s.length) (s.ideal s.length)
      (w626947 (s.boundary s.length) (s.ideal s.length)) (w679905 T s) :=
    w460010 hG hT s
  have w005108 : (w741322 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w679905 T s) (w568880 T s)) hdim
  have w994911 : (w741322 T s).w498137 :=
    (w933046.w078772 (w741322 T s)).2 fun x =>
      w442930 hG hT s x
  have w280183 := hspec.order_le (w741322 T s) haux w005108 w994911
  have w217862 := (w573187 hG hTop hsplit w952903 (A (w741322 T s)) w280183
      (A (w741322 T s)).length le_rfl).1
  have hvalid := w722408 hG hTop (w957725 hG hspec hT hdim s hcont)
  exact hG.w847870 _ hvalid _ _
    (w203877 (w102398 hG hspec hT hdim s hcont)
      (w115242 hG hspec hT hdim s hcont) w217862)

private theorem w852635 (hG : w649854.{u}) {n : ℕ}
    {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) :
    w347878 ((A (w741322 T s)).ideal (A (w741322 T s)).length)
      < w568880 T s := by
  have w952903 : T.mult ≤ w568880 T s := ((w130027 T s).1 hcont).1
  have w556110 : 1 ≤ w568880 T s := le_trans hT.one_le_mult w952903
  have haux : (w741322 T s).v225906 := w536762 hG hT s hcont
  have w005108 : (w741322 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w679905 T s) (w568880 T s)) hdim
  have w994911 : (w741322 T s).w498137 :=
    (w933046.w078772 (w741322 T s)).2 fun x =>
      w442930 hG hT s x
  have hres := hspec.w127779 (w741322 T s) haux w005108 w994911
  rw [w570236.w643998, w570236.w433139] at hres
  exact w395199 (A (w741322 T s))
    (hspec.order_le (w741322 T s) haux w005108 w994911) hres w556110

theorem w032170 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (s : w519411 T.w011900 T.ideal T.mult T.boundary) (hcont : w730499 T s) :
    w568880 T (w869936 hinv T (w726988 T A) s) < w568880 T s := by
  have ht : 0 < (w957725 hG hspec hT hdim s hcont).length :=
    w574707 hG hspec hT hdim s hcont
  have hconv : w568880 T (s.v986445 (w957725 hG hspec hT hdim s hcont) hinv)
      = w347878 (w610157
          ((w957725 hG hspec hT hdim s hcont).boundary
            (w957725 hG hspec hT hdim s hcont).length)
          ((w957725 hG hspec hT hdim s hcont).ideal
            (w957725 hG hspec hT hdim s hcont).length)) := by
    show w185833 ((s.v986445 (w957725 hG hspec hT hdim s hcont) hinv).w767405
      (s.v986445 (w957725 hG hspec hT hdim s hcont) hinv).length) = _
    rw [w519411.w855491 s (w957725 hG hspec hT hdim s hcont) hinv ht]
    exact w671984 _ _
  rw [w145643 hG hinv hspec hT hdim s hcont, hconv,
    w374992 hG hspec hT hdim s hcont]
  exact w852635 hG hspec hT hdim s hcont

end Round

section w771783

private theorem w901578 (T : w933046.{u}) :
    w568880 T (w819959 T.w011900 T.ideal T.mult T.boundary) =
      w347878 (w610157 T.boundary T.ideal) := by
  rfl

private theorem w869115 (hG : w649854.{u})
    (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (N : ℕ)
    (w264725 : ∀ f : ℕ, f ≤ N → w730499 T (w829392 hinv T (w726988 T A) f)) (f : ℕ) :
    f ≤ N →
      w568880 T (w829392 hinv T (w726988 T A) f) + f ≤
        w347878 (w610157 T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : w568880 T (w829392 hinv T (w726988 T A) 0) =
          w347878 (w610157 T.boundary T.ideal) := by
        rw [w242249 hinv T (w726988 T A)]
        exact w901578 T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := w264725 f hf'
      have w424931 := w550585 hinv T (w726988 T A) f hc
      have hlt := w032170 hG hinv hspec hT hdim
        (w829392 hinv T (w726988 T A) f) hc
      have w680186 := ih hf'
      rw [w424931]
      omega

theorem w699877 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : (S : w933046.{u}) → S.dim ≤ T.dim → S.v623521) {f g : ℕ} (hgf : g ≤ f)
    (h : w730499 T (w829392 hinv T rc f)) :
    w730499 T (w829392 hinv T rc g) := by
  by_contra hn
  have he := w412355 hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem w602046 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : w730499 T (w829392 hinv T (w726988 T A) f)) :
    w568880 T (w829392 hinv T (w726988 T A) f) + f ≤
      w347878 (w610157 T.boundary T.ideal) :=
  w869115 hG hinv hspec hT hdim f
    (fun _g hg => w699877 hinv T (w726988 T A) hg hcont) f le_rfl

theorem w605184 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) :
    ¬ w730499 T (w299262 hinv T (w726988 T A)) := by
  intro hcont
  rw [w235941 hinv T (w726988 T A)] at hcont
  have w264725 : ∀ f : ℕ, f ≤ w347878 (w610157 T.boundary T.ideal) + 1 →
      w730499 T (w829392 hinv T (w726988 T A) f) := by
    intro f hf
    by_contra hnc
    have he := w412355 hinv T (w726988 T A) f hnc
      (w347878 (w610157 T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := w869115 hG hinv hspec hT hdim
    (w347878 (w610157 T.boundary T.ideal) + 1) w264725
    (w347878 (w610157 T.boundary T.ideal) + 1) le_rfl
  omega

theorem w610828 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : w347878 (w610157 T.boundary T.ideal) + 1 ≤ g) :
    w829392 hinv T (w726988 T A) g = w299262 hinv T (w726988 T A) := by
  have hnc : ¬ w730499 T (w829392 hinv T (w726988 T A)
      (w347878 (w610157 T.boundary T.ideal) + 1)) := by
    rw [← w235941 hinv T (w726988 T A)]
    exact w605184 hG hinv hspec hT hdim
  rw [w235941 hinv T (w726988 T A)]
  exact w412355 hinv T (w726988 T A)
    (w347878 (w610157 T.boundary T.ideal) + 1) hnc g hg

private theorem w456898 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : w519411 p I m E) (μ i : ℕ)
    (w713276 : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (w632393 : w515323 (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.w134221.w157866 i) (t.center i)) :
    w474794 μ (t.w767405 i) := by
  refine ⟨w713276, ?_⟩
  rw [w519411.w798409]
  exact w632393

private theorem w731508 (hG : w649854.{u}) {n : ℕ} {A B : w015599.{u}}
    (hspec : w398405 (fun d => d ≤ n) A B) {T : w933046.{u}} (hT : T.v225906)
    (hdim : T.dim ≤ n) (s : w519411 T.w011900 T.ideal T.mult T.boundary)
    (hcont : w730499 T s) (i : ℕ)
    (hi : i < (w957725 hG hspec hT hdim s hcont).length) :
    w474794 T.mult ((w957725 hG hspec hT hdim s hcont).w767405 i) := by
  have haux : (w741322 T s).v225906 := w536762 hG hT s hcont
  have w005108 : (w741322 T s).dim ≤ n :=
    le_trans (w732371 hG hT s (w679905 T s) (w568880 T s)) hdim
  have w994911 : (w741322 T s).w498137 :=
    (w933046.w078772 (w741322 T s)).2 fun x =>
      w442930 hG hT s x
  have w952903 : T.mult ≤ w568880 T s := ((w130027 T s).1 hcont).1
  have hTop : (w414024 T s (s.ideal s.length) T.mult).v225906 := w722408 hG hT s
  have hsplit := w460010 hG hT s
  have w472461 := hspec.order_le (w741322 T s) haux w005108 w994911
  have w743169 := hspec.cert (w741322 T s) haux w005108 w994911
  have w713276 := hspec.center_nonempty (w741322 T s) haux w005108 w994911
  rw [w248491 hG hspec hT hdim s hcont] at hi
  have hprinc := w131676 hG hTop hsplit w952903
    (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
      (w732371 hG hT s (w679905 T s) (w568880 T s))) w472461 w743169 i hi
  have hidl : (w957725 hG hspec hT hdim s hcont).ideal i =
      w570236.w509121
        (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
          (w732371 hG hT s (w679905 T s) (w568880 T s)))
        (s.ideal s.length) T.mult i :=
    w679736
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s (w679905 T s) (w568880 T s)))
      (s.ideal s.length) T.mult i
  have w424751 : (w957725 hG hspec hT hdim s hcont).proj i =
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s (w679905 T s) (w568880 T s))).w011900 i :=
    w389887.w293577
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s (w679905 T s) (w568880 T s))).tow129261 i
  have w700477 : (w957725 hG hspec hT hdim s hcont).w134221.boundary i =
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s (w679905 T s) (w568880 T s))).boundary i := by
    rw [w519411.w059440]
    exact w660809
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s (w679905 T s) (w568880 T s))) i (le_of_lt hi)
  have hloc : (w957725 hG hspec hT hdim s hcont).w134221.w157866 i =
      (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
        (w732371 hG hT s (w679905 T s) (w568880 T s))).w157866 i := by
    apply Set.ext
    intro x
    rw [w570236.w776708
      (w957725 hG hspec hT hdim s hcont).w134221 i x]
    constructor
    · intro hx
      rw [w700477] at hx
      exact (w570236.w776708
        (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
          (w732371 hG hT s (w679905 T s) (w568880 T s))) i x).2 hx
    · intro hx
      have hx' := (w570236.w776708
        (w055030 T (w726988 T A) s (w679905 T s) (w568880 T s)
          (w732371 hG hT s (w679905 T s) (w568880 T s))) i x).1 hx
      rw [← w700477] at hx'
      exact hx'
  refine w456898 (w957725 hG hspec hT hdim s hcont) T.mult i (w713276 i hi) ?_
  rw [w424751, hidl, hloc]
  exact hprinc

private theorem w595414 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (w829392 hinv T (w726988 T A) f).length,
      w474794 T.mult ((w829392 hinv T (w726988 T A) f).w767405 i) := by
  induction f with
  | zero =>
      intro i hi
      rw [w242249 hinv T (w726988 T A)] at hi
      rw [w099519] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : w730499 T (w829392 hinv T (w726988 T A) f)
      · have he : w829392 hinv T (w726988 T A) (f + 1) =
            (w829392 hinv T (w726988 T A) f).v986445
              (w957725 hG hspec hT hdim (w829392 hinv T (w726988 T A) f) hc) hinv := by
          rw [w550585 hinv T (w726988 T A) f hc,
            w145643 hG hinv hspec hT hdim (w829392 hinv T (w726988 T A) f) hc]
        rw [he]
        intro i hi
        exact w519411.w096250 _ _ hinv
          (fun D => w474794 T.mult D)
          (w627249 hG.w052762 T.mult) ih
          (fun j hj => w731508 hG hspec hT hdim _ hc j hj) i hi
      · rw [w068784 hinv T (w726988 T A) f hc]
        exact ih

theorem w784181 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (w299262 hinv T (w726988 T A)).length) :
    w474794 T.mult ((w299262 hinv T (w726988 T A)).w767405 i) := by
  rw [w235941 hinv T (w726988 T A)] at hi ⊢
  exact w595414 hG hinv hspec hT hdim _ i hi

theorem w584254 (hG : w649854.{u}) (hinv : w863653.{u}) {n : ℕ}
    {A B : w015599.{u}} (hspec : w398405 (fun d => d ≤ n) A B)
    {T : w933046.{u}} (hT : T.v225906) (hdim : T.dim ≤ n)
    (x : ↥((w299262 hinv T (w726988 T A)).obj (w299262 hinv T (w726988 T A)).length)) :
    w900427 (w679905 T (w299262 hinv T (w726988 T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((w299262 hinv T (w726988 T A)).obj (w299262 hinv T (w726988 T A)).length),
      w900427 (w679905 T (w299262 hinv T (w726988 T A))) y ≤
        ((w568880 T (w299262 hinv T (w726988 T A)) : ℕ) : ℕ∞) :=
    fun y => w442930 hG hT (w299262 hinv T (w726988 T A)) y
  have : Nonempty
      ↥((w299262 hinv T (w726988 T A)).obj (w299262 hinv T (w726988 T A)).length) := ⟨x⟩
  have w713276 : (w185976 (w679905 T (w299262 hinv T (w726988 T A)))
      (w347878 (w679905 T (w299262 hinv T (w726988 T A))))).Nonempty :=
    w766901 (w679905 T (w299262 hinv T (w726988 T A))) hB
  have hnc : ¬ w730499 T (w299262 hinv T (w726988 T A)) :=
    w605184 hG hinv hspec hT hdim
  rw [w130027] at hnc
  have hmax : w568880 T (w299262 hinv T (w726988 T A)) =
      w347878 (w679905 T (w299262 hinv T (w726988 T A))) := rfl
  have hlt : w347878 (w679905 T (w299262 hinv T (w726988 T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact w713276⟩
  exact w478937 (w679905 T (w299262 hinv T (w726988 T A))) hB hlt x

end w771783

end w947660

end
