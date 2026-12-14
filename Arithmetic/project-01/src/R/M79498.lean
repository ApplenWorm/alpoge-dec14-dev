import Mathlib
import R.M25534
import R.M66304
import R.M97060
import R.M29553
import R.M99909
import R.M10459
import R.M23363
import R.M91027
import R.M67285
import R.M09352
import R.M44920
import R.M44529
import R.M37079
import R.M11996
import R.M17238
import R.M23214
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M47130
import R.M19093
import R.M89651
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

private theorem w449827 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (w512847 : Z = Z')
    (h : w082766 W p N μ Mem Z) : w082766 W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst w512847
  exact h

private theorem w375013 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : w515323 W p I m Mem Z) :
    w515323 W p I m' Mem Z := by
  subst hm
  exact h

private theorem w800025 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w519411 p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (w513829 : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.w767405 i).w355948 := by
  refine (w626797.w870822 (s.w767405 i) x).2 ⟨J, ?_, hx⟩
  rw [w519411.w039286]
  exact w513829

private theorem w846944 {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem w814883 {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem w737803 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : w570236 p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (w389887.w572565 s.tow129261).w152738 I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact w519411.w052008 s i hi

private theorem w224775 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (w749629 : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @w636910 k _ X p hfp A μ H) :
    @w636910 k _ X p' w749629 A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem w638765 {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @w947660.w460834 k _ _ X p hfp I m = I := by
  subst hm
  exact w947660.w568446 k p I

private theorem w490917 (w254445 : w309387.{u}) (S : w933046.{u})
    (w573381 : S.v225906) [LocallyOfFiniteType S.w011900]
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : w636910 S.base S.w011900 S.ideal S.mult H)
    (u : w519411 S.w011900 S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (w415816 : LocallyOfFiniteType (u.proj t ≫ S.w011900))
    (w423072 : Smooth (u.proj t ≫ S.w011900))
    (w609245 : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.tow389887.v412612 t H).support : Set ↥(u.obj t)) := by
  have := w415816
  have := w423072
  have := w609245
  have hadm := w449485 w254445 S w573381 w472461 H hH u t ht
  have hsub := hadm.w151882 (le_of_eq hm1.symm)
  rw [w180780.w819105 u H t] at hsub
  intro x hx
  apply hsub
  rw [w947660.w995370]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (w947660.w723165 (u.ideal t) x).2 hx

private theorem w136748 {k : Type u} [Field k] {W : Scheme.{u}}
    (w660186 : w403593 k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (w385141 : W.IdealSheafData)
    (w223482 : w208929 p w385141)
    (w055025 : (↑N.support : Set ↥W) ⊆ (↑w385141.support : Set ↥W))
    (w208075 : (↑Z.support : Set ↥W) ⊆ (↑w385141.support : Set ↥W))
    (w869464 : IsOpen (⇑w385141.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : w385141.subscheme.IdealSheafData, w378854 J ∧
        (∀ x : ↥w385141.subscheme, w385141.subschemeι x ∉ Mem →
          ∃ V : w385141.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap w385141.subschemeι).comap V.ι) ∧
        w515323 w385141.subscheme (w385141.subschemeι ≫ p) J 1 (⇑w385141.subschemeι ⁻¹' Mem)
          (Z.comap w385141.subschemeι)) :
    w082766 W p N 1 Mem Z := by
  have w642795 : IsOpenImmersion (w076794 (⊤ : W.Opens).ι w385141) :=
    w660186.w196974 _ _
  have w036682 : ∀ x : ↥(w385141.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((w385141.comap (⊤ : W.Opens).ι).subschemeι x)
        = w385141.subschemeι ((w076794 (⊤ : W.Opens).ι w385141) x) := by
    intro x
    have hc := w202893 (⊤ : W.Opens).ι w385141
    have h2 := congrArg
      (fun f : (w385141.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have w898121 : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (w385141.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [w947660.w325226] at hy ⊢
    exact w055025 hy
  have w639264 : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (w385141.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [w947660.w325226] at hy ⊢
    exact w208075 hy
  rcases w869464 with w825371 | ⟨J, w455074, w218904, w396427⟩
  · refine w082766.v478784 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => w385141.comap (⊤ : W.Opens).ι)
      (fun _ _ => w660186.w072948 _ p w385141 w223482)
      (fun _ _ => w898121) (fun _ _ => w639264)
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(w076794 (⊤ : W.Opens).ι w385141) ⁻¹'
          (⇑w385141.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ
          (⟨_, w825371⟩ : w385141.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← w036682 x]
      exact w947660.w325226 (⊤ : W.Opens).ι Z _
    · intro _ _ _ w276914; exact absurd w276914 (by simp)
    · intro _ _ _ w276914; exact absurd w276914 (by simp)
    · intro _ _ _ w276914; exact absurd w276914 (by simp)
  · refine w082766.v478784 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => w385141.comap (⊤ : W.Opens).ι)
      (fun _ _ => w660186.w072948 _ p w385141 w223482)
      (fun _ _ => w898121) (fun _ _ => w639264)
      (fun _ _ => some (J.comap (w076794 (⊤ : W.Opens).ι w385141))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ w094256 w276914
      obtain rfl : w094256 = J.comap (w076794 (⊤ : W.Opens).ι w385141) := by simpa using w276914.symm
      exact w660186.w143103 _ J w455074
    · intro _ _ w094256 w276914 x hx
      obtain rfl : w094256 = J.comap (w076794 (⊤ : W.Opens).ι w385141) := by simpa using w276914.symm
      have hx' : w385141.subschemeι ((w076794 (⊤ : W.Opens).ι w385141) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := w036682 x
        simpa [hkx] using hc
      obtain ⟨V, hV, w833412⟩ := w218904 _ hx'
      refine ⟨(w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι
            ≫ w076794 (⊤ : W.Opens).ι w385141
          = Scheme.Hom.resLE (w076794 (⊤ : W.Opens).ι w385141) V
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (w076794 (⊤ : W.Opens).ι w385141)).comap
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι
          = J.comap (((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι
              ≫ w076794 (⊤ : W.Opens).ι w385141) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (w076794 (⊤ : W.Opens).ι w385141) V
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (w076794 (⊤ : W.Opens).ι w385141) V
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap w385141.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (w076794 (⊤ : W.Opens).ι w385141) V
                ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V) le_rfl) := by rw [w833412]
        _ = (N.comap w385141.subschemeι).comap
              (Scheme.Hom.resLE (w076794 (⊤ : W.Opens).ι w385141) V
                ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap w385141.subschemeι).comap
              (((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι
                ≫ w076794 (⊤ : W.Opens).ι w385141) := by rw [e1]
        _ = ((N.comap w385141.subschemeι).comap (w076794 (⊤ : W.Opens).ι w385141)).comap
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (w076794 (⊤ : W.Opens).ι w385141 ≫ w385141.subschemeι)).comap
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((w385141.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι := by
              rw [w202893]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (w385141.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((w076794 (⊤ : W.Opens).ι w385141) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ w094256 w276914
      obtain rfl : w094256 = J.comap (w076794 (⊤ : W.Opens).ι w385141) := by simpa using w276914.symm
      have hpc := w515323.w664295 w660186 w396427
        (w076794 (⊤ : W.Opens).ι w385141)
      have e2 : w076794 (⊤ : W.Opens).ι w385141 ≫ (w385141.subschemeι ≫ p)
          = (w385141.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        w292599 _ _ _
      have w694113 : (⇑(w076794 (⊤ : W.Opens).ι w385141) ⁻¹' (⇑w385141.subschemeι ⁻¹' Mem))
          = ⇑((w385141.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← w036682 x]
        simp
      have w033666 : (Z.comap w385141.subschemeι).comap (w076794 (⊤ : W.Opens).ι w385141)
          = (Z.comap (⊤ : W.Opens).ι).comap (w385141.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          w202893]
      rw [e2, w694113, w033666] at hpc
      exact hpc

namespace w180780

theorem w955553 (w254445 : w309387.{u})
    (hopen : ∀ (k : Type u) [Field k], w403593 k)
    (hinv : w863653.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T) (w098827 : T.mult = 1) :
    w879272 hinv A P T h := by
  intro hft w062960 i hi
  have w269483 : LocallyOfFiniteType ((w329585 T h.valid hinv A).proj
      (w329585 T h.valid hinv A).length ≫
      (w461099.w679634 T h.valid).w011900) := hft
  have w939350 : (w461099.w679634 T h.valid).v225906 := w469634 w254445 P T h
  have w799368 : ∀ x : ↥(w461099.w679634 T h.valid).scheme,
      w900427 (w461099.w679634 T h.valid).ideal x
        ≤ (((w461099.w679634 T h.valid).mult : ℕ) : ℕ∞) :=
    w438046 w254445 P T h
  have hS1 : (w461099.w679634 T h.valid).mult = 1 := by
    simp [w461099.w435549, w461099.w821039, w098827, w947660.w609792]
  have w898539 : 1 ≤ (w461099.w679634 T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (w461099.w679634 T h.valid).base := w939350.charZero
  have w332802 : Smooth ((w329585 T h.valid hinv A).proj
      (w329585 T h.valid hinv A).length ≫
      (w461099.w679634 T h.valid).w011900) :=
    w748699 w254445 (w461099.w679634 T h.valid) w939350
      (w329585 T h.valid hinv A) (w329585 T h.valid hinv A).length le_rfl
  have w539819 := w759994 w254445 P T h
  have w134469 := w449485 w254445
    (w461099.w679634 T h.valid) w939350 w799368 (w461099.w347473 T h.valid)
    w539819 (w329585 T h.valid hinv A) (w329585 T h.valid hinv A).length le_rfl
  have w404159 : w302673.w664967 (w329585 T h.valid hinv A)
      (w461099.w347473 T h.valid) (w329585 T h.valid hinv A).length
      = w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid) :=
    (w302673.w205838 _ _).symm
  have w530570 : w636910 (w461099.w679634 T h.valid).base
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900)
      ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
      (w461099.w679634 T h.valid).mult
      (w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)) :=
    w224775
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900)
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900)
      w269483 w269483 rfl rfl w404159 rfl w134469
  obtain ⟨_, hV2, hP2, _, _, _⟩ := w472380 w254445 hinv P hmono A B hspec T h
  have hV' : (w908688 T h.valid hinv A hft).v225906 := hV2
  have hP' : P (w908688 T h.valid hinv A hft).dim := hP2
  have w324397 : LocallyOfFiniteType (w908688 T h.valid hinv A hft).w011900 := by
    rw [w461099.w273132]; exact hft
  have w355652 : CharZero (w908688 T h.valid hinv A hft).base := hV'.charZero
  have w699123 : (w908688 T h.valid hinv A hft).w498137 :=
    w134973.w206861 w254445 (w461099.w679634 T h.valid) w939350 w898539 w799368
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length hV'
  have w634891 : (w908688 T h.valid hinv A hft).w634298 w324397 :=
    w134973.w654306 w254445 (w461099.w679634 T h.valid) w939350 w898539 w799368
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length hV'
  have w700477 : (w908688 T h.valid hinv A hft).boundary
      = w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)
        :: List.drop (w461099.w679634 T h.valid).boundary.length
            ((w329585 T h.valid hinv A).boundary
              (w329585 T h.valid hinv A).length) :=
    w461099.w007961 _ _ _ _ _
  have w992553 : 0 < (w908688 T h.valid hinv A hft).boundary.length := by
    rw [w700477]; simp
  obtain ⟨D, b, w223482, hD0, w058356, w812845, w673041, w491695, w614184⟩ :=
    (hspec 0).shape (w908688 T h.valid hinv A hft) hV' hP' w699123 w634891 w992553
  have w952903 : w947660.w827359 (w461099.w679634 T h.valid).mult
      = (w908688 T h.valid hinv A hft).mult :=
    (w461099.w218998 _ _ _ _ _).symm
  have w166875 : ((w329585 T h.valid hinv A).proj
      (w329585 T h.valid hinv A).length ≫
      (w461099.w679634 T h.valid).w011900)
      = (w908688 T h.valid hinv A hft).w011900 :=
    (w461099.w273132 _ _ _ _ _).symm
  have htm : w947660.w827359 (w461099.w679634 T h.valid).mult = 1 := by
    rw [hS1]; exact w947660.w609792
  have w238147 : (w908688 T h.valid hinv A hft).mult = 1 := w952903.symm.trans htm
  have w128825 : (w908688 T h.valid hinv A hft).ideal
      = w134973.w674287 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft :=
    w134973.w722761 _ _ hft _ _
  have w375725 : w134973.w674287 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
      = w947660.w460834 (w461099.w679634 T h.valid).base
        ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
          (w461099.w679634 T h.valid).w011900)
        ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
        (w461099.w679634 T h.valid).mult :=
    w134973.w736841 _ _ hft
  have w325577 : (w908688 T h.valid hinv A hft).ideal
      = (w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length :=
    (w128825.trans w375725).trans
      (w638765
        ((w329585 T h.valid hinv A).proj
          (w329585 T h.valid hinv A).length ≫
          (w461099.w679634 T h.valid).w011900)
        w269483
        ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
        (w461099.w679634 T h.valid).mult hS1)
  have w178043 : ∀ x : ↥(w908688 T h.valid hinv A hft).scheme,
      w900427 (w908688 T h.valid hinv A hft).ideal x
        ≤ (((w908688 T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (w933046.w078772 _).1 w699123
  have w472461 : ∀ x : ↥((w329585 T h.valid hinv A).obj
      (w329585 T h.valid hinv A).length),
      w900427 ((w329585 T h.valid hinv A).ideal
        (w329585 T h.valid hinv A).length) x
        ≤ (((w461099.w679634 T h.valid).mult : ℕ) : ℕ∞) :=
    w134973.w331085 w254445 (w461099.w679634 T h.valid) w939350 w799368
      (w329585 T h.valid hinv A)
  have key := w217990 w254445 (w461099.w679634 T h.valid).base
    ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
      (w461099.w679634 T h.valid).w011900)
    ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
    (w461099.w679634 T h.valid).mult w898539 w472461
    (w302673.w850510 (w329585 T h.valid hinv A)
      (w461099.w347473 T h.valid)) w530570
  have w961017 : w636910 (w908688 T h.valid hinv A hft).base
      (w908688 T h.valid hinv A hft).w011900
      (w908688 T h.valid hinv A hft).ideal
      (w908688 T h.valid hinv A hft).mult
      (w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)) :=
    w224775
      ((w329585 T h.valid hinv A).proj (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900)
      (w908688 T h.valid hinv A hft).w011900 w269483 w324397 w166875
      (w128825.trans w375725).symm rfl w952903 key
  have w793440 : ∀ t, t ≤ (A 0 (w908688 T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((w389887.w572565
        (A 0 (w908688 T h.valid hinv A hft)).tow129261).obj t) := fun t ht =>
    w569533 w254445 (w461099.w679634 T h.valid) w939350
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length hV'
      (A 0 (w908688 T h.valid hinv A hft)) t ht
  have w055743 : (w908688 T h.valid hinv A hft).boundary.get ⟨0, w992553⟩
      = w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid) :=
    w846944 _ _ _ w700477 w992553
  have hi' : i ≤ (w519411.w673309
      (A 0 (w908688 T h.valid hinv A hft))).length := by
    rw [w519411.w661809]
    exact le_of_lt hi
  have hK0 : D 0 = (w302673.w850510 (w329585 T h.valid hinv A)
      (w461099.w347473 T h.valid)).comap
      (A 0 (w908688 T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (w908688 T h.valid hinv A hft)).isoZero.hom) w055743)
  have w047189 : ∀ t < (A 0 (w908688 T h.valid hinv A hft)).length,
      D (t + 1) = w138317 ((A 0 (w908688 T h.valid hinv A hft)).w058096 t)
          ((A 0 (w908688 T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (w908688 T h.valid hinv A hft)).w058096 t) := by
    intro t w121665
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, w846707⟩ := hbc
      subst w846707
      exact Or.inr (w812845 hbt).2.2
    · exact Or.inl (w673041 t w121665 hbc)
  have w858904 : (↑((A 0 (w908688 T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (w908688 T h.valid hinv A hft)).v482225 i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := w490917 w254445 (w908688 T h.valid hinv A hft) hV'
      w178043 w238147
      (w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)) w961017
      (w519411.w673309 (A 0 (w908688 T h.valid hinv A hft))) i hi'
      (w961802 w254445 (w908688 T h.valid hinv A hft) hV'
        (w519411.w673309 (A 0 (w908688 T h.valid hinv A hft))) i hi')
      (w748699 w254445 (w908688 T h.valid hinv A hft) hV'
        (w519411.w673309 (A 0 (w908688 T h.valid hinv A hft))) i hi')
      w355652 hx
    exact w389887.w369904
      (w519411.w673309 (A 0 (w908688 T h.valid hinv A hft))).tow389887
      w793440
      (w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)) D hK0 w047189 i hi' h1
  have w541956 : (w389887.w572565
      (A 0 (w908688 T h.valid hinv A hft)).tow129261).w152738
      ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
      (w461099.w679634 T h.valid).mult i
      = (A 0 (w908688 T h.valid hinv A hft)).ideal i :=
    w737803 (A 0 (w908688 T h.valid hinv A hft))
      ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
      (w461099.w679634 T h.valid).mult w325577.symm (hS1.trans w238147.symm) i (le_of_lt hi)
  have w044531 : (w281069 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length
        (A 0 (w908688 T h.valid hinv A hft)) w062960).w152738
      ((w329585 T h.valid hinv A).ideal (w329585 T h.valid hinv A).length)
      (w461099.w679634 T h.valid).mult i
      = (A 0 (w908688 T h.valid hinv A hft)).ideal i := w541956
  have w528012 : (w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).ideal i
      = (A 0 (w908688 T h.valid hinv A hft)).ideal i :=
    (w519411.w512469
      (w281069 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length
        (A 0 (w908688 T h.valid hinv A hft)) w062960) i (le_of_lt hi)).symm.trans w044531
  have w759487 : ((w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).w767405 i).ideal
      = (A 0 (w908688 T h.valid hinv A hft)).ideal i :=
    (w519411.w453721
      (w281069 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length
        (A 0 (w908688 T h.valid hinv A hft)) w062960) i).trans w528012
  have w100722 : (w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).center i
      = (A 0 (w908688 T h.valid hinv A hft)).center i :=
    w389887.w939963 (A 0 (w908688 T h.valid hinv A hft)).tow129261 i
  have hce : ((w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).w767405 i).center
      = (A 0 (w908688 T h.valid hinv A hft)).center i :=
    (w519411.w989482
      (w281069 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length
        (A 0 (w908688 T h.valid hinv A hft)) w062960) i).trans w100722
  have w503176 : (w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).proj i
      = (A 0 (w908688 T h.valid hinv A hft)).w011900 i :=
    w389887.w293577 (A 0 (w908688 T h.valid hinv A hft)).tow129261 i
  have w337014 : ((w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).w767405 i).w011900
      = w570236.w468724 (A 0 (w908688 T h.valid hinv A hft)) i :=
    ((w519411.w970090
      (w281069 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length
        (A 0 (w908688 T h.valid hinv A hft)) w062960) i).trans
      (congrArg (fun f => f ≫ ((w329585 T h.valid hinv A).proj
        (w329585 T h.valid hinv A).length ≫
        (w461099.w679634 T h.valid).w011900)) w503176)).trans
      ((congrArg (fun g => (A 0 (w908688 T h.valid hinv A hft)).w011900 i ≫ g)
            w166875).trans
        (w570236.w636240 (A 0 (w908688 T h.valid hinv A hft)) i).symm)
  have w914168 : (A 0 (w908688 T h.valid hinv A hft)).boundary i
      = (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112
          (w908688 T h.valid hinv A hft).boundary i :=
    (w519411.w728476 (A 0 (w908688 T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have w529536 : (w389887.w572565
        (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112
        (w908688 T h.valid hinv A hft).boundary i
      = (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112
          (w302673.w850510 (w329585 T h.valid hinv A)
            (w461099.w347473 T h.valid)
            :: List.drop (w461099.w679634 T h.valid).boundary.length
              ((w329585 T h.valid hinv A).boundary
                (w329585 T h.valid hinv A).length)) i :=
    congrArg (fun E => (w389887.w572565
      (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112 E i) w700477
  have w262500 : (w389887.w572565
        (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112
        (w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)
          :: List.drop (w461099.w679634 T h.valid).boundary.length
            ((w329585 T h.valid hinv A).boundary
              (w329585 T h.valid hinv A).length)) i
      = (w389887.w572565
          (A 0 (w908688 T h.valid hinv A hft)).tow129261).v412612 i
          (w302673.w850510 (w329585 T h.valid hinv A)
            (w461099.w347473 T h.valid))
        :: (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112
            (List.drop (w461099.w679634 T h.valid).boundary.length
              ((w329585 T h.valid hinv A).boundary
                (w329585 T h.valid hinv A).length)) i :=
    w389887.w681135 _ _ _ i
  have w955618 : (w389887.w572565
        (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112
        (List.drop (w461099.w679634 T h.valid).boundary.length
          ((w329585 T h.valid hinv A).boundary
            (w329585 T h.valid hinv A).length)) i
      = List.map ((w389887.w572565
            (A 0 (w908688 T h.valid hinv A hft)).tow129261).v412612 i)
          (List.drop (w461099.w679634 T h.valid).boundary.length
            ((w329585 T h.valid hinv A).boundary
              (w329585 T h.valid hinv A).length))
        ++ (w389887.w572565
            (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112 [] i :=
    w389887.w905246 _ _ i
  have w838043 : (A 0 (w908688 T h.valid hinv A hft)).boundary i
      = (w389887.w572565
          (A 0 (w908688 T h.valid hinv A hft)).tow129261).v412612 i
          (w302673.w850510 (w329585 T h.valid hinv A)
            (w461099.w347473 T h.valid))
        :: (List.map ((w389887.w572565
              (A 0 (w908688 T h.valid hinv A hft)).tow129261).v412612 i)
            (List.drop (w461099.w679634 T h.valid).boundary.length
              ((w329585 T h.valid hinv A).boundary
                (w329585 T h.valid hinv A).length))
          ++ (w389887.w572565
              (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112 [] i) :=
    (w914168.trans w529536).trans (w262500.trans (congrArg (fun l =>
      (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261).v412612 i
        (w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)) :: l) w955618))
  have hRb : (w281069 (w461099.w679634 T h.valid)
      (w329585 T h.valid hinv A) hft
      [w302673.w850510 (w329585 T h.valid hinv A)
        (w461099.w347473 T h.valid)]
      (w461099.w679634 T h.valid).boundary.length
      (A 0 (w908688 T h.valid hinv A hft)) w062960).boundary i
      = List.map ((w389887.w572565
            (A 0 (w908688 T h.valid hinv A hft)).tow129261).v412612 i)
          ((w329585 T h.valid hinv A).boundary
            (w329585 T h.valid hinv A).length)
        ++ (w389887.w572565
            (A 0 (w908688 T h.valid hinv A hft)).tow129261).w512112 [] i :=
    (w519411.w660809
      (w281069 (w461099.w679634 T h.valid)
        (w329585 T h.valid hinv A) hft
        [w302673.w850510 (w329585 T h.valid hinv A)
          (w461099.w347473 T h.valid)]
        (w461099.w679634 T h.valid).boundary.length
        (A 0 (w908688 T h.valid hinv A hft)) w062960) i (le_of_lt hi)).symm.trans
      (w389887.w905246
        (w389887.w572565 (A 0 (w908688 T h.valid hinv A hft)).tow129261)
        ((w329585 T h.valid hinv A).boundary
          (w329585 T h.valid hinv A).length) i)
  have w949861 : w570236.w354560
      (A 0 (w908688 T h.valid hinv A hft)) 0 i
      ⊆ ((w281069 (w461099.w679634 T h.valid)
          (w329585 T h.valid hinv A) hft
          [w302673.w850510 (w329585 T h.valid hinv A)
            (w461099.w347473 T h.valid)]
          (w461099.w679634 T h.valid).boundary.length
          (A 0 (w908688 T h.valid hinv A hft)) w062960).w767405 i).w355948 := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (w570236.w808853
        (A 0 (w908688 T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := w814883 _ _ _ w838043 idx hidx
    have w145499 : ((A 0 (w908688 T h.valid hinv A hft)).boundary i).get idx
        ∈ (w281069 (w461099.w679634 T h.valid)
            (w329585 T h.valid hinv A) hft
            [w302673.w850510 (w329585 T h.valid hinv A)
              (w461099.w347473 T h.valid)]
            (w461099.w679634 T h.valid).boundary.length
            (A 0 (w908688 T h.valid hinv A hft)) w062960).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact w800025 _ i _ w145499 x hxs
  have w137697 : w082766 ((A 0 (w908688 T h.valid hinv A hft)).v482225 i)
      (w570236.w468724 (A 0 (w908688 T h.valid hinv A hft)) i)
      ((A 0 (w908688 T h.valid hinv A hft)).ideal i) 1
      ((w281069 (w461099.w679634 T h.valid)
          (w329585 T h.valid hinv A) hft
          [w302673.w850510 (w329585 T h.valid hinv A)
            (w461099.w347473 T h.valid)]
          (w461099.w679634 T h.valid).boundary.length
          (A 0 (w908688 T h.valid hinv A hft)) w062960).w767405 i).w355948
      ((A 0 (w908688 T h.valid hinv A hft)).center i) := by
    refine w136748 (hopen (w908688 T h.valid hinv A hft).base) _ _ _ _ (D i)
      (w223482 i (le_of_lt hi)) w858904 (w058356 i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, w802658⟩ := hbc
      subst w802658
      exact (w812845 hbt).2.1
    · right
      obtain ⟨J, w455074, w055339, w380577⟩ := w614184 i hi hbc
      refine ⟨J, w455074, ?_, ?_⟩
      · intro x hxm
        exact w055339 x (fun hc => hxm (w949861 hc))
      · exact w483552 (Set.preimage_mono w949861)
          (w375013 w238147 w380577)
  exact w449827 w337014.symm w759487.symm hce.symm w137697

theorem w297319 (w254445 : w309387.{u})
    (hopen : ∀ (k : Type u) [Field k], w403593 k)
    (hinv : w863653.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → w015599.{u})
    (B : w015599.{u}) (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (h : w266125.v724991 P T) (w098827 : T.mult = 1) (t : ℕ)
    (ht : t <
      (w461099.w381094 T h.valid hinv (w266125.w026138 A T)).length) :
    w082766
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.v482225 t)
      ((w461099.w381094 T h.valid hinv
          (w266125.w026138 A T)).w134221.w011900 t ≫
        (w461099.w679634 T h.valid).w011900)
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.ideal t) 1
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.w157866 t)
      ((w461099.w381094 T h.valid hinv
        (w266125.w026138 A T)).w134221.center t) :=
  w167046 w254445 hinv P hmono A B hspec T h
    (w955553 w254445 hopen hinv P hmono A B hspec T h w098827) w098827 t ht

end w180780

end w947660

end
