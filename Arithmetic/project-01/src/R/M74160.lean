import Mathlib
import R.M25534
import R.M98547
import R.M29553
import R.M91027
import R.M49707
import R.M56247
import R.M10522
import R.M23342
import R.M10244
import R.M51575
import R.M76172
import R.M87560
import R.M16430
import R.M88987
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

def w616014 (n : ℕ) (L : w015599.{u}) : Prop :=
  ∀ (T : w933046.{u}), T.v225906 → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        w933046.w189128 (T.w140027 Y q h).boundary E' →
        ((T.w140027 Y q h).w430183 E').v225906 →
        ((T.w140027 Y q h).w430183 E').dim < n →
        w543961 h (L ((T.w140027 Y q h).w430183 E')).tow129261
          (L T).tow129261

theorem w402966 (n : ℕ) (L O : w015599.{u})
    (hL : w715467 (fun d => d < n) L O) : w616014 n L := by
  intro T hV hdim Y q h w387345 hq E' w550553 hV' w005108
  have := w387345
  exact hL.w903435 T hV hdim Y q h hq E' w550553 hV' w005108

theorem w523374 (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : w129261 X')
    (B : w129261 X) (hB' : B'.length = 0) (hB : B.length = 0) : w543961 φ B' B := by
  unfold w543961
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.w011900 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.w011900 0))).symm).hom ≫
          Limits.pullback.fst φ (B.w011900 0) = B'.w011900 0
      simp [w129261.w019596]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem w936273 {X : Scheme.{u}} (s : w129261 X) :
    ∀ (j i : ℕ) (h : i ≤ j), (w389887.w572565 s).v751272.v105279 h = s.v105279 h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (w129261.w711817 _ h).trans (w129261.w711817 s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (w129261.w711817 _ h).trans (w129261.w711817 s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (w389887.w572565 s).v751272.v105279 (Nat.le_succ k) = s.v105279 (Nat.le_succ k) := by
        have e1 : (w389887.w572565 s).v751272.w058096 k = s.w058096 k :=
          (w389887.w901122 (w389887.w572565 s) k).trans (w389887.w488157 s k)
        exact ((w129261.w576399 _ k).symm.trans e1).trans
          (w129261.w576399 s k)
      have w926895 : (w389887.w572565 s).v751272.v105279 h
          = (w389887.w572565 s).v751272.v105279 (Nat.le_succ k) ≫
            (w389887.w572565 s).v751272.v105279 hik :=
        (w129261.w579160 _ hik (Nat.le_succ k)).symm
      have E2 : s.v105279 h = s.v105279 (Nat.le_succ k) ≫ s.v105279 hik :=
        (w129261.w579160 s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (w389887.w572565 s).v751272.v105279 hik) hb
      have c2 := congrArg (fun g => s.v105279 (Nat.le_succ k) ≫ g) (ih i hik)
      exact w926895.trans ((c1.trans c2).trans E2.symm)

private theorem w139451 {X : Scheme.{u}} (s : w129261 X) {i j : ℕ} (h : i ≤ j) :
    (w389887.w572565 s).v751272.v105279 h = s.v105279 h :=
  w936273 s j i h

private theorem w413967 {X : Scheme.{u}} (s : w129261 X) :
    (w389887.w572565 s).v751272.w719260 = s.w719260 := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (w389887.w572565 s).v751272.w719260.map f
      = (w389887.w572565 s).v751272.v105279 (leOfHom f.unop) := by
    rw [w129261.w699918, hf]
  have h2 : s.w719260.map f = s.v105279 (leOfHom f.unop) := by
    rw [w129261.w699918, hf]
  have key : (w389887.w572565 s).v751272.w719260.map f = s.w719260.map f :=
    h1.trans ((w139451 s (leOfHom f.unop)).trans h2.symm)
  have w759487 : s.w719260.map f
      = 𝟙 (s.w719260.obj a) ≫ s.w719260.map f ≫ 𝟙 (s.w719260.obj b) := by
    simp
  exact key.trans w759487

private theorem w633305 {X : Scheme.{u}} (s t : w129261 X)
    (ht : s.w719260 = t.w719260) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have w752827 : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq w752827
  obtain rfl := eq_of_heq hc'
  rfl

private theorem w819330 {X : Scheme.{u}} (s : w129261 X) :
    (w389887.w572565 s).v751272 = s :=
  w633305 _ _ (w413967 s) rfl (HEq.refl _) (HEq.refl _)

theorem w909119 (A B : w933046.{u})
    (φ : A.scheme ⟶ B.scheme) (w975141 : A.v623521) (w131807 : B.v623521)
    (hs : w543961 φ w975141.tow129261 w131807.tow129261) :
    w543961 φ (w519411.w673309 w975141).tow389887.v751272
      (w519411.w673309 w131807).tow389887.v751272 := by
  have hA : (w519411.w673309 w975141).tow389887.v751272 = w975141.tow129261 :=
    w819330 _
  have hB : (w519411.w673309 w131807).tow389887.v751272 = w131807.tow129261 :=
    w819330 _
  rw [hA, hB]
  exact hs

private theorem w035118 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@w933046.mk k inst X p I₁ m E) = (@w933046.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem w984716 (L : w015599.{u})
    {X : Scheme.{u}} (B : w129261 X) (S S' : w933046.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : w543961 φ (L S).tow129261 B) :
    w543961 φ' (L S').tow129261 B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem w542191 (n : ℕ) (L : w015599.{u})
    (hL : w616014 n L) (hbc : w027093.w294255.{u})
    (T : w933046.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (w387345 : AlgebraicGeometry.Smooth h) (hq : h ≫ T.w011900 = q)
    (E' : List Y.IdealSheafData) (w618255 : j < E'.length)
    (hD : E'.get ⟨j, w618255⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (w384364 : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (w214820 : w933046.w189128
      (List.take (E'.length - 1) (w384364.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (w361248 : (w027093.w053637 T j hj I₀ E₀).v225906)
    (w317364 : (w027093.w053637 T j hj I₀ E₀).dim < n)
    (w215626 : (w027093.w053637 ((T.w140027 Y q h).w430183 E') j w618255
      I₀' w384364).v225906)
    (w966006 : (w027093.w053637 ((T.w140027 Y q h).w430183 E') j w618255
      I₀' w384364).dim < n) :
    w543961 (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)
      (L (w027093.w053637 ((T.w140027 Y q h).w430183 E') j w618255
        I₀' w384364)).tow129261
      (L (w027093.w053637 T j hj I₀ E₀)).tow129261 := by
  have := w387345
  have w332802 : AlgebraicGeometry.Smooth
      (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) :=
    hbc.w919925 T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, w618255⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, w618255⟩).subschemeι h
      (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)
      ((hbc.w863556 T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, w618255⟩) hD).flip) w387345
  have hic : (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, w618255⟩).subschemeι ≫ h :=
    w027093.w770502 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD
  have a1 : (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900)
      = ((w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.w011900 :=
    (Category.assoc _ _ _).symm
  have a2 : ((w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.w011900
      = ((E'.get ⟨j, w618255⟩).subschemeι ≫ h) ≫ T.w011900 :=
    congrArg (fun g => g ≫ T.w011900) hic
  have a3 : ((E'.get ⟨j, w618255⟩).subschemeι ≫ h) ≫ T.w011900
      = (E'.get ⟨j, w618255⟩).subschemeι ≫ (h ≫ T.w011900) := Category.assoc _ _ _
  have w560602 : (E'.get ⟨j, w618255⟩).subschemeι ≫ (h ≫ T.w011900)
      = (E'.get ⟨j, w618255⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, w618255⟩).subschemeι ≫ g) hq
  have hq₀ : (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) ≫
      (w027093.w053637 T j hj I₀ E₀).w011900
      = (E'.get ⟨j, w618255⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans w560602))
  have w128825 : ((w027093.w053637 T j hj I₀ E₀).ideal).comap
      (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)
      = I₀'.comap (E'.get ⟨j, w618255⟩).subschemeι := by
    rw [hI]
    exact w027093.w735625 h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, w618255⟩) hD I₀
  have heq : (((w027093.w053637 T j hj I₀ E₀).w140027
        (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j))))
      = w027093.w053637 ((T.w140027 Y q h).w430183 E') j w618255 I₀' w384364 :=
    w035118 w128825
  have w307859 : w933046.w189128
      (((w027093.w053637 T j hj I₀ E₀).w140027
        (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
        (List.take (E'.length - 1) (w384364.eraseIdx j))) :=
    (w027093.w728584 h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, w618255⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (w384364.eraseIdx j)) w214820).symm
  have w846249 : ((((w027093.w053637 T j hj I₀ E₀).w140027
        (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j))))).v225906 := by
    rw [heq]; exact w215626
  have hd₀ : ((((w027093.w053637 T j hj I₀ E₀).w140027
        (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
        (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)).w430183
        (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
          (List.take (E'.length - 1) (w384364.eraseIdx j))))).dim < n := by
    rw [heq]; exact w966006
  have w137697 := hL (w027093.w053637 T j hj I₀ E₀) w361248 w317364
    (E'.get ⟨j, w618255⟩).subscheme ((E'.get ⟨j, w618255⟩).subschemeι ≫ q)
    (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, w618255⟩).subschemeι)
      (List.take (E'.length - 1) (w384364.eraseIdx j))) w307859 w846249 hd₀
  exact w984716 L
    (L (w027093.w053637 T j hj I₀ E₀)).tow129261 _ _ heq _ _
    (HEq.refl (w027093.w042161 T j hj I₀ E₀ Y h (E'.get ⟨j, w618255⟩) hD)) w137697

theorem w924704
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u})
    (hdt : w027093.w397748.{u})
    (n : ℕ) (L : w015599.{u}) (j : ℕ) (hL : w616014 n L) :
    w027093.w552164 n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO w634891 hj hcs Y q h w387345 hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZc
      hZ'
    have := w387345
    have hIc : w027093.w411859 ((T.w140027 Y q h).w430183 E')
        = (w027093.w006557 T j hj).comap h := by
      rw [w027093.w441609 T Y q h E']
      exact (hdt.w414814 T hV hO j hj Y h hZc).symm
    have w131366 : w933046.w189128
        (List.take (E'.length - 1)
          ((w027093.w207566 ((T.w140027 Y q h).w430183 E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((w027093.w969189 T j hj).eraseIdx j))) :=
      (w027093.w946031 T j hj Y q h E' w550553 w967991 w618255).trans
        (hdt.w116050 T hV j hj Y h hZc).symm
    exact w542191 n L hL hbc T j hj (w027093.w006557 T j hj)
      (w027093.w969189 T j hj) Y q h w387345 hq E' w618255
      (w027093.w060630 T j hj Y q h E' w618255 w967991)
      (w027093.w411859 ((T.w140027 Y q h).w430183 E'))
      (w027093.w207566 ((T.w140027 Y q h).w430183 E'))
      hIc w131366
      (w828552.w550687 T hV hO w634891 j hj w512847)
      (lt_of_lt_of_le (w828552.w206568 T hV hcs j hj
        (w027093.w006557 T j hj) (w027093.w969189 T j hj)) hdim)
      (w828552.w817081 ((T.w140027 Y q h).w430183 E') hV' w494166 w586251 j w618255 hZ')
      (lt_of_lt_of_le (w828552.w206568 ((T.w140027 Y q h).w430183 E')
        hV' hcs' j w618255
        (w027093.w411859 ((T.w140027 Y q h).w430183 E'))
        (w027093.w207566 ((T.w140027 Y q h).w430183 E'))) w005108)
  · intro T hV hdim hO w634891 hj hcs Y q h w387345 hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZ'
    have := w387345
    exact w542191 n L hL hbc T j hj (w027093.w411859 T)
      (w027093.w207566 T) Y q h w387345 hq E' w618255
      (w027093.w060630 T j hj Y q h E' w618255 w967991)
      (w027093.w411859 ((T.w140027 Y q h).w430183 E'))
      (w027093.w207566 ((T.w140027 Y q h).w430183 E'))
      (w027093.w441609 T Y q h E')
      (w027093.w946031 T j hj Y q h E' w550553 w967991 w618255)
      (w828552.w817081 T hV hO w634891 j hj w512847)
      (lt_of_lt_of_le (w828552.w206568 T hV hcs j hj
        (w027093.w411859 T) (w027093.w207566 T)) hdim)
      (w828552.w817081 ((T.w140027 Y q h).w430183 E') hV' w494166 w586251 j w618255 hZ')
      (lt_of_lt_of_le (w828552.w206568 ((T.w140027 Y q h).w430183 E')
        hV' hcs' j w618255
        (w027093.w411859 ((T.w140027 Y q h).w430183 E'))
        (w027093.w207566 ((T.w140027 Y q h).w430183 E'))) w005108)
  · intro T hV hdim hO w634891 hj hcs Y q h w387345 hq E' w550553 w967991 hV' w005108 w494166 w586251 w618255 hcs' w512847 hZc
      hZ'
    have := w387345
    have w577773 : w027093.w411115 ((T.w140027 Y q h).w430183 E') j w618255 ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact w542191 n L hL hbc T j hj (w027093.w006557 T j hj)
      (w027093.w969189 T j hj) Y q h w387345 hq E' w618255
      (w027093.w060630 T j hj Y q h E' w618255 w967991)
      (w027093.w006557 ((T.w140027 Y q h).w430183 E') j w618255)
      (w027093.w969189 ((T.w140027 Y q h).w430183 E') j w618255)
      (hbc.w347998 T hV Y q h hq E' w550553 j hj w618255 w967991 hV' hO hZ')
      (hbc.w331175 T hV Y q h hq E' w550553 j hj w618255 w967991 hV' hO hZ')
      (w828552.w550687 T hV hO w634891 j hj w512847)
      (lt_of_lt_of_le (w828552.w206568 T hV hcs j hj
        (w027093.w006557 T j hj) (w027093.w969189 T j hj)) hdim)
      (w828552.w550687 ((T.w140027 Y q h).w430183 E') hV' w494166 w586251 j w618255 w577773)
      (lt_of_lt_of_le (w828552.w206568 ((T.w140027 Y q h).w430183 E')
        hV' hcs' j w618255
        (w027093.w006557 ((T.w140027 Y q h).w430183 E') j w618255)
        (w027093.w969189 ((T.w140027 Y q h).w430183 E') j w618255)) w005108)

theorem w501842
    (hres : w818840.{u})
    (w828552 : w676715 hres w901071)
    (hbc : w027093.w294255.{u})
    (hdt : w027093.w397748.{u})
    (n : ℕ) (L O : w015599.{u}) (hL : w715467 (fun d => d < n) L O) (j : ℕ) :
    w027093.w552164 n L j :=
  w924704 hres w828552 hbc hdt n L j
    (w402966 n L O hL)

theorem w688340 (hres : w818840.{u})
    (L : w015599.{u}) (j : ℕ)
    (w450383 : ∀ (T : w933046.{u}) (_hV : T.v225906) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.w011900 = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.w140027 Y q h).w430183 E').v225906 →
        (w185976 T.ideal T.mult).Nonempty →
        w185976 ((T.w140027 Y q h).w430183 E').ideal T.mult = ∅ →
        ∀ (B' : w129261 Y), B'.length = 0 →
          w543961 h B' (((w605563 hres).w645358 L j T).tow129261)) :
    w027093.w907867 hres L j :=
  { w329062 := w450383
    w523374 := fun X X' φ B' B hB' hB =>
      w523374 X X' φ B' B hB' hB
    w833448 := fun A B φ w975141 w131807 hs =>
      w909119 A B φ w975141 w131807 hs }

end w947660
