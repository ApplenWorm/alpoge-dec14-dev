import Mathlib
import R.M73586
import R.M61719
import R.M97060
import R.M29553
import R.M55916
import R.M99909
import R.M80962
import R.M91027
import R.M30102
import R.M49351
import R.M37858
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

namespace w985504

private theorem w411301 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : w570236 p I₁ m₁ E₁)
    (s₂ : w570236 p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.tow129261 = s₂.tow129261 := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem w052956 {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have w441061 : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [w441061, ← w889211 (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem w829861 (w660186 : w938805.w223084.{u}) (T : w933046.{u}) (s : T.v623521)
    (i : ℕ) (hi : i < s.length) (J : (s.v482225 i).IdealSheafData)
    (w513829 : (((s.center i).support : Set ↥(s.v482225 i))) ⊆ ((J.support : Set ↥(s.v482225 i)))) :
    J ≤ s.center i :=
  w660186.w573490 T.base (s.v482225 i) (s.w011900 i ≫ T.w011900) (s.center i)
    (s.w402044 i hi) J w513829

theorem w504585
    (w660186 : w938805.w223084.{u})
    (P : ℕ → Prop) (w532139 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : w015599.{u}) (hspec : w883508 P 0 A B)
    (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900, T.w634298 hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.w011900 = q)
    (hcov : w185976 T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.w140027 V q ψ).v225906 ∧
      w095652 ψ (A (T.w140027 V q ψ)).tow129261 (A T).tow129261 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hV.w921582
  have : AlgebraicGeometry.QuasiCompact T.w011900 := hV.w004176
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.v980632
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have w497603 : (T.w140027 V q ψ).v225906 := w660186.w358637 T hV V q ψ hcomp
  have w012129 : AlgebraicGeometry.LocallyOfFiniteType q := w497603.w921582
  have w903384 : T.w498137 := (T.w078772).2 hO
  have hP' : P (T.w140027 V q ψ).dim := by
    refine w532139 _ _ ?_ hP
    exact w660186.w535270 V T.scheme ψ hV.w658591
  have w494166 : (T.w140027 V q ψ).w498137 := by
    rw [w933046.w078772]
    intro x
    exact le_of_eq_of_le (w682443 T.base T.w011900 ψ T.ideal x) (hO _)
  have w634891 : w308203 T.base T.w011900 T.ideal T.mult := hD hft
  have w586251 : w308203 T.base q (T.ideal.comap ψ) T.mult :=
    w660186.w167590 T hV V q ψ hcomp w634891
  have hD' : ∀ w567387 : AlgebraicGeometry.LocallyOfFiniteType (T.w140027 V q ψ).w011900,
      (T.w140027 V q ψ).w634298 w567387 := fun _ => w586251
  have hj' : 0 < (T.w140027 V q ψ).boundary.length := by
    simpa [w933046.w970315] using hlen
  have w275348 : w543961 ψ (A (T.w140027 V q ψ)).tow129261 (A T).tow129261 :=
    hspec.w377132 T hV hP w903384 (hD _) hlen V q ψ hcomp w497603 hP' w494166 (hD' _) hj'
  refine ⟨w497603, w660186.w414253 V T.scheme ψ _ _ w275348 ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP w903384 (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (w660186.w594257 T hV (A T) i hi x hx)

theorem w627862
    (w660186 : w938805.w223084.{u})
    (P : ℕ → Prop) (w532139 : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : w015599.{u}) (hspec : w883508 P 0 A B)
    (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900, T.w634298 hft)
    (w006444 : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w829169 T.base T.w011900 T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (w700477 : T.boundary = H₁ :: N)
    (hV₂ : (T.w430183 (H₂ :: N)).v225906)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w636910 T.base T.w011900 T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.w011900],
      w636910 T.base T.w011900 T.ideal T.mult H₂) :
    (A T).tow129261.v472058 (A (T.w430183 (H₂ :: N))).tow129261 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900 := hV.w921582
  have : AlgebraicGeometry.QuasiCompact T.w011900 := hV.w004176
  have : AlgebraicGeometry.Smooth T.w011900 := hV.smooth
  have w710292 : w059955 T.w011900 (H₁ :: N) := by
    rw [← w700477]; exact hV.w240350
  have w512207 : w059955 T.w011900 (H₂ :: N) := hV₂.w240350
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, w012129, w615254, w345841, w574456, hidl, w803135, hNN, hmax⟩ :=
    w660186.w222066 T.base T.scheme T.w011900 T.ideal T.mult hV.one_le_mult w006444 hO
      N H₁ H₂ w710292 w512207 hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.w011900) := hqc
  have w969636 : ψ₂ ≫ (T.w430183 (H₂ :: N)).w011900 = ψ₁ ≫ T.w011900 := w615254.symm
  obtain ⟨w103151, w649383⟩ :=
    w504585 w660186 P w532139 A B hspec T hV hP hO hD
      (by simp [w700477]) V (ψ₁ ≫ T.w011900) ψ₁ hψ₁ hqc rfl w345841
  obtain ⟨w834325, w429093⟩ :=
    w504585 w660186 P w532139 A B hspec (T.w430183 (H₂ :: N)) hV₂
      (by rw [w933046.w137929]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [w933046.w893200])
      V (ψ₁ ≫ T.w011900) ψ₂ hψ₂ hqc w969636 w574456
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.w011900) := w103151.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.w011900) := w012129
  have w647777 : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [w700477]
    simp only [List.map_cons]
    rw [w803135, hNN]
  have w414016 : T.w140027 V (ψ₁ ≫ T.w011900) ψ₁
      = (T.w430183 (H₂ :: N)).w140027 V (ψ₁ ≫ T.w011900) ψ₂ := by
    show w933046.mk T.base V (ψ₁ ≫ T.w011900) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = w933046.mk T.base V (ψ₁ ≫ T.w011900) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, w647777]
  have w404953 : (A (T.w140027 V (ψ₁ ≫ T.w011900) ψ₁)).tow129261
      = (A ((T.w430183 (H₂ :: N)).w140027 V (ψ₁ ≫ T.w011900) ψ₂)).tow129261 :=
    w411301 _ _ hidl rfl w647777 (congr_arg_heq A w414016)
  rw [← w404953] at w429093
  obtain ⟨c, hc0, w452743, hcle⟩ :=
    w660186.w834672 T.base V (ψ₁ ≫ T.w011900) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.w140027 V (ψ₁ ≫ T.w011900) ψ₁))
      (fun i hi => w660186.w869912 (T.w140027 V (ψ₁ ≫ T.w011900) ψ₁) w103151
        (A (T.w140027 V (ψ₁ ≫ T.w011900) ψ₁)) i hi)
      (fun i hi J w513829 => w829861 w660186 (T.w140027 V (ψ₁ ≫ T.w011900) ψ₁)
        (A (T.w140027 V (ψ₁ ≫ T.w011900) ψ₁)) i hi J w513829)
  refine w129261.w083375 (A T).tow129261
    (A (T.w430183 (H₂ :: N))).tow129261 w660186.w669950 w649383 w429093 ?_ ?_ ?_ ?_ c ?_ w452743 hcle
  · intro i hi x hx
    exact w345841 (w660186.w594257 T hV (A T) i hi x hx)
  · intro i hi x hx
    exact w574456 (w660186.w594257 (T.w430183 (H₂ :: N)) hV₂
      (A (T.w430183 (H₂ :: N))) i hi x hx)
  · intro i hi J w513829
    exact w829861 w660186 T (A T) i hi J (SetLike.coe_subset_coe.mpr w513829)
  · intro i hi J w513829
    exact w829861 w660186 (T.w430183 (H₂ :: N)) (A (T.w430183 (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr w513829)
  · rw [hc0]
    exact w052956 _ _ ψ₁ ψ₂ hmax

end w985504

end w947660
