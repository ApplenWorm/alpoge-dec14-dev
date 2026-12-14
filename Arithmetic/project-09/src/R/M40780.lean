import Mathlib
import R.M25534
import R.M61719
import R.M66304
import R.M97060
import R.M09307
import R.M29553
import R.M20108
import R.M10459
import R.M91027
import R.M00602
import R.M48496
import R.M10244
import R.M85815
import R.M51575
import R.M76172
import R.M03029
import R.M20737
import R.M41112
import R.M17238
import R.M28606
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M94005
import R.M45059
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w680377 (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def w124398 {X : Scheme.{u}} (d : w389887 X)
    (w160042 : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) w160042
    (fun n ih => w138317 (d.map n) (d.center n) ih) t

private theorem w518847 {X : Scheme.{u}} (d : w389887 X)
    (w160042 : (d.obj 0).IdealSheafData) (t : ℕ) :
    w124398 d w160042 (t + 1) =
      w138317 (d.map t) (d.center t) (w124398 d w160042 t) := rfl

private theorem w687958 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : w570236 p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.w014886 n (by omega)]
      simp
    omega

private theorem w405501 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : w570236 p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem w874157 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : w570236 p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      w138317 (S.w058096 n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.w014886 n hn
  have hlen : j < (List.map (w138317 (S.w058096 n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem w102066 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w027093.w411115 T j hj ^ T.mult * w027093.w006557 T j hj = T.ideal := by
  obtain ⟨J, w513829⟩ := w163476 T hV j hj
  have hex : w642662 (𝟙 T.scheme) (w027093.w411115 T j hj)
      = w027093.w411115 T j hj := by
    rw [w319826, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, w642662 (𝟙 T.scheme) (w027093.w411115 T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact w513829
  have h2 := w925659 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (w642662 (𝟙 T.scheme) (w027093.w411115 T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold w027093.w006557
  rw [hex, hA]
  exact h2

theorem w739092 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(w896909 ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  w199993 ι Z

namespace w376465

theorem w680255 {X : Scheme.{u}} (d : w389887 X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(w943695 d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [w389887.v161519]
      exact d.isoZero.hom_inv_id
    rw [w329641, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [w389887.w375097, Category.assoc]
    ext x
    rw [w434538]
    have hmem : x ∈ (↑((w943695 d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(w943695 d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.w987728
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end w376465

namespace w027093

theorem w629693 (T : w933046.{u}) (hV : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((w006557 T j hj).support : Set ↥T.scheme)
      ((w411115 T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have w036682 := w102066 T hV j hj
  have ha : 1 ≤ w900427 (w411115 T j hj) x :=
    (w723165 _ _).2 hx2
  have w917417 : 1 ≤ w900427 (w006557 T j hj) x :=
    (w723165 _ _).2 hx1
  have h3 : w900427 T.ideal x
      = (T.mult : ℕ∞) * w900427 (w411115 T j hj) x
        + w900427 (w006557 T j hj) x := by
    rw [← w036682, w539693 T.base T.w011900, w839362 T.base T.w011900]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * w900427 (w411115 T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * w900427 (w411115 T j hj) x := by gcongr
  have w471838 : (T.mult : ℕ∞) + 1 ≤ w900427 T.ideal x := by
    rw [h3]
    exact add_le_add hm w917417
  exact w680377 T.mult (le_trans w471838 (w472461 x))

private theorem w792161 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (w498602 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr)

private theorem w929405 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (w498602 (T.boundary.get ⟨j, hj⟩).subschemeι
    (w519411.w673309 s).tow389887 hres hno hpr)

private theorem w283864 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.w011900 = T.w011900 := by
  have h1 : (w663906 hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (w389887.v161519 _).trans (w792161 hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.w011900

private theorem w449219 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (w053637 T j hj I₀ E₀).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916) (n : ℕ) :
    (w663906 hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (w663906 hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (w663906 hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [w929405 hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((w663906 hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem w283993 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    (w119922 hres hno T j hj hb s hpr w062960).length = s.length + 1 := by
  have h1 : (w389887.w705578 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).length
      = s.length + 1 := by
    rw [w389887.w357920,
      w380489 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr]
  exact h1

private theorem w527202 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (n : ℕ) :
    (w119922 hres hno T j hj hb s hpr w062960).w058096 n =
      (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).map n :=
  w519411.w717568
    ((w389887.w705578 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w796055
      T.w011900 T.ideal T.mult T.boundary w062960) n

private theorem w275764 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (n : ℕ) :
    (w119922 hres hno T j hj hb s hpr w062960).center n =
      (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).center n :=
  w519411.w502449
    ((w389887.w705578 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w796055
      T.w011900 T.ideal T.mult T.boundary w062960) n

private theorem w206265 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    (w119922 hres hno T j hj hb s hpr w062960).w058096 0 = 𝟙 T.scheme := by
  rw [w527202 hres hno T j hj hb s hpr w062960 0, w389887.w991095]
  exact w792161 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr

private theorem w906117 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (n : ℕ) :
    (w119922 hres hno T j hj hb s hpr w062960).w058096 (n + 1) =
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).map n :=
  (w527202 hres hno T j hj hb s hpr w062960 (n + 1)).trans
    (w389887.w492542 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr) n)

private theorem w059565 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    (w119922 hres hno T j hj hb s hpr w062960).center 0 = w411115 T j hj :=
  (w275764 hres hno T j hj hb s hpr w062960 0).trans
    (w389887.w017171 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr))

private theorem w702437 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (n : ℕ) :
    (w119922 hres hno T j hj hb s hpr w062960).center (n + 1) =
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).center n :=
  (w275764 hres hno T j hj hb s hpr w062960 (n + 1)).trans
    (w389887.w004547 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr) n)

private theorem w960103 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    (w119922 hres hno T j hj hb s hpr w062960).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (w389887.w879913 (w411115 T j hj) hb
    (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr))

private theorem w042647 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) (n : ℕ) :
    (w119922 hres hno T j hj hb s hpr w062960).w468724 (n + 1) =
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj n ≫
        T.w011900 := by
  have h1 := w519411.w093766
    ((w389887.w705578 (w411115 T j hj) hb
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w796055
      T.w011900 T.ideal T.mult T.boundary w062960) (n + 1)
  have h2 := w389887.w643841 (w411115 T j hj) hb
    (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.w011900) h2)

private theorem w398778 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := w384252 hres hno T j hj hb s hpr w062960
  rw [w960103 hres hno T j hj hb s hpr w062960,
    w206265 hres hno T j hj hb s hpr w062960] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem w908867 (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((w119922 hres hno T j hj hb s hpr w062960).boundary i).length) :
    w208929 ((w119922 hres hno T j hj hb s hpr w062960).w468724 i)
      (((w119922 hres hno T j hj hb s hpr w062960).boundary i).get ⟨j, h⟩) := by
  have w013595 : (T.v538031 (w119922 hres hno T j hj hb s hpr w062960) i).v225906 :=
    w933046.v225906.v538031 w653086 hV
      (w119922 hres hno T j hj hb s hpr w062960) i
      (by rw [w283993 hres hno T j hj hb s hpr w062960]; omega)
  have h2 : j < (T.v538031 (w119922 hres hno T j hj hb s hpr w062960) i).boundary.length := by
    rw [w933046.w180483]
    exact h
  have h3 := w826036
    (T.v538031 (w119922 hres hno T j hj hb s hpr w062960) i) w013595 j h2
  rw [w933046.w266078] at h3
  exact h3

private theorem w227593
    (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((w119922 hres hno T j hj hb s hpr w062960).boundary (n + 1)).length,
        ((w119922 hres hno T j hj hb s hpr w062960).boundary (n + 1)).get ⟨j, h⟩ =
          w124398
            (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
            (w138317 (𝟙 T.scheme) (w411115 T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have w333658 : j < ((w119922 hres hno T j hj hb s hpr w062960).boundary 0).length :=
      lt_of_lt_of_le hj
        (w687958 (w119922 hres hno T j hj hb s hpr w062960) 0 (Nat.zero_le _))
    rw [w874157 (w119922 hres hno T j hj hb s hpr w062960) j 0
        (by rw [w283993 hres hno T j hj hb s hpr w062960]; omega) w333658 h,
      w405501 (w119922 hres hno T j hj hb s hpr w062960) j hj w333658,
      w960103 hres hno T j hj hb s hpr w062960,
      w206265 hres hno T j hj hb s hpr w062960,
      w059565 hres hno T j hj hb s hpr w062960]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((w119922 hres hno T j hj hb s hpr w062960).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (w687958 (w119922 hres hno T j hj hb s hpr w062960) (n + 1)
        (by rw [w283993 hres hno T j hj hb s hpr w062960]; omega))
    rw [w874157 (w119922 hres hno T j hj hb s hpr w062960) j (n + 1)
        (by rw [w283993 hres hno T j hj hb s hpr w062960]; omega) hn1 h,
      ih (by omega) hn1,
      w906117 hres hno T j hj hb s hpr w062960 n,
      w702437 hres hno T j hj hb s hpr w062960 n]
    rfl

private theorem w754950 (T : w933046.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (w410139 T j hj).v623521) :
    ∀ n, n ≤ s.length → ∀ y : ↥((w519411.w673309 s).obj n),
      y ∈ (↑((w519411.w673309 s).ideal n).support :
          Set ↥((w519411.w673309 s).obj n)) →
      (w519411.w673309 s).proj n y ∈
        (↑(w410139 T j hj).ideal.support : Set ↥(w410139 T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (w519411.w673309 s).ideal 0
        = (w410139 T j hj).ideal.comap (w519411.w673309 s).isoZero.hom :=
      (w519411.w673309 s).w263128
    rw [h1] at hy
    have h2 : (w519411.w673309 s).isoZero.hom y ∈
        (↑(w410139 T j hj).ideal.support : Set ↥(w410139 T j hj).scheme) :=
      Scheme.IdealSheafData.w987728.mp hy
    have h3 : (w519411.w673309 s).proj 0
        = (w519411.w673309 s).isoZero.hom :=
      (w519411.w673309 s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (w519411.w673309 s).length := by
      rw [w519411.w661809]
      omega
    have h2 := (w519411.w673309 s).w723795 n hn'
    have h1 : (1 : ℕ∞) ≤ w900427 ((w519411.w673309 s).ideal (n + 1)) y :=
      (w723165 _ _).2 hy
    have h5 : w900427 (w642662 ((w519411.w673309 s).map n)
            ((w519411.w673309 s).center n) ^ (w410139 T j hj).mult) y
          + w900427 ((w519411.w673309 s).ideal (n + 1)) y
        ≤ w900427 (w642662 ((w519411.w673309 s).map n)
            ((w519411.w673309 s).center n) ^ (w410139 T j hj).mult
            * (w519411.w673309 s).ideal (n + 1)) y := by
      apply w926251
    rw [h2] at h5
    have w911673 : (1 : ℕ∞) ≤ w900427 (((w519411.w673309 s).ideal n).comap
        ((w519411.w673309 s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((w519411.w673309 s).ideal n).comap
        ((w519411.w673309 s).map n)).support :
          Set ↥((w519411.w673309 s).obj (n + 1))) :=
      (w723165 _ _).1 w911673
    have w376869 : (w519411.w673309 s).map n y ∈
        (↑((w519411.w673309 s).ideal n).support :
          Set ↥((w519411.w673309 s).obj n)) :=
      Scheme.IdealSheafData.w987728.mp h7
    have w004267 := ih (by omega) _ w376869
    have w754179 : (w519411.w673309 s).proj (n + 1)
        = (w519411.w673309 s).map n ≫ (w519411.w673309 s).proj n :=
      (w519411.w673309 s).w375097 n
    rw [w754179]
    exact w004267

private theorem w867421
    (hres : w818840.{u})
    (hno : w662383.{u}) (T : w933046.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (w800715 : (w410139 T j hj).v225906)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (hcomp : ∀ t ≤ s.length,
      w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t ≫
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t =
        (w519411.w673309 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((w663906 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr).center n).support :
        Set ↥((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).obj n))
      (↑(w376465.w943695
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
          (w411115 T j hj) n).support :
        Set ↥((w663906 hres hno T j hj (w006557 T j hj)
          (w969189 T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [w774706 hres hno T j hj (w006557 T j hj)
    (w969189 T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (w519411.w673309 s).length := by
    rw [w519411.w661809]
    exact hn
  have w170545 := (w519411.w673309 s).w425098 n hn' hz
  rw [w995370] at w170545
  have hz2 : (1 : ℕ∞) ≤ w900427 ((w519411.w673309 s).ideal n) z :=
    le_trans (by exact_mod_cast w800715.one_le_mult) w170545
  have hzs : z ∈ (↑((w519411.w673309 s).ideal n).support :
      Set ↥((w519411.w673309 s).obj n)) :=
    (w723165 _ _).1 hz2
  have hw1 := w754950 T j hj s n (le_of_lt hn) z hzs
  have w503105 : (T.boundary.get ⟨j, hj⟩).subschemeι ((w519411.w673309 s).proj n z)
      ∈ (↑(w006557 T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.w987728.mp hw1
  have hsupp := w376465.w680255
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
      (w411115 T j hj) n
  rw [w449219 hres hno T j hj (w006557 T j hj)
    (w969189 T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(w217601 hres hno T j hj (w006557 T j hj)
        (w969189 T j hj) s hpr n ≫
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj n) ⁻¹'
      (↑(w411115 T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (w629693 T hV w472461 j hj)) w503105 hz'

theorem w126498 (hres : w818840.{u})
    (hno : w662383.{u}) (w545632 : w535376.{u})
    (T : w933046.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : w718279 (𝟙 T.scheme) (w411115 T j hj))
    (w800715 : (w410139 T j hj).v225906)
    (s : (w410139 T j hj).v623521)
    (hpr : (w519411.w673309 s).tow389887.w467916)
    (w062960 : (w389887.w705578 (w411115 T j hj) hb
        (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)).w817765
      T.w011900 T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t ≫
          (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t =
        (w519411.w673309 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      w208929 ((w119922 hres hno T j hj hb s hpr w062960).w468724 (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (w663906 hres hno T j hj (w006557 T j hj)
      (w969189 T j hj) s hpr).length :=
    le_of_eq (w380489 hres hno T j hj (w006557 T j hj)
      (w969189 T j hj) s hpr).symm
  have w298583 : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).obj t) := by
    intro t w654578
    have : AlgebraicGeometry.IsNoetherian
        ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).obj t) :=
      w792703 (T.boundary.get ⟨j, hj⟩).subschemeι
        (w519411.w673309 s).tow389887 hres hno hpr t
        (le_of_le_of_eq w654578 (w519411.w661809 s).symm)
    infer_instance
  have w387345 : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr).proj t ≫
        T.w011900) := by
    intro t w654578
    have h1 := w570236.w440928 w653086 hV
      (w119922 hres hno T j hj hb s hpr w062960) (t + 1)
      (by rw [w283993 hres hno T j hj hb s hpr w062960]; omega)
    rw [w042647 hres hno T j hj hb s hpr w062960 t] at h1
    exact h1
  intro t ht
  rw [w042647 hres hno T j hj hb s hpr w062960 t]
  refine w376465.w844455 T.w011900
    (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
    s.length hL w298583 w387345
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (w217601 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr n))
    (w124398
      (w663906 hres hno T j hj (w006557 T j hj) (w969189 T j hj) s hpr)
      (w138317 (𝟙 T.scheme) (w411115 T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (w411115 T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [w398778 hres hno T j hj hb s hpr w062960]
    exact (w981066.w652166 T hV j hj).symm
  · exact w981066.w086678 T hV j hj
  · intro n hn
    exact w149782 (T.boundary.get ⟨j, hj⟩).subschemeι
      (w519411.w673309 s).tow389887 hres hno hpr n
      (by rw [w519411.w661809]; exact hn)
  · intro n _
    exact w518847 _ _ n
  · rw [w283864 hres hno T j hj (w006557 T j hj)
      (w969189 T j hj) s hpr]
    exact w981066.w505489 T hV j hj
  · intro n hn
    have hlt : j < ((w119922 hres hno T j hj hb s hpr w062960).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (w687958 (w119922 hres hno T j hj hb s hpr w062960) (n + 1)
        (by rw [w283993 hres hno T j hj hb s hpr w062960]; omega))
    have h1 := w908867 hres hno T hV j hj hb s hpr w062960 (n + 1)
      (by omega) hlt
    rw [w227593 hres hno T j hj hb s hpr w062960 n hn hlt,
      w042647 hres hno T j hj hb s hpr w062960 n] at h1
    exact h1
  · intro n hn
    exact w867421 hres hno T hV w472461 j hj
      w800715 s hpr hcomp n hn

end w027093

end w947660

end
