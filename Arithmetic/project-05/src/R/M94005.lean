import Mathlib
import R.M73586
import R.M98547
import R.M28711
import R.M40120
import R.M82921
import R.M97060
import R.M91027
import R.M53566
import R.M07460
import R.M47355
import R.M19847
import R.M99152
import R.M25883
import R.M31313
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w506919 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : w059955 q L) :
    w059955 (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [w992416] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact w321517.w561387 q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      w624375.v412612 q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti w271128
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti w271128
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [w581809, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [w581809, hsome i hi' t ht, w624375.w501692]

namespace w570236

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem w139657 (s : w570236 p I m E) :
    s.w468724 0 = s.tow129261.isoZero.hom ≫ p := by
  rw [w570236.w636240, w570236.w019596]

theorem w053102 (s : w570236 p I m E) (i : ℕ) :
    s.w468724 (i + 1) = s.tow129261.w058096 i ≫ s.w468724 i := by
  have h : s.tow129261.w058096 i ≫ s.tow129261.w011900 i
      = s.tow129261.w011900 (i + 1) := by
    rw [s.tow129261.w576399 i]
    exact s.tow129261.w258410 (Nat.le_succ i)
  rw [w570236.w636240, w570236.w636240, ← h, Category.assoc]

theorem w052950 (w966226 : w949953.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : T.v623521) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.v980632
      exact w458587 s.tow129261.isoZero.symm
  | succ n ih =>
      have hn : n < s.tow129261.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 n) := ih (le_of_lt hn)
      exact w090975 (s.tow129261.w836267 n hn)

end w570236

private theorem w930880 (w846563 : w949953.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : T.v623521) :
    ∀ i : ℕ, i ≤ s.tow129261.length →
      AlgebraicGeometry.Smooth (s.w468724 i) ∧ w059955 (s.w468724 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.w011900 := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [w570236.w139657]
        infer_instance
      · rw [w570236.w139657, s.boundary_zero]
        exact w506919 T.w011900 s.tow129261.isoZero T.boundary hT.w240350
  | succ n ih =>
      intro hn
      have hn' : n < s.tow129261.length := hn
      obtain ⟨w387345, w937731⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.w468724 n) := w387345
      have : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 (n + 1)) :=
        w570236.w052950 w846563 hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.tow129261.v482225 (n + 1)) := inferInstance
      have hπ := s.tow129261.w836267 n hn'
      have w459613 : w537593 (s.w468724 n) (s.tow129261.center n) (s.boundary n) := by
        rw [w570236.w636240]
        exact s.w164846 n hn'
      refine ⟨?_, ?_⟩
      · rw [w570236.w053102]
        exact w335140 w459613 hπ
      · rw [w570236.w053102, s.w014886 n hn']
        exact w183168 (s.w468724 n) (s.tow129261.w058096 n)
          (s.tow129261.center n) (s.boundary n) hπ w937731 w459613

namespace w570236

theorem w440928 (w846563 : w949953.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : T.v623521) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    AlgebraicGeometry.Smooth (s.w468724 i) :=
  (w930880 w846563 hT s i hi).1

theorem w958992 (w846563 : w949953.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : T.v623521) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    w059955 (s.w468724 i) (s.boundary i) :=
  (w930880 w846563 hT s i hi).2

theorem w923143 (w846563 : w949953.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : T.v623521) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    AlgebraicGeometry.Smooth (s.tow129261.w011900 i ≫ T.w011900) := by
  rw [← w570236.w636240]
  exact w440928 w846563 hT s i hi

theorem w400543 (w846563 : w949953.{u})
    {T : w933046.{u}} (hT : T.v225906) (s : T.v623521) (i : ℕ)
    (hi : i ≤ s.tow129261.length) :
    w059955 (s.tow129261.w011900 i ≫ T.w011900) (s.boundary i) := by
  rw [← w570236.w636240]
  exact w958992 w846563 hT s i hi

end w570236

def w896550 : Prop :=
  ∀ T : w933046.{u}, T.v225906 → ∀ (s : T.v623521) (i : ℕ), i ≤ s.tow129261.length →
    w217395 (s.tow129261.v482225 i) ≤ T.dim

namespace w933046

def v538031 (T : w933046.{u}) (s : T.v623521) (i : ℕ) : w933046.{u} where
  base := T.base
  instField := T.instField
  scheme := s.tow129261.v482225 i
  w011900 := s.w468724 i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem w548164 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).base = T.base := rfl

@[simp]
theorem w884994 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).scheme = s.tow129261.v482225 i := rfl

@[simp]
theorem w266078 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).w011900 = s.w468724 i := rfl

@[simp]
theorem w029100 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).ideal = s.ideal i := rfl

@[simp]
theorem w352947 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).mult = T.mult := rfl

@[simp]
theorem w180483 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).boundary = s.boundary i := rfl

@[simp]
theorem w463065 (T : w933046.{u}) (s : T.v623521) (i : ℕ) :
    (T.v538031 s i).dim = w217395 (s.tow129261.v482225 i) := rfl

theorem v225906.v538031 (w846563 : w949953.{u}) {T : w933046.{u}}
    (hT : T.v225906) (s : T.v623521) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    (T.v538031 s i).v225906 := by
  obtain ⟨w387345, w937731⟩ := w930880 w846563 hT s i hi
  have : AlgebraicGeometry.Smooth (s.w468724 i) := w387345
  have : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 i) :=
    w570236.w052950 w846563 hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.tow129261.v482225 i) := inferInstance
  refine
    { charZero := hT.charZero
      w921582 := ?_
      w388907 := w570236.w156816 w846563 hT s i hi
      one_le_mult := hT.one_le_mult
      w004176 := ?_
      smooth := w387345
      w240350 := w937731 }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.w468724 i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.w468724 i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem w277306 (hdim : w896550.{u}) {T : w933046.{u}} (hT : T.v225906)
    (s : T.v623521) (i : ℕ) (hi : i ≤ s.tow129261.length) :
    (T.v538031 s i).dim ≤ T.dim :=
  hdim T hT s i hi

end w933046

end w947660

end
