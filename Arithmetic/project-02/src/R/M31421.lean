import Mathlib
import R.M38065
import R.M97060
import R.M89198
import R.M29553
import R.M20108
import R.M80962
import R.M91027
import R.M00602
import R.M10244
import R.M85815
import R.M33294
import R.M51575
import R.M76172
import R.M18104
import R.M19847
import R.M99152
import R.M95436
import R.M45287
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w027093

private theorem w022528 (T : w933046.{u}) (w699123 : T.w498137) (x : ↥T.scheme) :
    w900427 T.ideal x ≤ (T.mult : ℕ∞) := w699123 x

private theorem w924693 (T : w933046.{u})
    (h : AlgebraicGeometry.LocallyOfFiniteType T.w011900) (w634891 : T.w634298 h) :
    w308203 T.base T.w011900 T.ideal T.mult := w634891

private theorem w334762 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (I : X.IdealSheafData) {y : ↥Y} (hy : y ∈ (I.comap f).support) : f y ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap] at hy
  exact hy

private theorem w128384 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
        C₁ ≠ C₂ → Disjoint C₁ C₂ := by
  have := hV.charZero
  have := hV.w921582
  have := hV.smooth
  have w387345 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    ((w887372 T.w011900 (T.boundary.get ⟨j, hj⟩)).mp
      (w826036 T hV j hj)).2
  have h := w594767
  unfold w269286 at h
  exact h T.base _ _ w387345

private theorem w723715 (T : w933046.{u}) (hV : T.v225906) (j : ℕ)
    (hj : j < T.boundary.length) :
    w027093.w411115 T j hj ^ T.mult * w027093.w006557 T j hj = T.ideal := by
  have hex : ∃ B, w027093.w411115 T j hj ^ T.mult * B = T.ideal :=
    w163476 T hV j hj
  have h := w925659 T.ideal (w027093.w411115 T j hj) T.mult hex
  simpa [w027093.w006557, w102460,
    Scheme.IdealSheafData.comap_id] using h

theorem w449898 (T : w933046.{u}) (hV : T.v225906)
    (w699123 : T.w498137) (w634891 : T.w634298 hV.w921582) (j : ℕ)
    (hj : j < T.boundary.length) :
    w378854
      ((w027093.w006557 T j hj).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  have := hV.charZero
  have := hV.w921582
  have := hV.smooth
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    w984142 T hV j hj
  have w618006 : w027093.w411115 T j hj ^ T.mult *
      w027093.w006557 T j hj = T.ideal := w723715 T hV j hj
  have horder : ∀ x : ↥T.scheme, w900427 T.ideal x =
      (T.mult : ℕ∞) * w900427 (w027093.w411115 T j hj) x +
        w900427 (w027093.w006557 T j hj) x := by
    intro x
    rw [← w618006, w539693 T.base T.w011900, w839362 T.base T.w011900]
  rw [w027300]
  intro C hC hsub
  obtain ⟨x, hx⟩ := hC.1.1
  by_cases w869464 : ∀ y ∈ C, (T.boundary.get ⟨j, hj⟩).subschemeι y ∈ w185976 T.ideal T.mult
  · have hsep := w128384 T hV j hj
    have hcc : connectedComponent x ⊆ C :=
      w787834 hsep hC hx
    have w424068 : x ∈ w289966 T j hj := by
      intro z hz
      exact w869464 z (hcc hz)
    have hopen : IsOpen (w289966 T j hj) := w359232 T hV j hj
    have w005232 : IsClosed (w289966 T j hj) := w468945 T hV j hj
    have w344470 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (w027093.w411115 T j hj).support := by
      rw [w291922 T j hj hopen]
      have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
          ((w507003 (T.boundary.get ⟨j, hj⟩)
            ⟨w289966 T j hj, hopen⟩).support : Set ↥T.scheme) := by
        rw [w999010 _ _ w005232]
        exact ⟨x, w424068, rfl⟩
      exact hmem
    have w431031 : (T.boundary.get ⟨j, hj⟩).subschemeι x ∈
        (w027093.w006557 T j hj).support :=
      w334762 _ _ (hsub hx)
    have h1 : (1 : ℕ∞) ≤ w900427 (w027093.w006557 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (w723165 _ _).mpr w431031
    have h2 : (1 : ℕ∞) ≤ w900427 (w027093.w411115 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι x) :=
      (w723165 _ _).mpr w344470
    have h3 : (T.mult : ℕ∞) + 1 ≤ w900427 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
      calc (T.mult : ℕ∞) + 1 = (T.mult : ℕ∞) * 1 + 1 := by rw [mul_one]
        _ ≤ (T.mult : ℕ∞) * w900427 (w027093.w411115        T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) +
            w900427 (w027093.w006557 T j hj)
              ((T.boundary.get ⟨j, hj⟩).subschemeι x) := by
          gcongr
        _ = w900427 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) := (horder _).symm
    have h4 : w900427 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι x) ≤ (T.mult : ℕ∞) :=
      w022528 T w699123 _
    have h5 : (T.mult : ℕ∞) + 1 ≤ (T.mult : ℕ∞) := le_trans h3 h4
    have w911673 : T.mult + 1 ≤ T.mult := by exact_mod_cast h5
    omega
  · push Not at w869464
    obtain ⟨y, w567796, hy⟩ := w869464
    have hy0 : w900427 T.ideal ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := by
      rcases w583519 T.base T.w011900 T.ideal T.mult
        (w924693 T hV.w921582 w634891)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) with h | h
      · exact h
      · exact absurd ((w995370 T.ideal T.mult _).mpr h) hy
    have hle : w900427 (w027093.w006557 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) ≤ 0 := by
      rw [← hy0, horder]
      exact le_add_self
    have w632629 : w900427 (w027093.w006557 T j hj)
        ((T.boundary.get ⟨j, hj⟩).subschemeι y) = 0 := le_antisymm hle zero_le
    have hmem : (T.boundary.get ⟨j, hj⟩).subschemeι y ∈
        (w027093.w006557 T j hj).support :=
      w334762 _ _ (hsub w567796)
    rw [← w723165, w632629] at hmem
    simp at hmem

theorem w866300 (T : w933046.{u}) (hV : T.v225906)
    (w699123 : T.w498137) (w634891 : T.w634298 hV.w921582) (j : ℕ)
    (hj : j < T.boundary.length) (w880133 : w027093.w411115 T j hj ≠ ⊤) :
    (w027093.w410139 T j hj).v225906 := by
  have := hV.charZero
  have := hV.w921582
  have := hV.w004176
  have := hV.smooth
  have w387345 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) :=
    ((w887372 T.w011900 (T.boundary.get ⟨j, hj⟩)).mp
      (w826036 T hV j hj)).2
  have := w387345
  have w974165 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.w011900) := inferInstance
  exact
    { charZero := hV.charZero
      w921582 := w974165
      w388907 := w449898 T hV w699123 w634891 j hj
      one_le_mult := hV.one_le_mult
      w004176 := hqc
      smooth := w387345
      w240350 := w981066.w483688 T hV j hj }

end w027093

end w947660

end
