import Mathlib
import R.M73586
import R.M98547
import R.M40120
import R.M82921
import R.M86799
import R.M97060
import R.M19847
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w623319 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : w914489 p E (e.hom.base x₀)) :
    w914489 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.w196662
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have w502437 : AlgebraicGeometry.Etale c.map := c.w790410
  have w604058 : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine w418904
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.w876678, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t w571671 w268762
    exact h1 i (by simpa using hi) j (by simpa using hj) t w571671 w268762
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have w515234 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [w515234,
      w946488 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t w571671
    have hi' : i < E.length := by simpa using hi
    have key : w360251 ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (w774289 k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [w946488 e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t w571671, w624375.w165618, ← Scheme.IdealSheafData.comap_comp]
    have w515234 : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [w515234]
    exact key

theorem w861865 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : w059955 p E) :
    w059955 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, w167635⟩ := (w992416 p E).mp h
  refine (w992416 _ _).mpr
    ⟨?_, fun x₀ => w623319 p e E x₀ (w167635 (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine w426211 _ ?_
  intro x
  obtain ⟨U₀, w609518, n, c₀, a, w456038, w475049, w303567⟩ :=
    (w623319 p e E x (w167635 (e.hom.base x))).w196662
  refine ⟨U₀, w609518, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (w475049 i hi hai)
  · exact Or.inr ⟨t, w303567 i hi t hai⟩

namespace w165114

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem w412123 (s : w165114 p I E) :
    s.w455660 0 = s.tow129261.isoZero.hom ≫ p := by
  rw [w883308, w129261.w019596]

theorem w642510 (s : w165114 p I E) (i : ℕ) :
    s.w455660 (i + 1) = s.tow129261.w058096 i ≫ s.w455660 i := by
  rw [w883308, w883308, w129261.w576399, ← Category.assoc,
    w129261.w258410]

theorem w648523 [AlgebraicGeometry.Smooth p] (s : w165114 p I E) (i : ℕ)
    (hi : i ≤ s.tow129261.length) :
    AlgebraicGeometry.Smooth (s.w455660 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [w412123]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.tow129261.length := hi
    have := ih (le_of_lt hn)
    rw [w642510]
    exact w335140 (s.w862388 n hn)
      (s.tow129261.w836267 n hn)

theorem w958992 [AlgebraicGeometry.Smooth p] (s : w165114 p I E)
    (hE : w059955 p E)
    (hN : ∀ i, i ≤ s.tow129261.length → NoetherianSpace ↥(s.tow129261.v482225 i)) :
    ∀ i, i ≤ s.tow129261.length → w059955 (s.w455660 i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.tow129261.isoZero.hom) := by
      rw [s.boundary_zero, w129261.w019596]
    rw [hb, w412123]
    exact w861865 p s.tow129261.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.tow129261.length := hi
    have : NoetherianSpace ↥(s.tow129261.v482225 (n + 1)) := hN (n + 1) hi
    have key := w183168 (s.w455660 n)
      (s.tow129261.w058096 n) (s.tow129261.center n) (s.boundary n)
      (s.tow129261.w836267 n hn) (ih (le_of_lt hn))
      (s.w862388 n hn)
    rw [w642510, s.w728793 n hn]
    exact key

theorem w052950 [AlgebraicGeometry.IsNoetherian X] (s : w165114 p I E) (i : ℕ)
    (hi : i ≤ s.tow129261.length) :
    AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 i) :=
  w972076 s.tow129261 i hi

theorem w708461 [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : w165114 p I E) (hE : w059955 p E) :
    ∀ i, i ≤ s.tow129261.length → w059955 (s.w455660 i) (s.boundary i) := by
  refine w958992 s hE ?_
  intro i hi
  have := s.w052950 i hi
  infer_instance

end w165114

end w947660

end
