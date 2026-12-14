import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w301201 : w853172 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D w341762 hD
  subst w341762
  have hg : 2 ≤ w236986 k₀ F₀ := hD.w236986 ▸ hD.low.1
  have w590779 := sp.w382262 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).v382616 ν = (D.v382616 ν).map (φ i) := by
    filter_upwards [w019365 hσ D.Q (D.G ν 2), w019365 hσ D.Q (D.G ν S.n₀), w019365 hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      w019365 hσ D.Q (D.G ν S.n₁), w019365 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      w019365 hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.w140197 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (v359387.v509008 ((hD.cell ν).2.2 2 (w622321 _ _).1) j)] with i h1 h2 h3 h4 h5 w911673 h7 w376869 w004267
    simp only [← h7, (X i).hD, mul_one] at w376869
    simp only [w194980.v382616, w194980.push, v476208.map, h1, h2, h4, h5, w911673, w376869, h3, w004267]
    rfl
  filter_upwards [eventually_all.mpr hc, w019365 hσ D.Q' D.f, w019365 hσ D.Q₁ D.f₁, w574793 hσ hX D.Q, w574793 hσ hX D.Q',
    w574793 hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.w064923 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, w436134 sp hl hσ hX hD.w623496.1,
    w436134 sp hl hσ hX hD.w623496.2.1, w436134 sp hl hσ hX hD.w623496.2.2, w083750 sp hl hX,
    eventually_all.mpr fun ν => hl.const.v915263 (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.v915263 (hD.cell ν).2.1).and
      (hl.const.det ((D.v382616 ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (w590779 w).2 hg
      (by have := w073174 hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (w590779 S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (w590779 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.v665726] with i h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580 w306891 w299581 w643135 w164070
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).v952775 = D.v952775.map (φ i) := by
    simp only [w194980.v952775, v037641.map, funext h1]
    simp only [w194980.push, h2, h3, h4, h5, w911673]
  refine ⟨⟨hD.low, h7.trans hD.w236986, w376869.mpr hD.branch, ⟨w004267, w754179, w206190⟩, ?_, fun ν => ⟨h13 ν, ?_, w147580 ν⟩, ⟨w306891, w299581⟩,
    ?_⟩, hn⟩
  · have := hD.w253013
    simp only [w514595, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (w428469 ν).1 ((w428469 ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ w164070 w643135),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ w164070 w643135)⟩

end w439130.w893729.v999155
