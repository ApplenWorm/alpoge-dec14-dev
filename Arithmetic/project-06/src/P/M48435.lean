module
public import P.M89751
public import P.M90049
public import P.M08486

@[expose] public section

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V w439130.V.w618655 w439130.w056610.w637777

namespace w269567

theorem v837297 {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem w674360 {a : ℕ} {G : ℕ → ℕ} (hG : w733139 a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, w854558 g z (y l)) {x : K} (hx : w854558 g z x) : w854558 (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end w269567

theorem w590617 : w269567 := by
  intro a G G' w878374 g K _ _ n z z' w477261 hz' w583515
  have hG : w733139 a G := w878374.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := w477261
  have hb : IsTranscendenceBasis ℚ z' := w269567.v837297 hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, w854558 h z x → w854558 (G h) z' x := fun h hgh x hx =>
    w269567.w674360 hG hz hn hb (fun l => w968506 hgh (w583515 l)) hx
  have w808970 : ∀ l, w854558 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (w968506 (by omega) (w534333.w269567.w385598 z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from w878374.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => w968506 (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => w968506 (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have w420040 : h + 1 ≤ G (h + 1) := hG.w016201 1 (h + 1)
  have w266882 : w854558 (G (G (h + 1))) z x :=
    w269567.w674360 hG hb hn hb' (g := G (h + 1))
      (fun l => w968506 (hG.mono (by omega)) (w808970 l)) (w968506 (by omega) hx)
  have w974735 : h + 1 ≤ G h := by have := hG.v707039 h; omega
  exact w968506 ((hG.mono (hG.mono w974735)).trans (show G^[3] h ≤ G' h from w878374.le (by norm_num) le_rfl))
    w266882

end w439130.w777336
