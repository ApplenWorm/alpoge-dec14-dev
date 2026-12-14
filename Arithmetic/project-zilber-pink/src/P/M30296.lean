module
public import P.M73033
public import P.M33943
public import P.M10878
public import P.M04298
public import P.M67300
public import P.M26377
public import P.M62594

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : w131897 → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem w236393 (ha : w849085 n a) (hb : w849085 n b) : w849085 n (a + b) := by
  obtain ⟨w350689, ⟨A, hA⟩, w773225, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, w924906, w604278⟩ := hb
  refine ⟨fun m => (w350689 m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (w773225 m μ) (w924906 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, w604278 m hm, add_zero]

theorem w514141 (ha : w849085 n a) (hc : w849085 n c) (hb : w849085 n b) (he : w849085 n e)
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (w372404 S n a c E₁ E₂ v) (w372404 S n b e E₁ E₂ v) ^ 2 = w521941 p n a b + w521941 p n c e := by
  have hl := (w418397 (p := p) hE v).1
  have h1 := w369767.v206528 hl
  have h2 := w369767.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) => ((S.w152097 h1).2 _ (w616143 S (E := w339665 E₁ E₂ v) hx)).2
  have w971534 := fun {x : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) => ((S.w152097 h2).2 _ (w616143 S (E := w734374 E₁ E₂ v) hx)).2
  have hsum : w521195 (w255659 S n a (w339665 E₁ E₂ v) ⊞₂ w255659 S n b (w339665 E₁ E₂ v)) := by
    rw [← w890105 S ha hb h1]
    exact (w005909 S (w236393 ha hb)).w252960 _ h1
  obtain ⟨hd, -, -⟩ := w986775 (w369767.v255836 hl) ((w005909 S ha).w252960 _ h1) ((w005909 S hb).w252960 _ h1) hsum
    (fx ha) (fx hb) (w971534 hc) (w971534 he)
  simp only [w372404, w501155]
  rw [hd, w589569 S ha hb h1, w589569 S hc he h2]

end w883580.Cone.w307353
