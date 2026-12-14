module
public import P.M18644
public import P.M44548
public import P.M54925
public import P.M02299
public import P.M61883

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

theorem w056902 (w523976 : ∀ a, N.up.v008408 {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.v286093 p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (w702044 p)ˣ), (t : w702044 p) ^ p ^ D ≠ 1 →
      w357961.w560388.w623087 (w915879 N (C⁻¹ • y) ((t : w702044 p) ^ p ^ D : w702044 p)) (w287216 (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := w979443.w092650 htop hbot hfp
  exact ⟨C, hC, fun D t ht => w647296.w216052 w523976 hs D t ht⟩

end w920300.w047857
