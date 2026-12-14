module

public import P.M34018
public import P.M58930
import P.M21198

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701

section R
variable {p : ℕ} [Fact p.Prime]
theorem w083267 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hpos : 0 < w203314 (fun _ => a) (w070878 p) f g) :
    w689577 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      w689577 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  w086414.w777147 hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem w864151 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (w964486 N ω : ℝ) = N.card * ω - 2 ∧ (0 < w964486 N ω → v054334 N ω = id) := by
  have hd := w086414.w357106 N ω h₁ h₂
  refine ⟨hd, fun h0 => (w086414.w613601 N ω ?_).2⟩
  have hω : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith)]
  linarith [NNReal.coe_pos.2 h0]

theorem w942497 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (w964486 N ω : ℝ) = 4 - 3 * ω ∧ (0 < w964486 N ω → v054334 N ω = id) := by
  have hd := w086414.w355218 N ω h3 h₁ h₂
  refine ⟨hd, fun h0 => (w086414.w613601 N ω ?_).2⟩
  have hω : (1 : ℝ) ≤ ω := h₁
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith [NNReal.coe_pos.2 h0]

theorem w244521 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * w964486 N ω ≤ 3 * ω := by
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith [w086414.w922103 N ω h3 h]

theorem w287729 (hp : 7 ≤ p) (h : 0 < w964486 (w070878 p) ω) :
    v054334 (w070878 p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      v054334 (w070878 p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hc, hg, w573381⟩ := w086414.w876516 (w070878 p) ω h
  exact w573381 ▸ w083267 hp ha hc hg

end R

end w357961.w080701
