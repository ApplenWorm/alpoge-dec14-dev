module
public import P.M44548
public import P.M59505
public import P.M44948

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w821227
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} {N : w816164 M}

theorem w854117 {D : ℕ} {c : ℝ} {y : M.F} (h : N.v286093 p D c y) (A : ℝ≥0) :
    N.v286093 p D (max c 0) (y.v311397 A) := by
  intro f hf hper a
  have hs := (h.mono (le_max_left c 0)) f hf hper
  have h0 : 0 ≤ max c 0 / (p : ℝ) ^ D := div_nonneg (le_max_right c 0) (pow_nonneg (Nat.cast_nonneg p) D)
  rw [w560912.w664324, w560912.w664324]
  split_ifs <;> first
    | exact le_top
    | exact hs a
    | exact (v747052.Sub.w257148 _).le.trans bot_le
    | (exfalso; linarith)

theorem w359582 (u : (v879065 M)ˣ) (A : ℝ≥0) (y : M.F) :
    w287216 u • y.v311397 A = (w287216 u • y).v311397 A := by
  refine w560912.ext (funext fun a => ?_)
  rw [w033884.w927538, w560912.w664324, w560912.w664324, w033884.w927538]
  split_ifs <;> first
    | rfl
    | exact OrderIso.map_top _
    | exact OrderIso.map_bot _

theorem w595428 {L : Type} [w694147 L] {x y : w560912 L} {c : ℝ} (hc : 0 ≤ c) (h : w623087 x y c)
    (A : ℝ≥0) : w623087 (x.v311397 A) (y.v311397 A) c := by
  have key : ∀ {z w : w560912 L}, (∀ a, z.step a ≤ w.step (a - c)) →
      ∀ a, (z.v311397 A).step a ≤ (w.v311397 A).step (a - c) := by
    intro z w hzw a
    rw [w560912.w664324, w560912.w664324]
    split_ifs <;> first
      | exact le_top
      | exact bot_le
      | exact hzw a
      | (exfalso; linarith)
  exact ⟨key h.1, key h.2⟩

end w920300.w047857.w821227
