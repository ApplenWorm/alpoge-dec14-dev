module

public import P.M82139

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ} {D : v873289 W} {η l : ℝ} {G : w583508 W j}

structure w787681.Lift (O : w787681 D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : w583508 W (j + 1)) : Prop where
  w740982 : w485894 p γ
  w228972 : w762319 q
  le : Le q fun E => ϱ • w851296 W E
  w552201 : ∀ L, w369767 L → w530770 (q L) (G.up (j + 1) L) = ϱ * (j * v489123 η)
  w779923 : O.w779923 (q (w864189 (v663444 0))) = ϱ • O.G' (v663444 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  w305471 : ∀ L, w369767 L → w623087 (w532075 W (j + 1) L) (q L) (v201174 D η l j ϱ γ L)

end w357961.w534253.w357961.w080701
