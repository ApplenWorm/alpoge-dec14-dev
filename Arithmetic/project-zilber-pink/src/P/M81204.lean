module
public import P.M71284
public import P.M33838

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560

variable {K : Type} [Field K] {W : w058570 K} [W.IsDense] (I₀ : Finset v642603)

def w445844 (η : ℝ) (u : W.M.F) : Prop := dist u (w831599 (w886509 I₀) u) ≤ η

variable {I₀}

theorem w362553 {u : W.M.F} (hu : v050344 (w886509 I₀) u) : w445844 I₀ 0 u := by
  have hc := w140289 (X := W.M.F) (w886509 I₀)
  unfold w445844 w831599
  rw [w999090 (hc.1.w014900 hc.2) hu, dist_self]

theorem w445844.box {η η' : ℝ} {u u' : W.M.F} (hu : w445844 I₀ η u) (hu' : w445844 I₀ η' u') :
    w445844 I₀ (η + η') (u ⊞₂ u') := by
  have hc := w140289 (X := W.M.F) (w886509 I₀)
  have hC := hc.1.w014900 hc.2
  unfold w445844 at *
  calc dist (u ⊞₂ u') (w831599 (w886509 I₀) (u ⊞₂ u'))
      ≤ dist (u ⊞₂ u') (w831599 (w886509 I₀) u ⊞₂ w831599 (w886509 I₀) u') :=
        w655158 hC _ (hc.1.box _ (w441289 hC u) _ (w441289 hC u'))
    _ ≤ dist u (w831599 (w886509 I₀) u) + dist u' (w831599 (w886509 I₀) u') := w903466.w933315 _ _ _ _
    _ ≤ η + η' := add_le_add hu hu'

theorem w445844.smul {η : ℝ} {u : W.M.F} (hu : w445844 I₀ η u) (c : ℝ≥0) : w445844 I₀ (c * η) (c • u) := by
  have hc := w140289 (X := W.M.F) (w886509 I₀)
  have hC := hc.1.w014900 hc.2
  unfold w445844 at *
  calc dist (c • u) (w831599 (w886509 I₀) (c • u)) ≤ dist (c • u) (c • w831599 (w886509 I₀) u) :=
        w655158 hC _ (hc.1.smul c _ (w441289 hC u))
    _ = c * dist u (w831599 (w886509 I₀) u) := w903466.v039638 c _ _
    _ ≤ c * η := mul_le_mul_of_nonneg_left hu c.coe_nonneg

theorem w445844.mono {η η' : ℝ} {u : W.M.F} (hu : w445844 I₀ η u) (h : η ≤ η') : w445844 I₀ η' u :=
  le_trans hu h

variable {g : w328301}

theorem w276853 (hg : w205776 g (w886509 I₀) = w886509 I₀) : w560912.w880964 (w851296 W (w886509 I₀)) (g • w457746 W I₀) := by
  have h := w616543 (W := W) I₀
  have e : g • w851296 W (w886509 I₀) = w851296 W (w886509 I₀) := by rw [w700113 g (w063112.w977788 I₀), hg]
  unfold w560912.w880964 at *
  rw [← e, ← w497732, h, w834850]

theorem w207733 (hg : w205776 g (w886509 I₀) = w886509 I₀) {u : W.M.F} (hu : v050344 (w886509 I₀) u) :
    w478944 (w851296 W (w886509 I₀)) (g • w457746 W I₀) u := by
  have hl : w964890 I₀ u := hu.w658189 (w063112.w866709 I₀)
  have hp : w903466.w478944 (w851296 W (w886509 I₀)) (w457746 W I₀) u := w576953 hl
  have hu' : g • u = u := hu g hg
  have h2 : w530770 u (w457746 W I₀) = w530770 (g • u) (g • w457746 W I₀) := (w446982 g _ _).symm
  rw [hu'] at h2
  unfold w903466.w478944 at hp ⊢
  rw [← h2]
  exact hp

theorem w831633 (hg : w205776 g (w886509 I₀) = w886509 I₀) {u : W.M.F} (hu : v050344 (w886509 I₀) u) (θ : ℝ≥0) :
    u ⊞₂ θ • (g • w457746 W I₀) = g • (u ⊞₂ θ • w457746 W I₀) := by
  rw [w497732, hu g hg, smul_comm g θ (w457746 W I₀)]

theorem w560430 (hg : w205776 g (w886509 I₀) = w886509 I₀) {u : W.M.F} (hu : v050344 (w886509 I₀) u) (e : ℝ≥0) :
    (u ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) ⊞₂ (1 / 2 + e) • (g • w457746 W I₀) = u ⊞₂ e • (g • w457746 W I₀) := by
  have h : w851296 W (w886509 I₀) ⊞₂ g • w457746 W I₀ = 0 := w276853 hg
  have hpu := w207733 hg hu
  have hF : w903466.w478944 (w851296 W (w886509 I₀)) (g • w457746 W I₀) (w851296 W (w886509 I₀)) := w207733 hg (w866599 (w063112.w977788 I₀))
  have hx : w903466.w478944 (w851296 W (w886509 I₀)) (g • w457746 W I₀) (u ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) :=
    w478944.box h hpu (hF.smul _)
  have h1 := (w478944.w920465 h hpu 0 (1 / 2)).2
  rw [zero_add, w903466.v720974, w903466.w360789] at h1
  have h' : g • w457746 W I₀ ⊞₂ w851296 W (w886509 I₀) = 0 := by rw [w903466.w661912]; exact h
  have h2 := (w478944.w920465 h' hx.symm (1 / 2) e).1
  rw [← h2, h1]

end w883580
