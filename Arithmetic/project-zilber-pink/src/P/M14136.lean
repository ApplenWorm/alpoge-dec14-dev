module
public import P.M59638
public import P.M18843
public import P.M58991
public import P.M79179
public import P.M47483
public import P.M44958
import P.M52114
import P.M80717
import P.M71103
import P.M88122
import P.M59505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086.w528661
open w357961 w357961.w080701 w903466 w883580.Field

section w877358
variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w247495 (y : w560912 𝔏) : v.w907786 (v.v885041 y) = 0 :=
  (v.w453492 y y).2.1

theorem w995829 (y y' : w560912 𝔏) : dist (v.v885041 y) (v.v885041 y') ≤ dist y y' :=
  (v.w453492 y y').1.trans (w560912.w473092 v.w136977 y y')

theorem w097118 {y : w560912 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : w032032 y.w219048 φ) :
    v.T.v992012 (v.v885041 y).pt.1 φ :=
  w778977.w037378 v hφ hy

theorem w855067 (hm : v296260 𝔏 = 1) (y : w560912 𝔏) (a : ℝ≥0) : w032032 (y.v311397 a).w219048 (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have w974735 : (y.v311397 a).v463997 ≤ a := by
    have hs : ∀ β, (y.v311397 a).step β ≤ (w560912.const (a : ℝ) : w560912 𝔏).step β := by
      intro β
      rw [w560912.w664324, w560912.w683294]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := w560912.w661957 hs
    rwa [w560912.w727818, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.v311397 a).v463997 := by
    have hs : ∀ β, (w560912.const (-(a : ℝ)) : w560912 𝔏).step β ≤ (y.v311397 a).step β := by
      intro β
      rw [w560912.w664324, w560912.w683294]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := w560912.w661957 hs
    rwa [w560912.w727818, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.v311397 a).v463997 ≤ -(a : ℝ) := by linarith
    rw [w560912.w219048, w560912.w328518, w560912.w664324, if_pos h1]
  · have h1 : ¬ β - -(y.v311397 a).v463997 ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.v311397 a).v463997 ≤ (a : ℝ) := by push_neg; linarith
    rw [w560912.w219048, w560912.w328518, w560912.w664324, if_neg h1, if_neg h2]

theorem w349107 {x : w560912 𝔏} (hx : w523772 x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.v311397 a) ≤ 4 * w225675 x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.w386026 (σ := w225675 x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.v311397 a) ^ 2 ≤ (4 * w225675 x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * w225675 x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.v311397 a)]

theorem w416348 {x : w560912 𝔏} (hx : w523772 x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.tow738040.X, v.w907786 n = 0 ∧ v.T.v992012 n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.v885041 x) ≤ 4 * w225675 x ^ 2 / a := by
  refine ⟨v.v885041 (x.v311397 a), w247495 v _, w097118 v (by positivity) (w855067 v.w136977 x a), ?_⟩
  calc dist (v.v885041 (x.v311397 a)) (v.v885041 x) ≤ dist (x.v311397 a) x := w995829 v _ _
    _ = dist x (x.v311397 a) := dist_comm _ _
    _ ≤ 4 * w225675 x ^ 2 / a := w349107 hx ha

end w877358

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w784768 {x : h.W.M.F} (hx : w950391 h x) : w523772 x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact w407632 (W := h.W) hy

theorem w666593 (p : v921748 L) {x : h.W.M.F} (hx : w950391 h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.v485645 p).T.tow738040.X, (h.v485645 p).w907786 n = 0 ∧ (h.v485645 p).T.v992012 n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.v485645 p).v885041 x) ≤ 4 * w225675 x ^ 2 / a :=
  w416348 (h.v485645 p) (w784768 h hx) ha

end Host

end w883580.Field.v690086.w528661
