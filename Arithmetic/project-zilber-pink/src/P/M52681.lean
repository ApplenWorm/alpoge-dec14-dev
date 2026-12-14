module
public import P.M25131
public import P.M83406

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701

namespace Ext.w396953
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem v598649 : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem w585549 (U : h.A.M.Sub Unit) : w322504.w553964 (h.ext Unit U) = w322504.w553964 U := by
  have h1 := h.w878645 (h.ext Unit U)
  rw [h.w196184, w322504.w476142] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast v598649 h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem v963669 : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.w196184, map_top]
  simp

theorem v211940 (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.w196184, h.w196184, h.w196184]
  exact (v747052.Sub.w110780 _ _)

def w236950 (y : h.A.M.F) : h.W.M.F :=
  w560912.v470658 (h.ext Unit) (fun U => w585549 h U) (v963669 h) y

theorem w753883 (x : w142571 v642603) (hx : x.v818032) : h.W.F x = w236950 h (h.A.F x) :=
  w560912.ext (funext fun a => by simp [w236950, w560912.w040377, h.w645920 x a hx])

theorem w543153 (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    w236950 h (y.v189190 δ θ hδ) = (w236950 h y).v189190 δ θ hδ :=
  w560912.ext (funext fun a => by simp [w236950, w560912.w040377, w560912.w722726])

theorem w993227 (y : h.A.M.F) (a : ℝ≥0) : w236950 h (y.v311397 a) = (w236950 h y).v311397 a :=
  w560912.w444383 _ _ _ a y

theorem w162958 {y : h.A.M.F} (hy : h.A.w152852 y) : h.w152852 (w236950 h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (w236950 h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [w236950, w560912.w040377]
    rw [this]; exact hy.1.image _
  · simp only [w236950, w560912.w040377]
    exact h.w997313 _ (hy.2 a)

theorem w274700 {y : h.A.M.F} (hy : h.A.w152852 y) : h.v319926 (w236950 h y) = h.deg.D y := by
  simp only [Ext.v319926, v622112.D, w236950, w560912.w040377]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.w243672 _ (hy.2 a))

theorem w358906 (y : h.A.M.F) : w225675 (w236950 h y) = w225675 y := by
  have h0 : w236950 h 0 = 0 := w560912.w200962 _ _ _
  unfold w225675
  rw [← h0]
  exact (w560912.w371787 _ _ _ (v211940 h)).dist_eq y 0

end Ext.w396953

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

open Ext.w396953 in
theorem w182349 (x : w142571 v642603) (hx : x.v818032) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.w152852 (((h.W.F x).v189190 δ θ hδ).v311397 a) ↔ h.A.w152852 (((h.A.F x).v189190 δ θ hδ).v311397 a)) ∧
      h.v319926 (((h.W.F x).v189190 δ θ hδ).v311397 a) = h.deg.D (((h.A.F x).v189190 δ θ hδ).v311397 a) := by
  have hA := (h.w727006.w780036 x δ θ hδ a hx).1
  have hE : ((h.W.F x).v189190 δ θ hδ).v311397 a = w236950 h.toExt (((h.A.F x).v189190 δ θ hδ).v311397 a) := by
    rw [w753883 h.toExt x hx, w993227, w543153]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => w162958 h.toExt hA⟩, w274700 h.toExt hA⟩

open Ext.w396953 in
theorem w211348 (x : w142571 v642603) (hx : x.v818032) : w225675 (h.W.F x) = w225675 (h.A.F x) := by
  rw [w753883 h.toExt x hx, w358906]

theorem w185357 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w626569 w809109 := by
  refine ⟨2000, fun w809109 hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, w774704⟩ := h.w182349 x hx hδ a
  obtain ⟨hA, hD⟩ := h.w727006.w780036 x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [w774704, h.w211348 x hx]
  have hn : 0 ≤ w225675 (h.A.F x) + δ := add_nonneg (w603083 _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end v166225

end w883580.Field
