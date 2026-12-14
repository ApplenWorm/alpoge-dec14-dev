module

public import P.M52442
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M51185
public import P.M13756
public import P.M96269
public import P.M80787
public import P.M94311

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w924238

variable {p : ℕ} [Fact p.Prime] {W : w080701.w630197 p} {n : ℕ}

theorem w101521 {σ B : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (v608917 p)} {g : Matrix B B (v608917 p)}
    (hL : w012146 L) (hg : IsUnit g.det) : w012146 (L * g) := by
  set r : v608917 p →+* w080701.w702044 p := WittVector.constantCoeff with hr
  have hu : IsUnit (g.map r) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simpa [RingHom.map_det] using hg.map r
  have hinj : LinearMap.ker (Matrix.vecMulLinear (g.map r)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (Matrix.vecMul_injective_of_isUnit hu)
  have key := hL.map' _ hinj
  unfold w012146
  convert key using 1
  ext α l
  simp only [Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Function.comp_apply, Matrix.map_apply]
  simp only [hr, ← WittVector.constantCoeff_apply, map_sum, map_mul]

theorem w785217 (x : W.M.F) : w169362 (w322504.w289513.v011996 W.M) x = x := w560912.ext (funext fun _ => rfl)

theorem w023657 {φ ψ : W.M.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ) (hψ : w322504.w289513 ψ) (x : W.M.F) :
    w169362 (hφ.comp hψ) x = w169362 hψ (w169362 hφ x) := w560912.ext (funext fun _ => rfl)

theorem w967119 (x : W.M.F) {c : ℝ} (hc : 0 ≤ c) : w623087 x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩

theorem w503970 {x y z : W.M.F} {c c' : ℝ} (h : w623087 x y c) (h' : w623087 y z c') : w623087 x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 (a - c)).trans_eq (congrArg z.step (by ring))),
    fun a => (h'.2 a).trans ((h.2 (a - c')).trans_eq (congrArg x.step (by ring)))⟩

theorem w188206 (ξ : w672285 W n) {B : Type} [Fintype B] [DecidableEq B] :
    w492574 ξ (1 : Matrix B B (v608917 p)) := by
  refine ⟨by simp, fun Z I τ _ _ L a w512847 _ => ⟨Z, w512847, fun ε hε => ?_⟩⟩
  refine ⟨v747052.Hom.v011996 _, v747052.Hom.v011996 _, w322504.w289513.v011996 W.M, w322504.w289513.v011996 W.M, fun y => by rw [w785217, w785217],
    fun i => ?_⟩
  rw [w785217, Matrix.mul_one]
  exact w967119 _ hε.le

theorem w520627 (ξ : w672285 W n) {B : Type} [Fintype B] [DecidableEq B] {g h : Matrix B B (v608917 p)}
    (hg : w492574 ξ g) (hh : w492574 ξ h) : w492574 ξ (g * h) := by
  refine ⟨by rw [Matrix.det_mul]; exact hg.1.mul hh.1, fun Z I τ _ _ L a w512847 hL => ?_⟩
  obtain ⟨w730869, w515585, w902915⟩ := hh.2 Z (fun i => L i * g) a w512847 (fun i => w101521 (hL i) hg.1)
  obtain ⟨w349106, w109029, w571971⟩ := hg.2 w730869 L a w515585 hL
  refine ⟨w349106, w109029, fun ε hε => ?_⟩
  obtain ⟨w025092, w747211, w332689, w107674, w523154, w760635⟩ := w902915 (ε / 2) (half_pos hε)
  obtain ⟨w147516, w379273, w482167, w787331, w320661, w651276⟩ := w571971 (ε / 2) (half_pos hε)
  refine ⟨w025092.comp w147516, w379273.comp w747211, w482167.comp w332689, w107674.comp w787331, fun y => ?_, fun i => ?_⟩
  · rw [w023657 w107674 w787331, w023657 w482167 w332689, w320661, w523154]
  · have step := w503970 ((w560388.w088271 w332689).2 (w651276 i)) (w760635 i)
    rw [add_halves, ← w023657 w482167 w332689, Matrix.mul_assoc] at step
    exact step

end w924238

theorem w852612 : w924238 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ B _ _
  exact ⟨w924238.w188206 ξ, fun _ _ hg hh => w924238.w520627 ξ hg hh⟩

end w920300.w296662.w565755.v249888
