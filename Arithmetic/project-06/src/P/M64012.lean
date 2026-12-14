module

public import P.M70853
import P.M82066
import P.M69555

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open v767560

variable {N : Type} [w855532 N] [DecidableEq N] {Q : w142571 N → Prop} {f : w473935 N}

theorem v556251.w087294 (T : v556251) (F G : T.X) (r : ℝ) :
    v887503.w282760 F G r = (T.rel F.pt.1 (T.w857491 (-r) G.pt.1)).toReal := by
  rw [v556251.w377411 F.pt.2 (v556251.w366062 _ G.pt.2), v887503.w282760, w919496.w759258, T.w056433, neg_neg]
  rfl

namespace w733841
variable (R : w733841 Q f) (hQ : w518198 Q) (hf : v602443 Q f) (hp : w478303 Q f) {x x' : w142571 N} {I : Finset N}
include hf hp

theorem w290361 (hx : Q x) (hx' : Q x') (h : w142571.w882850 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.w857491 (-ϑ) (R.U x'))).toReal = w480239 (w142571.w368385 I x x') ϑ := by
  rw [R.w000566 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem v930172 (hx : Q x) (hx' : Q x') (h : w142571.w882850 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = w142571.w368385 I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), w480239 1 r) := by
  have comm : w142571.w368385 I x' x = w142571.w368385 I x x' := by simp only [w142571.w368385, sub_sq_comm]
  have hd : 0 ≤ w142571.w368385 I x x' := Real.sqrt_nonneg _
  simp only [v887503.w299754, v556251.w087294, e, e', R.w290361 hf hp hx hx' h, R.w290361 hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, w465743 hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring

include hQ
theorem w716514 (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.w857491 c (R.U x)) (R.T.w857491 φ R.T.o)).toReal = w480239 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.w262073, ← R.w290361 hf hp hx hQ.zero hI.w742381,
    ← v556251.w530617 c (R.mem x hx) (R.T.w647272 _ _ ho), ← v556251.w571527 _ _ ho, R.U_zero, neg_sub, add_sub_cancel]

private theorem w660717 (hx : Q x) {ξ w005195 : ℝ} (h₀ : 0 < w005195) (le : w005195 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.v563462 ξ)) (e' : n'.pt.1 = R.U (x.v563462 w005195)) : n' = w281695 v887503.o n (w005195 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have w430807 : (v887503.o : R.T.X).pt.1 = R.U w142571.v665726 := (v747052.Sub.w972527 _).trans R.U_zero.symm
  have base : ∀ {η : ℝ} (_ : 0 < η) {m : R.T.X} (_ : m.pt.1 = R.U (x.v563462 η)),
      dist v887503.o m = η * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), w480239 1 r) := fun hη _ em => by
    rw [dist_comm, R.v930172 hf hp (hQ.scale hx hη) hQ.zero (hI.v563462 hη).w742381 em w430807,
      (hI.v563462 hη).w262073, (hQ.plus hx).w946668 hη]
  refine w626702 ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.v930172 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.w789513 h₀ hξ) e' e, hI.w846101 h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp

theorem w623520 (hx : Q x) {ξ w005195 : ℝ} (h₀ : 0 < w005195) (le : w005195 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.w857491 (ξ * β) (R.U (x.v563462 ξ)) ≤ R.T.w857491 (w005195 * β) (R.U (x.v563462 w005195)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη : 0 < η) => R.w903584 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (v887503.w698889 v887503.o n (τ := w005195 / ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.w660717 hQ hf hp hx h₀ le e e'] at term
  have w356441 := (w529494.shift (-(w005195 * β))).monotone term
  rw [OrderIso.map_inf, ← w529494.shift_add, ← w529494.shift_add,
    show -(w005195 * β) + w005195 / ξ * (ξ * β) = 0 by field_simp; ring,
    show -(w005195 * β) + -(1 - w005195 / ξ) * (ξ * β) = -(ξ * β) by field_simp; ring, w529494.w535229] at w356441
  rw [← e, ← e', R.T.w056433, R.T.w056433, ← v747052.Sub.w972527 R.T.o]
  exact w356441

theorem w903863 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.w282760 (R.T.o ⊓ R.T.w857491 c (R.U x)) φ = w480239 x.norm (c - φ) - w480239 x.norm c := by
  have e := v556251.w727309 (R.T.w647272 c _ (R.mem x hx)) hφ
  have e₀ := R.w716514 hQ hf hp hx c 0
  rw [v556251.w033000 (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [v747052.Sub.w972527, R.w716514 hQ hf hp hx, e₀] at e
end w733841

end w357961
