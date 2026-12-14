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
  rw [T.w056433, neg_neg, w738040.w903916]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (w919496.strict.monotone inf_le_left))).symm

namespace w733841
variable (R : w733841 Q f) (hQ : w518198 Q) (hf : v602443 Q f) (hp : w478303 Q f) {x x' : w142571 N} {I
    : Finset N}
include hf hp

theorem w290361 (hx : Q x) (hx' : Q x') (h : w142571.w882850 I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.w857491 (-ϑ) (R.U x'))).toReal = w480239 (w142571.w368385 I x x') ϑ := by
  rw [R.w000566 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem v930172 (hx : Q x) (hx' : Q x') (h : w142571.w882850 I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = w142571.w368385 I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), w480239 1 r) := by
  have d0 : 0 ≤ w142571.w368385 I x x' := Real.sqrt_nonneg _
  have hd : w142571.w368385 I x' x = w142571.w368385 I x x' := by
    unfold w142571.w368385; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have w282760 : ∀ r, n.w282760 n' r + n'.w282760 n r = 2 * w480239 (w142571.w368385 I x x') r := fun r => by
    rw [R.T.w087294, R.T.w087294, e, e', R.w290361 hf hp hx hx' h, R.w290361 hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.w282760 n' r + n'.w282760 n r)) = _
  simp_rw [w282760]
  rw [MeasureTheory.integral_const_mul, w465743 d0]
  congr 1
  ring

include hQ
theorem w716514 (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.w857491 c (R.U x)) (R.T.w857491 φ R.T.o)).toReal = w480239 x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.w857491 φ R.T.o = R.T.w857491 c (R.T.w857491 (-(c - φ)) (R.U w142571.v665726)) := by
    rw [← v556251.w571527 _ _ o, R.U_zero]; congr 1; ring
  rw [e, v556251.w530617 _ (R.mem x hx) (R.T.w647272 _ _ o), R.w290361 hf hp hx hQ.zero
      hI.w742381,
    hI.w262073]

private theorem w660717 (hx : Q x) {ξ w005195 : ℝ} (h₀ : 0 < w005195) (le : w005195 ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.v563462 ξ)) (e' : n'.pt.1 = R.U (x.v563462 w005195)) : n' = w281695 v887503.o n (w005195 / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (v887503.o : R.T.X).pt.1 = R.U w142571.v665726 := (v747052.Sub.w972527 _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.v563462 y) →
      dist v887503.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), w480239 1
          r) := fun hy em => by
    rw [dist_comm, R.v930172 hf hp (hQ.scale hx hy) hQ.zero (hI.v563462 hy).w742381 em o,
      (hI.v563462 hy).w262073, (hQ.plus hx).w946668 hy]
  refine v767560.w626702 ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.v930172 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.w789513 h₀ hξ) e' e,
      hI.w846101 h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem w623520 (hx : Q x) {ξ w005195 : ℝ} (h₀ : 0 < w005195) (le : w005195 ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.w857491 (ξ * β) (R.U (x.v563462 ξ)) ≤ R.T.w857491 (w005195 * β) (R.U (x.v563462 w005195)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.w903584 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (v887503.w698889 v887503.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.w660717 hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((w529494.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.w857491 (-a) A :=
    fun a A => by rw [R.T.w056433, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (v887503.o : R.T.X).pt.1 = R.T.o from v747052.Sub.w972527 _,
    show w005195 / ξ * (ξ * β) = w005195 * β by field_simp,
    show -(-(1 - w005195 / ξ) * (ξ * β)) = (ξ - w005195) * β by field_simp] at key
  have o' := R.T.w647272 (-(w005195 * β)) _ o
  have w319812 := R.T.w647272 ((ξ - w005195) * β) _ mU
  have := (v556251.w369498 (w005195 * β) ((R.T.C Unit).inf_mem o' w319812) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [v556251.w328765 _ o' w319812, ← v556251.w571527 _ _ o, ← v556251.w571527 _ _ mU, add_neg_cancel,
      v556251.w033000 o,
    show w005195 * β + (ξ - w005195) * β = ξ * β by ring] at this

theorem w903863 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.w282760 (R.T.o ⊓ R.T.w857491 c (R.U x)) φ = w480239 x.norm (c - φ) - w480239 x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.w716514 hQ hf hp hx c 0
  rw [v556251.w033000 o, sub_zero] at h0
  rw [← v747052.Sub.w972527 R.T.o, v556251.w727309 (R.T.w647272 _ _ (R.mem x hx)) hφ, v747052.Sub.w972527,
    R.w716514 hQ hf hp hx, h0]
end w733841

end w357961
