module

public import P.M52442
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M51185
public import P.M94311
public import P.M96269
public import P.M09775

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (v645707 w623087 w169362)

namespace w122698

variable {p : ℕ} [Fact p.Prime]

theorem w935803 {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (w080701.w702044 p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : w080701.w702044 p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem w416043 {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (w080701.w702044 p)ˣ)
    (w : Matrix σ A (v608917 p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : w080701.w702044 p))) = w419834 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, w419834, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem w002208 {W : w080701.w630197 p} (u : (w357961.w560388.v879065 W.M)ˣ) :
    ∃ (Φ : W.M.tov747052.Hom W.M.tov747052) (hΦ : w322504.w289513 Φ), ∀ x, w169362 hΦ x = w357961.w560388.w287216 u • x := by
  obtain ⟨Φ, hΦ, app⟩ := w322504.w353791 u
  exact ⟨Φ, hΦ, fun x => w560912.ext (funext fun s => by rw [w357961.w560388.w465441, w357961.w560388.w769543, app])⟩

theorem w881325 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end w122698

open w122698 in
theorem w985189 : w122698 := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨w935803 l t, fun Z I τ _ _ L a w512847 hL => ⟨Z, w512847, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, w755041⟩ := rule.w208618 Z l w512847
  choose c hc using fun i => w755041 (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => w881325 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, w609280⟩ := w002208 (N.tor p D (w717125 D t))
  obtain ⟨Ψ, hΨ, w539238⟩ := w002208 (N.tor p D (w717125 D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [w539238, w609280, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [w609280, w416043]
    exact (hD.1 i).mono (hD.2 i)

end w920300.w296662.w565755.v249888
