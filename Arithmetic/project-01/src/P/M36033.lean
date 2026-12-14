import P.M44601

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w524236

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem w912958 (t : v608917 p) (w : Matrix Bool A (v608917 p)) (α : Bool) (l : A) :
    (w019550 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [w019550, w771942, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem w449766 (t : v608917 p) {w : Matrix Bool A (v608917 p)} (hw : w012146 w) :
    w012146 (w019550 t w) := by
  unfold w012146 at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w912958] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem w930013 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : v608917 p) - (b : v608917 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (w080701.w702044 p) (a : ZMod p) = algebraMap (ZMod p) (w080701.w702044 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (w080701.w702044 p)).injective e'

end w524236

open w524236

theorem w669697 : w524236 := by
  intro w254772 w501723 w740395 w941219 w275426 p _ _ W n ζ ξ κ _ _ _ _ w736285 w686387 A _ _ Z w j k N c s w512847 hw hinj hunit
    hc0 hc1 hcle
  show dist (v568159 p (fun v => w910115 (N v : ZMod p)) (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j))
      (w356867 s)) ((∑ v, c v) • ξ Z (w019550 s w) (w685963 j)) ≤ √(2 * κ)
  have hframe : ∀ t : v608917 p, w012146 (w019550 t w) := fun t => w449766 t hw
  have w254702 : ∀ v, w225675 (ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) =
      w225675 (ξ Z (w019550 s w) (w685963 j)) := by
    intro v
    have h1 := (w501723 p W n ζ ξ κ w736285 Z (w019550 (N v : v608917 p) w) j w512847 (hframe _)).1
    have h2 := (w501723 p W n ζ ξ κ w736285 Z (w019550 s w) j w512847 (hframe s)).1
    exact (pow_left_inj₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, w731638⟩ := w501723 p W n ζ ξ κ w736285 Z (w019550 s w) j w512847 (hframe s)
  have w713276 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have w286148 := w254772 p W n ζ ξ κ w736285 Z w j (N 0) (N 1) s w512847 hw (w930013 w713276)
  have w048269 := w275426 p W k N (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) s hinj
  simp only [hc0, hc1, one_smul, w286148, w903466.w889675, w254702] at w048269
  rw [← Finset.sum_mul] at w048269
  have w459568 := w941219 p W n ζ ξ κ w736285 w686387 Z w j (k + 2) N c s w512847 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have w591984 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [w591984] at w459568
  rw [hsum]
  exact w740395 p W _ _ _ _ κ w459568 (by exact_mod_cast w048269) g2 w731638

end w439130.w906888.w565755.w569116
