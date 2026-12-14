import P.M27608
import P.M22096
import P.M26915

set_option autoImplicit false
noncomputable section
namespace w056784.C.w144527
open w810138 Matrix Complex w810138.w468798.w102622 w299695.P.M
open w810138.w468798 (w541248 sym w624951)
open w299695.P (w217210 w043594 w942729 w337609)
variable {g : ℕ}

def w446746 (u : w217210 g) : w541248 g × w217210 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => v734540 u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem w700744 (u : w217210 g) (p : w541248 g × w217210 g) : w446746 u p = v734540 u p.1 + u ⬝ᵥ p.2 := rfl
theorem w042720 (u : w217210 g) : ‖w446746 u‖ ≤ ‖v734540 u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [w700744, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((v734540 u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((w813733 _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem w482889 : w144527 := by
  intro g Λ a b F p hΛ hF hp
  have w055576 : w043594 fun u : w217210 g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    w587695 (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact w551843 u
  obtain ⟨r, hr, s⟩ := w569409 a b hΛ (w689460 (w689460 hF (w203421 p.2 fun _ => le_rfl)) w055576) hp
  have m0 := lt_min hr one_pos
  obtain ⟨w456038, w475049⟩ := w810138.w468798.w211896 _ _ (fun n => F (w321856 (w916375 Λ a n)) * ex (w321856 (w916375 Λ a n) ⬝ᵥ w321856 b))
    (fun n => w446746 (w321856 (w916375 Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize w321856 (w916375 Λ a n) = u
      have k : min r 1 * ‖w446746 u‖ ≤ r * ‖v734540 u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖v734540 u‖ + g * ‖u‖) := by gcongr; exact w042720 u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, w700744, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ w321856 b)‖ * Real.exp ((v734540 u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖v734540 u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : w541248 g × w217210 g => w942729 Λ a b (fun u => F u * w337609 p.2 u) p.1) =
      fun y => ∑' n, F (w321856 (w916375 Λ a n)) * ex (w321856 (w916375 Λ a n) ⬝ᵥ w321856 b) * exp (w446746 (w321856 (w916375 Λ a n)) y) := funext fun y => by
    rw [w546506]; exact tsum_congr fun n => by simp only [w337609, w700744, exp_add]; ring
  rw [e]
  refine ⟨w456038, fun ξ => ?_⟩
  rw [← (w475049 ξ).tsum_eq, w546506]
  exact tsum_congr fun n => by simp only [w337609, w700744, exp_add, w876608 _ ξ.1]; ring

end w056784.C.w144527
