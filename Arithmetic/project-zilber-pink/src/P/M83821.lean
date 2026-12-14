import P.M58639
import P.M89270
import P.M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w964983.P (w744003 w088943 v569334 w668820 w350410 w911733 v201174 E w156719 v879687)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x x' y v : w295602 D.n ℝ} {ξ : w295602 D.n ℂ}
variable (h : w775528 D l r τ B q)
include h
omit h in
theorem w775367 (k : w738794) : w684557 := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (w409063 D (w093127 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (v568754.w499379 D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := w441061 h k (w199037 (τ y))
  have w450000 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(v376252 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.w825404 (w595371 D y) x ^ p,
    w964983.P.w065635 ((v568754.w499379 D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((v568754.w499379 D).pow_mem f1 b)) (w410702 _) w450000 p, fun x hx => ?_⟩
  obtain ⟨ρ, w873201, -, n1, w570428⟩ := w079544 h hx hy
  have w253539 := (v458770 h hy).2.det_pos
  have w586492 := v424036 hy.1
  have w456038 := norm_pos_iff.2 (w450000 x hx.1)
  replace w570428 := congrArg (· ^ b) w570428
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast w873201.le, e, Real.rpow_natCast] at n1 w570428
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.w825404 (w595371 D y) x‖ ^ 2) ^ p * w570428 - (‖(τ x - w199037 (τ y)).det‖ ^ 2) ^ b * n1
variable (k : w738794) {𝒥 : w295602 D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.w750543 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
include k a
end w581521.w926680.R
