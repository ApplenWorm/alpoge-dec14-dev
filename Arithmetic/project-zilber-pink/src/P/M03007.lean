import P.M02216
import P.M01083

set_option autoImplicit false
noncomputable section
namespace w810138.w954241
open Matrix Complex w810138.w527224 w810138.w994896

theorem w334180 {g h : ℕ} (h0 : 0 < h) {τ : w300491 g} (hτ : τ ∈ w499241 g) (a b c d y : v574918 g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (w259060 h τ a * w259060 h τ b * w259060 h τ c * w259060 h τ d) =
    ∑ m : w613553 g → Fin 2, w977481 h (4 * h ^ 2 * 0 + 2 * h * v657442 y (v229546 m)) * (w259060 h τ (a + y + (h : ℤ) • v229546 m) *
      w259060 h τ (b + y + (h : ℤ) • v229546 m) * w259060 h τ (c + y + (h : ℤ) • v229546 m) * w259060 h τ (d + y + (h : ℤ) • v229546 m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, w259060 h τ a = w864701 τ ((2 * h : ℂ)⁻¹ • w684624 a) := fun a => (w447723 τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : v574918 g, (2 * h : ℂ)⁻¹ • w684624 (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • w684624 a + (2 : ℂ)⁻¹ • w684624 m := fun a m => by
    rw [map_add, w959317, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [w404077 hτ (y := (2 * h : ℂ)⁻¹ • w684624 y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [w201544, w060525, w977481]; congr 1; push_cast; field_simp; ring

theorem w574779 {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, w977481 h n = w882505 (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, w977481, w882505, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end w810138.w954241

namespace w299695.U.w299484
open w810138 w810138.w527224 w810138.w954241

theorem w765667 : w299484 := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have w085608 : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (w456816 τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos w085608 t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : w529675 g (2 * h)), w814753 (2 * h) τ c = w259060 h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (w456816 τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : v574918 g, ∃ (r : w529675 g (2 * h)) (n : v574918 g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : v574918 g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • v229546 m)
  choose k hk using w574779 h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * v657442 a (v229546 m)) + k (4 * h ^ 2 * v458770 (n m) + 2 * h * v657442 (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 w085608⟩, fun τ hτ => ?_⟩
  have S := (w558434 g h h0 τ hτ).1
  have := w334180 h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.w443008, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show w259060 h τ ((h : ℤ) • v229546 m) = w814753 (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 w085608⟩ from congrArg (w456816 τ) (funext fun i => by
      simp only [v229546, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end w299695.U.w299484
