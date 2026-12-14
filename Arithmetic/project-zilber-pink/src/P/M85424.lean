import P.M24030
import P.M58041
import P.M15217
import P.M42530
import P.M35633
import P.M47933

set_option autoImplicit false

namespace w606751
open NumberField Module w439130 w439130.V w439130.V.w618655 w439130.w906888 w439130.w906888.w487073
open w351061 (w719260)

theorem w668787 {G : ℕ → ℕ} (h : w767388 G) (b : ℕ) : G b ≤ G^[99] b :=
  (Function.id_le_iterate_of_id_le (f := G) (fun a => ((Nat.le_add_right a 2).trans
    (Nat.le_self_pow (by omega) _)).trans (h.2 a)) 98 (G b)).trans_eq (Function.iterate_succ_apply G 98 b).symm

theorem w938964 {G : ℕ → ℕ} (h : w767388 G) : w767388 G^[99] := ⟨h.1.iterate 99, fun b => (h.2 b).trans (w668787 h b)⟩

theorem w811623 {E G : ℕ → ℕ} (h : v819083.w842224 E) (le : ∀ g, E g ≤ G g) : w451509.w338281 G :=
  fun g σ ν κ _ _ _ _ _ ρ p q h1 h2 h3 F _ _ x v u v' h4 h5 w911673 =>
    have k : g ≤ 2 ^ 2 ^ g := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    (h g σ ν κ ρ p q h1 (fun i => ⟨(h2 i).1.trans k, (h2 i).2.trans (Nat.pow_le_pow_right two_pos k)⟩) h3 F x v u v'
      h4 h5 w911673).imp
      (fun ⟨H, a, b, c⟩ => ⟨H, a, ⟨b.1.trans (le g), b.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, c⟩)
      fun e a b ha hb => (e a b ha hb).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((w857439 F).2.1 _ _ (le g)) (Nat.cast_nonneg _)))

theorem w324983 {E G : ℕ → ℕ} (h : v819083.w842224 E) (hG : w767388 G) (le : ∀ g, E g ≤ G g) :
    w451509.w299671 ((G^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99] :=
  w451509.w785298 w857439 _ _ ⟨w938964 (w938964 hG), fun _ => le_rfl⟩
    (w451509.w942175 w857439 v878938.w448752 _ _ ⟨w938964 hG, fun _ => le_rfl⟩
      (w811623 h fun g => (le g).trans (w668787 hG g)) (w798481.w441173 _ _ ⟨hG, fun _ => le_rfl⟩)
      (w798481.w044061 _ _ ⟨hG, fun _ => le_rfl⟩))

def v929462 (g : ℕ) : ℕ := w719260 3 (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 + (g + 2) ^ (g + 2)

def size : ℕ → ℕ := ((v929462^[99] : ℕ → ℕ)^[99] : ℕ → ℕ)^[99]

theorem w834081 (k : ℕ) {a b : ℕ} (h : a ≤ b) : w719260 k a ≤ w719260 k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih

theorem w075683 : w767388 v929462 :=
  ⟨fun a b h => Nat.add_le_add (Nat.add_le_add_right (w834081 3 (by gcongr)) 1)
    ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun _ => Nat.le_add_left _ _⟩

theorem w590043 : w451509.w299671 size :=
  w324983 (v819083.w947448 w638647 _ v819083.w293031) w075683 fun _ => Nat.le_add_right _ _

theorem w200403 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * v088870 B F ≤
    ((B * finrank ℚ F ^ (B + 1) : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (Real.log_nonneg (show (1 : ℝ) ≤ |(discr F : ℝ)| by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (one_le_pow₀ (n := B + 1) d1)
  have h3 : finrank ℚ F * w836812 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [v088870, mul_left_comm, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith

theorem w694252 {G : ℕ → ℕ} (h : w451509.w299671 G) : w313156.w299671 G fun n d => G n * d ^ (G n + 1) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v w456038 w475049 w303567 w824431 => (h n σ ν B β ρ h1 h2 F x v ⟨w456038, w475049, w303567, w824431⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (w200403 _ F))

theorem w220417 : w313156.w299671 size fun n d => size n * d ^ (size n + 1) := w694252 w590043

end w606751
