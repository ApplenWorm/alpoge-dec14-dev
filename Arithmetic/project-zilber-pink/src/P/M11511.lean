import P.M06183
import P.M82774
import P.M67588
import P.M90223

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.v532899
open w399838.K w581521.N.w334136 IntermediateField
variable {s : Sc} {i j k : ℕ} {f g : ℕ → ℕ}
def w785210 (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∀ W, 2 ≤ W → f W ≤ W ^ s.v836415 j
def w218171 (s : Sc) (j : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, w219439 s c j ∧ ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem w785210.ex (h : w785210 s j f) : w218171 s j f := ⟨_, w219439.v836415, h⟩
theorem w785210.le (h : ∀ W, 2 ≤ W → f W ≤ W ^ k) (l : k ≤ s.v836415 j) : w785210 s j f :=
  fun W w => (h W w).trans (Nat.pow_le_pow_right (by omega) l)
theorem w785210.up (h : w785210 s i f) (l : i ≤ j) : w785210 s j f := .le h (s.up l)
theorem w785210.const (h : k ≤ s.v836415 j) : w785210 s j fun _ => k := .le (fun _ w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left w k)) h
theorem w785210.v011996 : w785210 s j fun W => W := .le (fun _ _ => (pow_one _).ge) (o097893 s 1 _)
theorem w785210.mul (a : w785210 s j f) (b : w785210 s j g) : w785210 s (j + 1) fun W => f W * g W :=
  .le (fun W w => (Nat.mul_le_mul (a W w) (b W w)).trans_eq (pow_add _ _ _).symm) (o097893 s _ _)
theorem w785210.add (a : w785210 s j f) (b : w785210 s j g) : w785210 s (j + 1) fun W => f W + g W :=
  .le (k := s.v836415 j + 1) (fun W w => ((Nat.add_le_add (a W w) (b W w)).trans_eq (mul_two _).symm).trans (Nat.mul_le_mul_left _ w)) (o097893 s _ _)
theorem w785210.pow (a : w785210 s j f) (h : k ≤ s.v836415 j) : w785210 s (j + 1) fun W => f W ^ k :=
  .le (fun W w => (Nat.pow_le_pow_left (a W w) k).trans_eq (pow_mul _ _ _).symm) ((Nat.mul_le_mul_left _ h).trans (o097893 s _ _))

theorem v027078 : w225665 := fun R b => by
  obtain ⟨-, -, θ, t1, t2, e, -, fr⟩ := v783589.w397363 R {z | w123946 R z} b fun _ h => h
  have w109547 : IsIntegral ℚ θ := t2.tower_top
  have fd : FiniteDimensional ℚ (adjoin ℚ {z : ℂ | w123946 R z}) := e ▸ adjoin.finiteDimensional w109547
  have : NumberField (adjoin ℚ {z : ℂ | w123946 R z}) := ⟨⟩
  have sd : ∀ {R D : ℕ} {z : ℂ}, w123946 R z → R + 1 ≤ D → ∀ τ : ℂ ≃+* ℂ, ‖τ z‖ ≤ D := fun h l τ =>
    (v783589.w085240 _ _ ((v783589.w085240 _ _ h).2.2.2.1 τ)).1.trans (by exact_mod_cast l)
  have w823203 : w581521.N.w334136.w224615 (w871030 R) (A 1 R + 1) θ := ⟨e.le (mem_adjoin_simple_self ℚ θ), (w703345 _).mul t2, sd t1 le_rfl⟩
  refine ⟨⟨fd, fr.1.trans (w693945.w743159 (by decide)), (A 1 R + 1) ^ A 1 R, o097893 (w975141 b) (((w975141 b).v836415 1 + 1) ^ (w975141 b).v836415 1) 9, by positivity,
    fun z m => w395834 w109547 (fun i l => (w823203.pow i).le (Nat.succ_pos _) (l.trans (e ▸ fr.1))) z (e.ge m)⟩, w670872 fun z ⟨P, p0, p1, p2, w042049⟩ => ?_,
    fun z h => ⟨subset_adjoin ℚ _ h, ?_, sd h (Nat.self_le_factorial _)⟩, θ, t1, t2, e⟩
  · refine ⟨((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, p0, w042049⟩).isIntegral, fun w o => ⟨P, p0, p1, p2, ?_⟩⟩
    rw [← Polynomial.aeval_map_algebraMap ℚ] at w042049 ⊢
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ z w042049) o
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (w703345 _).mul (v783589.w085240 _ _ h).2.2.2.2.1
end w399838.w624951.v532899
