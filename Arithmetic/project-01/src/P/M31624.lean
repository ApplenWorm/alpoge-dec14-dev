import P.M48317
set_option autoImplicit false

namespace w249175.Poly
open Module

structure w772755 : Prop where
  w362200 : w355281
  w670872 : w872523.v227629
  den : w677804
  w312980 : w478219
  w757149 : w752352
  w447999 : w289329
  w612241 : w416029
  w822188 : w350861
  num : w533007
  can : w809085
  w361913 : w008321
  reg : w672629

variable (o : w772755)
include o

theorem w835481 : w389455 := fun K _ A m c g t G => by
  obtain ⟨s⟩ := o.w362200 K A m c
  obtain ⟨a1, J⟩ := o.den K A m c s g t G
  have d0 : 0 < 2 * finrank ℚ K := Nat.mul_pos two_pos finrank_pos
  have n1 := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  have w570428 := Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 11 ≤ 13))
  have w074350 : v015092 A.dim (finrank ℚ K) 0 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim := by
    rw [v015092, zero_add]; exact Nat.pow_le_pow_right d0 (ack_mono_left A.dim (by norm_num : 8 ≤ 11))
  rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
  generalize (2 * finrank ℚ K) ^ ack 11 A.dim = a' at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have n := (Nat.cast_le (α := ℝ)).2 ((Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left w570428 3))
    (Nat.mul_le_mul_left _ w570428)).trans n1)
  have a0 : (1 : ℝ) ≤ a' := by
    rcases a' with _ | a'
    · norm_num at a1
    · exact_mod_cast Nat.succ_pos a'
  have w277002 : (0 : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_nonneg _
  have t0 : 0 ≤ t := by
    by_contra h
    nlinarith [not_le.1 h]
  obtain ⟨S, g1, g2⟩ := o.w757149 K A m c s g t _ t0 G J
  replace g2 := g2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w074350) (by positivity))
  have F := o.w447999 K A m c s g _ J
  push_cast at n
  generalize (a' : ℝ) = a at *
  generalize ((ack 31 A.dim : ℕ) : ℝ) = b at *
  have k := mul_le_mul_of_nonneg_right n t0
  have u1 : t ≤ a * t := by nlinarith
  have w780697 : a * t ≤ a * (a * t) := by nlinarith
  have w991243 : a * (a * t) ≤ a * (a * (a * t)) := by nlinarith
  have u4 : b ≤ b * (a * t) := by nlinarith
  have w801816 : a ≤ a * (a * t) := by nlinarith
  exact (o.w612241 K A _ _).2 S (by nlinarith) g1 (by nlinarith) (by nlinarith) F

theorem w310231 : w662277 := fun K _ A m c g P G => w835481 o K A m c g _ <|
  o.w822188 K A _ _ 1 one_ne_zero (fun P' h => by
    rw [one_smul, Set.mem_singleton_iff.1 h]; exact AddSubgroup.subset_closure (le_refl (c.v599583 P))) G

theorem w270791 (K : w186652) [NumberField K] (A) (m) (c : v106995 (K := K) A m) : w483981 c.v319926 :=
  (o.w362200 K A m c).elim fun s => (o.can K A m c s).1

theorem w514071 : w551207 := fun K _ A m c => by
  have q := (w270791 o K A m c).2
  obtain ⟨u, v⟩ := o.w361913 _ c.v599583 _ q (o.w312980 o.w670872 K A m c)
  have n := (o.num A.dim).2 _ (finrank_pos (R := ℚ) (M := K))
  generalize (2 * finrank ℚ K) ^ ack 13 A.dim = a at *
  generalize (2 * finrank ℚ K) ^ ack 32 A.dim = B at *
  have a0 := Nat.le_self_pow three_ne_zero a
  refine ⟨fun P h => (u P h).trans (mul_le_mul_of_nonneg_right ?_ (q.1 P)), fun r T Γ h => (v r T Γ h).trans ?_⟩
  · exact_mod_cast (by omega : a ^ 3 ≤ _)
  · refine Nat.cast_le.2 (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)) _))
    exact Nat.mul_le_mul_right _ (by omega)

theorem w609380 : v442581 := fun K _ A m c r P l => by
  obtain ⟨u, t, N, n, b, h⟩ := o.reg _ c.v599583 _ r P (w270791 o K A m c).2 (Nat.pow_pos (Nat.mul_pos two_pos finrank_pos)) (w514071 o K A m c).1 l
  exact ⟨u, fun g G => (o.w612241 K A _ _).1 b (w835481 o K A m c g t
    (o.w822188 K A _ _ N n (by rintro _ ⟨i, rfl⟩; exact h i) G))⟩

end w249175.Poly
