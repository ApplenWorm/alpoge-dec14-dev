import P.M90018
import P.M18263

set_option autoImplicit false
namespace w872523.P.w181703
open w299695

theorem w723036 (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem w754685 : w524132 (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold w524132; rw [e2]; omega

theorem v233583 {n a : ℕ} (hn : w524132 n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold w524132 at hn; omega
  exact (h hn).trans ((w127202 99 n).trans (ack_le_ack (by norm_num) h2))

theorem v746011 {z a : ℕ} (hz : w524132 z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((w127202 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem w259224 {a b c R X Y : ℕ} (hR : w524132 R) (hac : a < c) (hbc : b < c) (hX : X ≤ w857491 b R Y) :
    w857491 a R X ≤ w857491 c R Y := by
  unfold w857491 at *
  have hA : E a R ≤ E (max a b) R := w848451 (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := w848451 (le_max_right a b) R
  have hM : w524132 (E (max a b) R) := hR.E _
  have h4 : w731930 (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← w781078]; exact w848451 (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have w512847 : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := w512847.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) w512847]
  have h3 : (M + 1) * M ≤ w731930 M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.v570375 le_rfl)
    exact (this hM).trans (w249048 (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem w251543 (a R X : ℕ) (hR : w524132 R) : X ≤ w857491 a R X ∧ w857491 a (E 1 R) X = w857491 (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ w857491 1 R X ∧ X ^ n ≤ w857491 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ w857491 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold w857491; rw [w579519], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold w857491
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (w633640 a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold w857491
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := w938564 hR (by
      repeat' first | exact Le.v570375 hn | (apply Le.v458496; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold w857491
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (w633640 1 R)))
  · unfold w857491
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := v791119 (k := 1) hR (by
      repeat' first | exact Le.v570375 le_rfl | (apply Le.v458496; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem w326325 (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : w524132 (ack 5 (H + 99)) := w754685.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine v746011 hz ?_
    unfold w810138.N.v040221
    repeat' first | exact Le.v570375 h1 | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact v746011 hz (Le.mul Le.v952775 (Le.v570375 (hh h' hh')))

theorem w053435 (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : w524132 (ack 6 g) := w754685.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← w723036, ← w723036]
    refine v233583 hG ?_
    repeat' first | exact Le.v570375 hg | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (w723036 _).le
  have hz : w524132 (ack 5 (32 * (g + 1) ^ 2 + 99)) := w754685.mono (ack_mono_right 5 (by omega))
  have w624511 : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← w723036, ← w723036]
    exact v233583 (hz.mono s2) (Le.add (Le.v576702 (Le.v570375 s2)) Le.v952775)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := w716650 le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := w723036 _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem w865689 (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → w857491 99 R d ≤ bound g d := by
  refine ⟨_, w326325 _, fun d hd => ?_⟩
  unfold w857491 bound
  have hA : w524132 (ack 6 (g + 9)) := w754685.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have w469865 : d + 2 ≤ ack 6 (g + 9) * d := by unfold w524132 at hA; nlinarith
  exact (Nat.pow_le_pow_left w469865 _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (w053435 g))

end w872523.P.w181703

theorem w872523.P.v952775 : w872523.w181703 :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => w872523.P.w181703.w259224 hR hac hbc hX,
    fun a R X hR => w872523.P.w181703.w251543 a R X hR, w872523.P.w181703.w865689⟩
