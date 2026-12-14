module
public import P.M58192

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

private theorem w863542 (E : w541013 L) : (7 : ℝ) ≤ E.sc.Y := by
  have w713276 : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := w713276
  obtain ⟨-, h2⟩ := E.sc.w694196 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.w899016 P hP
  exact h7.trans h2

private theorem w817156 (E : w541013 L) (hE : E.v364617 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.w472339
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [w541013.top]
  rw [htop, Real.log_pow]
  have w011886 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos w019127).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have w810743 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ w081952 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (w011886.trans w985095) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 w810743) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg w019127.le (by linarith [E.w472339] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem w394634 (E : w541013 L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have w464893 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.w059964
  have w384177 : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have w463900 := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' w384177, Real.log_pow] at w463900
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.w717163
    push_cast at w463900
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem v632250 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.v886155 m r (w973883 E 2) ∧ E.v886155 m r (w973883 E 3) ∧ E.v886155 m r E.top ∧
      E.P ^ r ∣ w973883 E 2 ∧ E.P ^ r ∣ w973883 E 3 ∧ E.P ^ r ∣ E.top ∧
      w973883 E 3 * E.Υ ≤ w973883 E 2 ∧ w973883 E 2 * E.Υ ≤ E.top ∧ w973883 E 2 ≤ E.top ∧
      w973883 E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w610489 : (100 : ℝ) ≤ E.Z := E.w472339
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have w773064 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have w464893 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have w449987 : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have w862527 : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have w202142 := w394634 E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have w934531 : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have w736493 : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have w180821 : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have w344251 : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have w090605 : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [w736493]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have w453521 : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have w410613 : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have w679238 : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have w354342 : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast w679238
  have w053036 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [w541013.Υ]
  have w361782 : ∀ j, ((w621177.w973883 E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [w621177.w973883, hN]
  have htop : E.top = E.P ^ N := rfl
  have w180309 := w863542 E
  have w802919 : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.w003863
  have w556062 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [w053036, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have w108215 : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have w904298 : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm w802919 w108215 (by linarith)
    have w039058 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right w202142 (by linarith)
    have w036682 : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have w053627 : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right w036682 (by linarith)
    have w809222 : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) w464893
    nlinarith
  have w577740 : ∀ j, 2 ≤ j → j ≤ 3 → E.v886155 m r (w621177.w973883 E j) := fun j hj2 w300777 => by
    have w661500 : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ w300777
    have w667516 : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [w361782 j]
      refine w556062.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right w773064 (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right w773064 (by omega)
  have w771970 : w621177.w973883 E 3 ≤ E.top := Nat.pow_le_pow_right w773064 (by omega)
  have w558977 : w621177.w973883 E 2 ≤ E.top := Nat.pow_le_pow_right w773064 (by omega)
  have w578794 : E.v886155 m r (w621177.w973883 E 3) := w577740 3 (by norm_num) le_rfl
  have hS2 : E.v886155 m r (w621177.w973883 E 2) := w577740 2 le_rfl (by norm_num)
  have hST : E.v886155 m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact w578794.1.trans (by exact_mod_cast w771970)
    · exact w578794.2.1.trans w771970
  refine ⟨hS2, w578794, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, w558977,
    w771970, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right w773064 (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right w773064 (by omega)

theorem w141112 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ (m r q q' : ℕ) (a : w354910 L), E.w323743 m a q →
    E.v886155 m r q' → q' ≤ E.top → E.w323743 m a q' := by
  refine ⟨7, fun E hE m r q q' a w363919 w930558 hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := w363919
  have w180309 := w863542 E
  have w401918 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [w541013.Υ]
  have w747623 : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.w512968
      rw [← w401918] at hsq
      nlinarith
  have w264462 : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := w930558.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans w930558.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact w817156 E hE

end w621177

end w920300.w541013

end
