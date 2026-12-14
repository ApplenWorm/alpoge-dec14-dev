module

public import P.M15920

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w000700 (E : w541013 L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.w654594
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have w813904 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ w813904) hlo

theorem w481670 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → ∃ e : ℕ, E.v886155 m r (E.P ^ e) ∧ E.v886155 m r (E.P ^ e * E.Υ ^ 2) ∧
      E.v886155 m r (E.P ^ e * E.Υ ^ 4) := by
  refine ⟨0, fun E _ m r hm w677183 _ hr => ?_⟩
  have w512847 := E.w472339
  have w460004 : 5 ≤ E.P := E.w982104
  have w686645 : (5 : ℝ) ≤ E.P := by exact_mod_cast w460004
  have hP0 : (0 : ℝ) < E.P := by linarith
  have w011886 : 1 ≤ Real.log E.P := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (E.P : ℝ) by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have w462925 : √E.Z ≤ E.Z := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have w494859 : 0 ≤ √E.Z := Real.sqrt_nonneg _
  have w206306 := w000700 E
  have w202142 : (E.υ : ℝ) ≤ 1 + 2 * √E.Z := by
    have h1 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.w059964
    have h2 := Real.log_le_log (pow_pos hP0 _) h1
    rw [Real.log_pow, Real.log_mul hP0.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at h2
    push_cast at h2
    have h3 := E.w717163
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.υ - 1 by linarith) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈E.Z ^ 3⌉₊ := ⟨_, rfl⟩
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith
  have w874173 : E.Z ^ 3 ≤ s := by rw [hs]; exact Nat.le_ceil _
  have w523035 : (s : ℝ) < E.Z ^ 3 + 1 := by rw [hs]; exact Nat.ceil_lt_add_one (pow_nonneg w019127 3)
  have w850530 : E.Z ≤ E.Z ^ 3 :=
    calc E.Z = E.Z * 1 := by ring
      _ ≤ E.Z * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) w019127
      _ = E.Z ^ 3 := by ring
  have w344251 : E.Z * E.Z ≤ E.Z ^ 3 :=
    calc E.Z * E.Z = E.Z * E.Z * 1 := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg w019127 w019127)
      _ = E.Z ^ 3 := by ring
  have hY : E.sc.Y ^ m ≤ (E.P : ℝ) ^ s := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    rcases eq_or_ne E.sc.Y 0 with h0 | h0
    · rw [h0, abs_zero, zero_pow (by omega)]
      exact (pow_pos hP0 _).le
    · have hA : 0 < |E.sc.Y| := abs_pos.2 h0
      rw [← Real.log_le_log_iff (pow_pos hA _) (pow_pos hP0 _), Real.log_pow, Real.log_pow, Real.log_abs]
      have h1 := E.w003863
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h2 : (m : ℝ) * Real.log E.sc.Y ≤ m * √E.Z := mul_le_mul_of_nonneg_left h1 hm0
      have h3 : (m : ℝ) * √E.Z ≤ E.Z * E.Z := mul_le_mul w677183 w462925 w494859 w019127
      have h4 : (s : ℝ) ≤ s * Real.log E.P := by
        nlinarith [mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
      linarith
  have w354342 : s + 7 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have w934531 : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
    have w736493 : 100 ^ 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by
      have e : E.Z ^ 5 = E.Z ^ 2 * E.Z ^ 3 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h : ((s + 7 * E.υ : ℕ) : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by push_cast; linarith
    exact_mod_cast h
  have hrs : r ≤ s := by exact_mod_cast hr.trans w874173
  have w053036 : E.Υ = E.P ^ E.υ := rfl
  have key : ∀ e', s + 2 * E.υ ≤ e' → e' + E.υ ≤ ⌈E.Z ^ 5⌉₊ → E.v886155 m r (E.P ^ e') := by
    intro e' h1 h2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · have w787792 : ((E.Υ : ℕ) : ℝ) ^ 2 = (E.P : ℝ) ^ (2 * E.υ) := by
        rw [w053036]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [w787792]
      push_cast
      calc E.sc.Y ^ m * (E.P : ℝ) ^ (2 * E.υ) ≤ (E.P : ℝ) ^ s * (E.P : ℝ) ^ (2 * E.υ) :=
            mul_le_mul_of_nonneg_right hY (by positivity)
        _ = (E.P : ℝ) ^ (s + 2 * E.υ) := by rw [pow_add]
        _ ≤ (E.P : ℝ) ^ e' := pow_le_pow_right₀ (by linarith) h1
    · rw [w053036, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · show E.P ^ e' * E.Υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊
      rw [w053036, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) h2
  refine ⟨s + 2 * E.υ, key (s + 2 * E.υ) le_rfl (by omega), ?_, ?_⟩
  · have e2 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 2 = E.P ^ (s + 4 * E.υ) := by
      rw [w053036, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e2]
    exact key (s + 4 * E.υ) (by omega) (by omega)
  · have w033666 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 4 = E.P ^ (s + 6 * E.υ) := by
      rw [w053036, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [w033666]
    exact key (s + 6 * E.υ) (by omega) (by omega)

theorem w644046 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ m r q : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → E.v886155 m r q → w668408 E.w E.sc m q := by
  refine ⟨7, fun E hE m r q _ _ _ _ hS => ?_⟩
  obtain ⟨hS1, hS2, w578794⟩ := hS
  have w512847 := E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith
  have w460004 : 5 ≤ E.P := E.w982104
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have w206306 := w000700 E
  have w747623 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have w094685 : 1 ≤ q := by
    have h : 1 ≤ E.P ^ r * E.Υ ^ 2 :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (NeZero.ne _)))
    omega
  have w367671 : q ≤ E.top := by
    rcases w578794 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) h
    · exact h.le
  refine ⟨?_, ?_⟩
  · have w983297 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
      have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
        have h := E.w512968
        show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
        push_cast
        exact h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.sc.lo - 1 by linarith) (show (0 : ℝ) ≤ E.sc.lo by linarith),
        mul_nonneg (show (0 : ℝ) ≤ (E.Υ : ℝ) - 1 by linarith) (show (0 : ℝ) ≤ (E.Υ : ℝ) by linarith)]
    rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      have w190203 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_left w983297 hnn) hS1
  · have w255358 : (1 : ℝ) ≤ q := by exact_mod_cast w094685
    have w142431 : Real.log q ≤ ⌈E.Z  ^ 5⌉₊ * Real.log E.P := by
      have h : (q : ℝ) ≤ (E.P : ℝ)    ^ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast w367671
      calc Real.log q ≤ Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) := Real.log_le_log (by linarith) h
        _ = _ := Real.log_pow _ _
    have hdP : (Fintype.card E.w.D    : ℝ) * Real.log E.P ≤ E.Z := by
      have h1 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
      have h2 := Real.log_le_log (pow_pos hP0 _) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < E.Z by linarith)
      linarith
    have w569273 : 0 ≤ Real.log E.P   := Real.log_nonneg (by linarith [show (5 : ℝ) ≤ E.P by exact_mod_cast w460004])
    have w793594 : 0 ≤ E.Z ^ 5 := pow_nonneg w019127 5
    have w377287 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one w793594).le
    have hT : E.Z ^ 7 ≤ E.sc.T :=     hE.2.1
    have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have w911673 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 : 2 * E.Z ^ 6 ≤ E.Z ^     7 := by
      rw [pow_succ]
      nlinarith [pow_nonneg w019127 6]
    calc (Fintype.card E.w.D : ℝ)     * Real.log q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
          mul_le_mul_of_nonneg_left   w142431 w579870
      _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card  E.w.D * Real.log E.P) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul w377287 hdP (mul_nonneg w579870 w569273) (by linarith)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hT

end w920300.w541013.w983074

end
