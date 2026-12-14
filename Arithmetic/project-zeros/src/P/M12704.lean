module

public import P.M87576

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458.w907917
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w464189 (E : w541013 L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.w654594
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have w813904 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ w813904) hlo

theorem w086354 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, w920300.w668408 E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have w206306 := w464189 E
  have w384177 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.w512968
    unfold w541013.Υ
    push_cast
    exact h
  have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w266877 : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w181936 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have w465525 : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold w920300.w668408 at hadm ⊢
  obtain ⟨-, w177612⟩ := hadm
  obtain ⟨w910240, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast w465525
    have w578897 : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast w266877
    have w645815 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast w747623
    have w983297 : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one w206306)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with w053036 | w053036
      · have w741319 : E.Υ = 1 := by omega
        have w958330 : F.q₁ = F.q :=  by rw [F.q₁_eq, w741319, Nat.div_one]
        rw [w741319] at w910240 w983297
        rw [w958330]
        push_cast at w910240 w983297
        have h := mul_le_mul_of_nonneg_left w983297 ha.le
        linarith
      · have w787792 : (2 : ℝ) ≤ E.Υ := by exact_mod_cast w053036
        set a := E.sc.Y ^ F.m with w112074
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left w983297 ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have w775272 : (0 : ℝ) < F.q₁ := by exact_mod_cast w266877
    have w463900 : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log w775272 (by exact_mod_cast w181936)
    exact le_trans (mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)) w177612

end w920300.w541013.w415458.w907917

end
