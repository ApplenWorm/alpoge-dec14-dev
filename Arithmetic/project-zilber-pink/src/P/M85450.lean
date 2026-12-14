module
public import P.M68006
public import P.M16074
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w940195

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem w209259 (K : w446630 w c cF sc g w465045 σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ w998438 p ∧ w998438 p ≤ w465045 ∧ 2 * w998438 p ≤ (w147085 p : ℝ) ^ w852458 p := by
  have w080981 := K.w654594
  have w236722 : sc.T ^ c ≤ g.β := w080981.1.2.2.2.1
  have w533739 : (1 : ℝ) ≤ w465045 := by linarith [K.w509209]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ w533739
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans w236722
  have w813904 : (1 : ℝ) ≤ g.β * w465045 := one_le_mul_of_one_le_of_one_le hβ w533739
  have h1 : g.β ≤ g.β * w465045 := le_mul_of_one_le_right (by linarith) w533739
  have h2 : g.β * w465045 ≤ (g.β * w465045) ^ 3 := le_self_pow₀ w813904 (by norm_num)
  have hP2 : (2 : ℝ) ≤ (w147085 p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (w147085 p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := w219854 p
  have w092974 : 1 ≤ w852458 p := hf1
  have w630691 : w852458 p ≤ Fintype.card w.D := by rw [w178017.v462080]; exact hfd
  have hQf : w998438 p ≤ (w147085 p : ℝ) ^ w852458 p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have w162464 : (w147085 p : ℝ) ^ w852458 p ≤ (w147085 p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 w630691
  refine ⟨w236722.trans (h1.trans (h2.trans K.w950682)), one_le_pow₀ hP1, hQf.trans (w162464.trans K.w534064), ?_⟩
  have hsplit : (w147085 p : ℝ) ^ w852458 p = w998438 p * (w147085 p : ℝ) := by
    unfold w998438
    rw [← pow_succ, Nat.sub_add_cancel w092974]
  rw [hsplit, mul_comm]
  have w307765 : (0 : ℝ) ≤ w998438 p := by linarith [one_le_pow₀ (n := w852458 p - 1) hP1, show w998438 p = (w147085 p : ℝ) ^ (w852458 p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 w307765

end w883580.Field.v690086.w993584.w940195
