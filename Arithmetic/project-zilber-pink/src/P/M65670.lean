module
public import P.M07334
public import P.M48425
public import P.M54921
public import P.M42796
public import P.M10682

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w067207
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)

theorem w757718 (w : w178017 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    2 * Real.log ((Y : ℝ) * w.w116540 Y N') ≤
      2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2 := by
  have hle : Y * w.w116540 Y N' ≤ (Y * N') ^ Fintype.card w.D := by
    unfold w178017.w116540
    exact Nat.mul_div_le _ _
  have hq : (1 : ℝ) ≤ ((Y * N' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have key : Real.log ((Y : ℝ) * w.w116540 Y N') ≤
      (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    rcases Nat.eq_zero_or_pos (Y * w.w116540 Y N') with h0 | hpos
    · have w918091 : (Y : ℝ) * w.w116540 Y N' = 0 := by exact_mod_cast h0
      rw [w918091, Real.log_zero]
      exact Real.log_nonneg (one_le_pow₀ hq)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hle
  linarith

theorem w543922 (w : w178017 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.w116540 Y N' := by
  unfold w178017.w116540
  obtain ⟨e, he⟩ : ∃ e, Fintype.card w.D = e + 1 := ⟨_, (Nat.succ_pred_eq_of_pos w.v598649).symm⟩
  rw [he, pow_succ, show (Y * N') ^ e * (Y * N') = Y * (N' * (Y * N') ^ e) by ring,
    Nat.mul_div_cancel_left _ (by omega)]
  have h1 : 1 ≤ (Y * N') ^ e := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  nlinarith

theorem w627095 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    w225675 (w.W.F (w142571.F (Setoid.ker (T.w174256 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have w441061 : Setoid.ker (T.w174256 β N' l) = Setoid.ker (T.v080436 β N' l) := by
    refine Setoid.ext fun a b => ?_
    rw [Setoid.ker_def, Setoid.ker_def]
    exact ((w041822 L).injective.eq_iff).symm
  rw [w441061]
  show w225675 (w851296 w.W (T.v080436 β N' l)) ≤ _
  exact (T.w682595 w.W β hY hN l).trans (Real.sqrt_le_sqrt (w757718 w hY hN))

theorem w982824 (w : w178017 L) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ)
    (hθ₁ : θ ≤ 1) (g : w328301) :
    w225675 (w.W.F (((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  have hR := w339918 w.W hY (w543922 w hY hN)
  have hp : (((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 θ).move g.1).v818032 :=
    w883580.w701817.w533065 Y (w.w116540 Y N') hθ g
  have hs : ((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 θ).v818032 :=
    w982588.scale (w497121 _) (by exact_mod_cast hθ)
  rw [(w058570.w292090 _ hp).2, hs.w381395 g.2, (w497121 _).w946668 (by exact_mod_cast hθ),
    ← (w058570.w292090 w.W (w497121 _)).2]
  have h0 : 0 ≤ w225675 (w.W.F (w142571.w747705 ⊤ (w.w451229 Y N'))) := dist_nonneg
  calc (θ : ℝ) * w225675 (w.W.F (w142571.w747705 ⊤ (w.w451229 Y N')))
      ≤ 1 * w225675 (w.W.F (w142571.w747705 ⊤ (w.w451229 Y N'))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
    _ = w225675 (w457746 w.W (w.w451229 Y N')) := one_mul _
    _ ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * w.w116540 Y N')) := hR.2.2
    _ ≤ _ := Real.sqrt_le_sqrt (w757718 w hY hN)

end w883580.Field.v690086.w067207
