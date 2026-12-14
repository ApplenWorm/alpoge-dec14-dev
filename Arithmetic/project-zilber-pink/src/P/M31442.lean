module
public import P.M74610
public import P.M97003

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086.w837589
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)]

theorem w574418 (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (w573381 : v ≤ P) :
    v780494 (fun o => w.w623945 1 (w.w425505 1 w696289.X (fun o => ((v : ℤ) : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o)) o ≠
      w.w623945 1 w696289.X o + ((v : ℤ) : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (w998853.w852783 w696289 (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := w696289.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := w696289.w868008.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w128625 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have w337249 : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ w128625, inv_mul_eq_div, le_div_iff₀ w337249]
  push_cast
  have hQ : (0 : ℝ) ≤ w340002 (.inr w696289.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * w340002 (.inr w696289.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * w340002 (.inr w696289.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * w340002 (.inr w696289.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * w340002 (.inr w696289.j) := by ring
    _ ≤ sc.T ^ c * w340002 (.inr w696289.j) := by gcongr
    _ = w340002 (.inr w696289.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end w883580.Field.v690086.w837589
