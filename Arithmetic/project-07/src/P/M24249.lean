module

public import P.M95927
import P.M03916
import P.M32957
import P.M96256

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem w252352 (F : Flat) [Nonempty V] {D : w974874 B} {ε γ₀ G Φ : ℝ} (hD : D.w767388 ε γ₀) (T : w889322 B Z W V X)
    (T₀ : w889322 B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → v297605) (hG : Flat.w844658 (D.w357705 y) ≤ G) (t : w771790 D Z W)
    (hact : t.w088085 T ≠ 0)
    (hΦ : w952187 F.tov412880 (T.w595371 T₀) y D.node D.pos Φ fun b => w772680 (D.v048733 b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.w542240 i) :
    F.val (w156992 (T₀.v276697 D.node) (Sum.elim y D.pos)) + F.val (w156992 (t.w088085 T) (D.w357705 y)) ≤
      Φ + ∑ b, t.v125779 b + (∑ b, w772680 (D.v048733 b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), w891550.w524283 t T T₀ s H ≠ 0 →
      F.val (w156992 (w891550.w524283 t T T₀ s H) (D.w357705 y)) ≤
        Φ + (∑ b, w772680 (D.v048733 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.v125779 b +
          ∑ i ∈ H, (w772680 (D.pos '' {a | D.w263723 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using w891550.w823633 t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.w120581 i)⟩
      have := w891550.w997185 t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, w890221⟩ := w891550.w888164 t T T₀ hD F y h0 hact
  have w264725 := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at w264725
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end w357961.v174784
