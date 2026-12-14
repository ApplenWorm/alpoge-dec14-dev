module

public import P.M55688
import P.M59660
import P.M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem v569708 (F : Flat) [Nonempty V] {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → v297605) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → v297605),
      Function.Surjective node →
      s + (∑ b, w772680 (v746049 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (w156992 (T.v276697 node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
      (T.w857491 ν).v038025 u θ ≠ 0 ∧ ν * (s - ε) ≤ F.val (w156992 ((T.w857491 ν).v038025 u θ) y) := by
  rcases (w680041 y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, w713276, hle⟩ := w495143 F h0 hy hε
    exact ⟨ν, hν, u, θ, hθ, w713276, le_trans (by gcongr; exact v317288.w269056 F h0 hy h) hle⟩
  inhabit V
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := ⟨y default, funext fun v => dist_le_zero.1 <|
    (w976448 (Set.finite_range y).isBounded ⟨v, rfl⟩ ⟨default, rfl⟩).trans (w661398 y ▸ hy).ge⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  rw [sum_eq_zero fun b _ => by
    rw [v746049, (show {a | id a = b}.Nonempty from ⟨b, rfl⟩).image_const, w809100],
    zero_mul, add_zero, F.w995867 _ _ fun u v => by cases u <;> cases v <;> rfl] at hs
  obtain ⟨u, θ, hθ, w713276⟩ := v317288.w204870 (w136327.w825182 h0 1)
  refine ⟨1, one_pos, u, θ, hθ, w713276, ?_⟩
  rw [F.w995867 _ _ fun _ _ => rfl, Nat.cast_one, one_mul]
  linarith

end w357961.v174784
