module

public import P.M55688
import P.M59660

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem v569708 (F : Flat) [Nonempty V] {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → v297605) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → v297605), Function.Surjective node →
      s + (∑ b, w772680 (v746049 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (w156992 (T.v276697 node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.w857491 ν).v038025 u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (w156992 ((T.w857491 ν).v038025 u θ) y) := by
  rcases (w680041 y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, w713276, w107972⟩ := w495143 F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, w713276, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) w107972⟩
    linarith [v317288.w269056 F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, w661398]
    exact w976448 (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have w817660 : ∀ b : B, v746049 id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.w995867 _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [w817660, w809100, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, w713276⟩ := v317288.w204870 (v317288.w825182 h0 1)
  exact ⟨1, one_pos, u, θ, hθ, w713276, le_trans (by simp only [Nat.cast_one]; linarith) (F.v479103 _)⟩

end w357961.v174784
