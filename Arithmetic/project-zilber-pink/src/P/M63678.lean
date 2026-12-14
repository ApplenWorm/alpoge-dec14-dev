import P.M35724

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w937667 (w018676 : w981820) {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ]
    [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ) (Z : σ → v936915) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e p m : ℝ) (hs : v405171 top bot)
    (w378092 : ∀ β, c β = 0 ∨ ∀ l, w499190 (fun j => a (top β, j)) l ≤ w499190 (fun j => a (bot β, j)) l) :
    w710721 S (v987712 (w628006 top bot c) Z) a y e p m ↔ w710721 S Z a y e p m := by
  classical
  have key : ∀ s : Finset B,
      w710721 S (v987712 (w628006 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m ↔ w710721 S Z a y e p m := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [w565735 top bot _ Z fun β => by simp]
    · intro b s hb ih
      rw [w287500 top bot hs c Z hb, ← ih]
      rcases w378092 b with h0 | hl
      · rw [h0, w540759]
      · have h := w018676 S (v987712 (w628006 top bot fun β => if β ∈ s then c β else 0) Z) a y e p m (top b) (bot b) 1 (c b) 0
          (hs.2 b b) one_ne_zero (by simp) hl
        exact ⟨fun h' => by simpa using h.2 h', fun h' => by simpa using h.1 h'⟩
  simpa [w504929] using key Finset.univ

theorem w378150 : w581945 := by
  intro w763812 A d n K σ _ _ B _ top bot c Z a y e i m hs w378092
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w018676, -⟩ := w763812.rep
  exact and_congr_right' (w937667 w018676 K.S top bot c Z a y e _ _ hs w378092)

end w439130.E.w816080
