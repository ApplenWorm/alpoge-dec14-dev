import P.M55909

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w151598
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888 w903466

variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private def w737658 (n : ℕ) (β : w846893.v973332 dep) : G.w536022 dep × Fin n → ℝ≥0 := fun q =>
  if q.1 = (β, false) ∧ (q.2 : ℕ) = β.1.2 then 1 else 0

private theorem w291980 (n : ℕ) :
    G.wt dep (n := n) (w344779 (∅ : Finset (w846893.v973332 dep))) 0 = 0 := by
  funext q
  simp [G.wt, w344779]

private theorem w114718 (n : ℕ) {β : w846893.v973332 dep} {T : Finset (w846893.v973332 dep)}
    (hβ : β ∉ T) : G.wt dep (n := n) (w344779 (insert β T)) 0 = w737658 n β + G.wt dep (w344779 T) 0 := by
  funext q
  rcases q with ⟨⟨γ, b⟩, k⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.wt, w344779, w737658, hβ, G.w036615.v879376]
  · cases b <;> simp [G.wt, w344779, w737658, hγ, G.w036615.v879376]

private theorem w725451 {p : ℕ} [Fact p.Prime] (y : ι → v608917 p) (β : w846893.v973332 dep) :
    (Matrix.of (G.v099498 dep y fun α : G.w536022 dep => Pi.single α (1 : v608917 p))).submatrix
      (fun _ : Unit => (β, false)) id = w442346 β (y β.1.1) := by
  ext _ x
  rcases x with ⟨γ, b⟩
  by_cases hγ : γ = β
  · subst hγ
    cases b <;> simp [G.v099498, w442346, G.w036615.v153197]
  · cases b <;> simp [G.v099498, w442346, G.w036615.v153197, hγ]

private theorem w512947 (n : ℕ) (β : w846893.v973332 dep) (hβ : β.1.2 < n) :
    (fun q : Unit × Fin n => w737658 n β ((β, false), q.2)) = Pi.single ((), ⟨β.1.2, hβ⟩) 1 := by
  funext ⟨⟨⟩, k⟩
  simp [w737658, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem w486726 : w377113 := by
  intro p _ _ W n ζ ξ κ ι _ _ dep E y hj w515110 hE hw
  have cone : ∀ T, w268456 ξ E y T =
      ξ E (Matrix.of (G.v099498 dep y fun α : G.w536022 dep => Pi.single α (1 : v608917 p))) (G.wt dep (w344779 T) 0) := fun _ => rfl
  refine ⟨?_, fun β T hβ => ?_⟩
  · rw [cone, w291980]
    calc _ = ξ E _ ((0 : ℝ≥0) • (0 : G.w536022 dep × Fin n → ℝ≥0)) := by rw [zero_smul]
      _ = 0 := by rw [w515110.smul E _ 0 0 hE hw, w903466.v720974]
  · rw [cone, cone, w114718 n hβ, w515110.add E _ _ _ hE hw]
    congr 1
    let i : Unit ↪ G.w536022 dep := ⟨fun _ => (β, false), fun _ _ _ => rfl⟩
    rw [w515110.sub E _ i _ hE hw]
    · rw [← w725451 y β, ← w512947 n β (hj β)]
      rfl
    · rintro ⟨γ, k⟩ hγ
      rw [w737658]
      split_ifs with h
      · exact absurd ⟨(), h.1.symm⟩ hγ
      · rfl

end w439130.w906888.w731238.w151598
