import P.M20961

noncomputable section
namespace w439130.w078010
open NumberField

private lemma w130984 (hD : v628191) {F ι : Type} [Field F] {n : ℕ}
    (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (i : Fin n) : (v259879 M τ).2 i i ≠ 0 := by
  unfold v259879
  split_ifs with h
  · obtain ⟨Y, B, w881476⟩ := hD F ι n M τ h
    have hs : v409455 M τ (Classical.epsilon fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        v409455 M τ p.1 p.2).1 (Classical.epsilon fun p : Matrix ι (Fin n) F ×
        Matrix (Fin n) (Fin n) F => v409455 M τ p.1 p.2).2 :=
      Classical.epsilon_spec (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F =>
        v409455 M τ p.1 p.2) ⟨(Y, B), w881476⟩
    intro h0
    have hi := hs.2.2.1 i
    rw [h0, zero_mul] at hi
    exact h i.succ hi.symm
  · simp

private lemma w277821 {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r)
    (b : Bool) : d.w885375 b ≠ 0 := by
  have w269974 : d.v563462 ≠ 0 := (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  cases b <;> simp [w329416.w885375, w269974]

theorem w085064 : w780491 := by
  intro hD F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w552858, -, -, -, -, hK, -⟩ := hP
  refine ⟨fun l => w552858.ne_zero l, fun a => ⟨(hK.1 a).1, w277821 d a⟩, fun j => ⟨?_, ?_⟩⟩
  · exact hC.2.2.1 j
  · intro f i
    exact w130984 hD _ _ i

end w439130.w078010
