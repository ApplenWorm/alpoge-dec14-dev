module
public import P.M53298
public import P.M77983

@[expose] public section

namespace w439130.V.w850248

theorem w564911 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : w693344 d u = w965591 d u :=
  (Matrix.det_transpose _).symm

theorem v013988 {K F : Type} [Field K] [Field F] (z : v294081 K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem w297016 (h : w248227) : w866641 := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem w330053 (h : w877112) : w439130.V.v910554 := by
  classical
  intro X K₀ _ _ w800936 ι n w107538 T₀ hT B _ u _ w513829
  obtain ⟨ψ, S, G, N, hψ, hS, w903318, H⟩ := h X.K X.κ K₀ w800936 X.w775708 X.fg ι n X.s w107538 T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (w693344 w107538 (u a)))), N, hS,
    fun c hc => by simp [w903318 hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (w693344 w107538 (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [v013988 z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => v013988 z c ▸ hw c hc) a (w564911 w107538 (u a) ▸ w513829 a)
    have ex : z.val ψ * z.val (ι (w693344 w107538 (u a))) = z.φ x := by
      rw [v013988 z ⟨ψ, m₁⟩, v013988 z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← w564911]; rfl))
    have w445233 : z.val (w693344 X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [w564911, ← hy, v013988]
    exact ⟨e, w445233 ▸ ne, by rw [ex, w445233]; exact le₁, by rw [ex, w445233]; exact le₂⟩

end w439130.V.w850248
