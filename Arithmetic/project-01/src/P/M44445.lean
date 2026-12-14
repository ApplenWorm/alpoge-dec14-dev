module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

open w194980

theorem w007558 : w421721 := by
  intro hΨ w346771 p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ 𝒟 μ ε δ₀ δ w287526 ϖ y t e β
    ⟨ω, hω⟩ h₀ hs hε he hdiff
  obtain ⟨Ψ, w886878, w694793⟩ := hΨ p g n n' ι B S R K 𝒟
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin g → (L → A) →ₗ[A] A, ∀ b x, Λ b x = ∑ l, x l * e (Ψ b (ω l)) :=
    ⟨fun b =>
      { toFun := fun x => ∑ l, x l * e (Ψ b (ω l))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have w107972 : ∀ b η, Λ b (μ.v157218 y η) = e (Ψ b η) := by
    intro b η
    conv_rhs => rw [hω η, map_sum, map_sum]
    simp [hΛ, w428298.v157218, Algebra.smul_def, he]
  have hu : ∀ a b, Λ b (μ.v157218 y (w287526 a) + ∑ s, t s • μ.v157218 y (ϖ s a)) =
      if a = b then y ε else 0 := by
    intro a b
    simp [map_sum, w107972, w694793 _ _ _ h₀, w694793 _ _ _ (hs _), he, apply_ite y]
  have hd : ∀ b j, Λ b (μ.v157218 y (𝒟.v690442 (μ.func (β j)))) = 0 := by
    intro b j
    rw [w107972, w886878, map_zero]
  have hli : LinearIndependent A (Sum.elim
      (fun a => μ.v157218 y (w287526 a) + ∑ s, t s • μ.v157218 y (ϖ s a))
      fun j => μ.v157218 y (𝒟.v690442 (μ.func (β j)))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hl : ∀ a, c (.inl a) = 0 := fun b => by
      have h := congrArg (Λ b) hc
      rw [Fintype.sum_sum_type, map_add, map_sum, map_sum] at h
      simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hu, hd, smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero,
        map_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hε
    have hr := Fintype.linearIndependent_iff.mp hdiff (fun j => c (.inr j))
      (by simpa [Fintype.sum_sum_type, hl] using hc)
    rintro (a | j)
    exacts [hl a, hr j]
  obtain ⟨γ, hγ⟩ := w346771 A (Fin g ⊕ Fin r) L _ hli
  exact ⟨γ, by rwa [w428298.w160236]⟩

end w439130.w611278.v160468
