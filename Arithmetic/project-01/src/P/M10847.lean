module

public import P.M60257

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

private theorem w389073 (g M : ℕ) :
    w399290 g M ⊆ zeroLocus ℂ (w211493 g M) :=
  fun x hx _ hp => (mem_vanishingIdeal_iff.1 hp) x hx

private theorem w433997 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ) :
    w184533 M τ (0, z₀, 1, 1) = w200916 M τ z₀ := by
  have h0 : w730529 τ 0 = τ := by simp [w730529]
  simp only [w184533, w011706, h0, one_smul]
  rfl

private theorem w193592 {M : ℕ} (T : Finset (w935068 g M)) (c : w935068 g M)
    (x : w935068 g M ⊕ w935068 g M → ℂ) :
    eval x (rename Sum.inl (w787330 T) * X (Sum.inr c)) =
      eval (fun c' => x (Sum.inl c')) (w787330 T) * x (Sum.inr c) := by
  rw [eval_mul, eval_rename, eval_X]
  rfl

theorem w657822 : w549922 := by
  intro w420677 w371800 w016013 w146159 w627014 g
  obtain ⟨M₁, hM₁, hI⟩ := w016013 g
  obtain ⟨M₂, hM₂, hC⟩ := w146159 g
  refine ⟨4 * M₁ * M₂, by positivity, fun M hM hdvd τ z₀ hτ hz₀ => ?_⟩
  have h4 : 4 ∣ M := ((dvd_mul_right 4 M₁).mul_right M₂).trans hdvd
  have h1 : M₁ ∣ M := ((dvd_mul_left M₁ 4).mul_right M₂).trans hdvd
  have h2 : M₂ ∣ M := (dvd_mul_left M₂ (4 * M₁)).trans hdvd
  obtain ⟨T, hT, hχ⟩ := w420677 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  have hp : w200916 M τ z₀ ∈ zeroLocus ℂ (w211493 g M) := by
    refine w389073 g M ⟨τ, hτ, z₀, 1, 1, ?_⟩
    simp only [one_smul]
    rfl
  have w183322 : eval (w200916 M τ z₀) (rename Sum.inl (w787330 T) * X (Sum.inr c)) ≠ 0 := by
    rw [w193592]
    exact mul_ne_zero hχ hc
  obtain ⟨ε, hε, hS, hsmooth, hinj⟩ := hI M hM h1 τ z₀ hτ
  have hV : IsOpen (Metric.ball (0 : w574215 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ))) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hw₀ : ((0, z₀, 1, 1) : (w574215 g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) ∈
      Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)) :=
    ⟨Metric.mem_ball_self hε, trivial⟩
  have hmaps : ∀ w ∈ Metric.ball (0 : w574215 g → ℂ) ε ×ˢ
      (Set.univ : Set ((Fin g → ℂ) × ℂ × ℂ)),
      w184533 M τ w ∈ zeroLocus ℂ (w211493 g M) := fun w hw =>
    w389073 g M
      ⟨w730529 τ w.1, hS w.1 (mem_ball_zero_iff.1 hw.1), w.2.1, w.2.2.1, w.2.2.2, rfl⟩
  obtain ⟨d, 𝒢, h𝒢, hD⟩ := w627014 _ (w211493 g M) (w371800 g M hM)
    (rename Sum.inl (w787330 T) * X (Sum.inr c)) (w200916 M τ z₀) hp w183322 _
    (w184533 M τ) _ _ hV hw₀ hsmooth hinj (w433997 M τ z₀) hmaps
    (hC M hM h2 τ z₀ hτ ⟨c, hc⟩)
  refine ⟨d, 𝒢, rename Sum.inl (w787330 T) * X (Sum.inr c), h𝒢, fun x hx hxh => ?_, hD⟩
  rw [w193592] at hxh
  exact ⟨hx, ⟨T, hT, left_ne_zero_of_mul hxh⟩, ⟨c, right_ne_zero_of_mul hxh⟩⟩

end w439130.w611278
