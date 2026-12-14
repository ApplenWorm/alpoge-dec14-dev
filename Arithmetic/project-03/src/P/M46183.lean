module
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private lemma w591431 {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' w644953 : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • w644953) (h' : ω' = algebraMap L E a' • w644953) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma w465355 {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : w935068 g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {w568087 : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (w546330 : w667951 M τ = w568087 • (i ∘ y))
    (w800715 : b₀ ≤ (⨆ c, ‖w667951 M τ c‖) ^ 4 * (τ.map Complex.im).det) : w568087 ≠ 0 := by
  rintro rfl
  rw [w546330] at w800715
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at w800715
  norm_num at w800715
  linarith

theorem w838406 : w314955 := by
  intro w320415 hNF w806241 hTS hTR g
  obtain ⟨M₁, hM₁, w670863⟩ := hNF g
  obtain ⟨M₂, hM₂, w257731⟩ := w806241 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM w157548 τ hτ L _ _ i y w031074 hζ w799057 F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, w800715, hconst, -, hsep⟩ :=
    w257731 M hM (dvd_trans (dvd_mul_left M₂ M₁) w157548)
  obtain ⟨m₀, hm₀⟩ := w670863 M hM (dvd_trans (dvd_mul_right M₁ M₂) w157548) τ hτ L i y w031074 hζ F ρ
    hcone
  obtain ⟨w568087, w546330⟩ := w031074
  have hε : w566588 (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have w441061 : RingHom.ker ρ = w669031 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have w912463 := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ w568087 hτ (by rw [hε]; exact w441061)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun w546330 c)
  rw [hε] at w912463
  have w197073 : w568087 ≠ 0 := w465355 hb₀ w546330 (w800715 τ hτ)
  have hc₀ : w568087 ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ w197073) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : w935068 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have w974988 := hsep τ hτ L i y ⟨w568087, w546330⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm w441061
  have hconst' := hconst τ hτ L i y ⟨w568087, w546330⟩ hζ w799057 F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm w441061
  obtain ⟨a, ha, w960052⟩ :=
    w320415 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm w441061 w974988 hconst' hc₀
      w912463 hm
  obtain ⟨a', ha', w234025⟩ :=
    w320415 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm w441061 w974988 hconst' hc₀
      w912463 hm'
  exact w591431 ha ha' w960052 w234025

end w439130.w611278
