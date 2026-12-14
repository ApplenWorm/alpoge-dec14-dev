import P.M16284
import P.M91550

noncomputable section
namespace w439130.w906888
open NumberField Polynomial w439130.D v896959 w439130.D.w980936

variable {F : Type} [Field F] [NumberField F]

theorem w514598 {μ h X Z M U₂ U₁ : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h) (w168011 : μ * Real.exp h ≤ 2 * X)
    (w815779 : X ≤ 3 * μ * Real.exp h) (w512847 : Z ≤ 2 * X) (hM : M ≤ 9 * μ ^ 2) (hU₂ : U₂ ≤ μ * X) (w019127 : 0 ≤ Z)
    (hU₁ : U₁ * X ≤ M + U₂ * Z) : U₁ ≤ (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h := by
  have w845982 : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hX : 0 < X := by nlinarith [Real.exp_pos h]
  have a1 : 9 * μ ^ 2 ≤ 18 * μ * X := by nlinarith
  have a2 : U₂ * Z ≤ μ * X * (2 * X) := mul_le_mul hU₂ w512847 w019127 (by nlinarith)
  have h2 : U₁ * X ≤ (18 * μ + 2 * μ * X) * X := by nlinarith
  have h3 := le_of_mul_le_mul_right h2 hX
  have w747348 : 2 * μ * X ≤ 2 * μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left w815779 (by linarith)
  have w583709 : 18 * μ ≤ 18 * μ ^ 2 * Real.exp h := by nlinarith
  nlinarith

theorem w252748 (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) {μ h E : ℝ} (hμ : 2 ≤ μ) (hh : 0 ≤ h)
    (hE : 1 ≤ E) (h3μ : 3 * μ ≤ Real.exp (2 * E)) (x z m₀ u₁ w188269 : 𝓞 F) (hz : (z : F) = t * x)
    (hxw : ∀ w : InfinitePlace F, μ * Real.exp h ≤ 2 * w (x : F) ∧ w (x : F) ≤ 3 * μ * Real.exp h)
    (w952903 : ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * μ ^ 2 ∧ w (w188269 : F) ≤ μ * w (x : F))
    (hrel : m₀ = u₁ * x + w188269 * z) :
    w168457 x ≤ h + 2 * E ∧ w168457 z ≤ h + 2 * E + 1 ∧ w168457 m₀ ≤ 4 * E ∧ w168457 u₁ ≤ h + 4 * E + 2 ∧ w168457 w188269 ≤ h + 4 * E := by
  have w851370 := Real.exp_pos h
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have w439291 := w029619
  have w370334 : (3 * μ) * (3 * μ) ≤ Real.exp (4 * E) := by
    have := mul_le_mul h3μ h3μ (by positivity) (Real.exp_pos _).le
    rwa [← Real.exp_add, show 2 * E + 2 * E = 4 * E by ring] at this
  have hzt : ∀ w : InfinitePlace F, w (z : F) ≤ 2 * w (x : F) := by
    intro w
    rw [hz, map_mul]
    exact mul_le_mul_of_nonneg_right (ht w) (apply_nonneg w _)
  have hxW : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * E) := by
    intro w
    rw [Real.exp_add]
    have h1 := (hxw w).2
    have h2 := mul_le_mul_of_nonneg_right h3μ w851370.le
    linarith
  refine ⟨w439130.F.w108212 x _ (by linarith) hxW, w439130.F.w108212 z _ (by linarith) fun w => ?_,
    w439130.F.w108212 m₀ _ (by linarith) fun w => ?_, w439130.F.w108212 u₁ _ (by linarith) fun w => ?_,
    w439130.F.w108212 w188269 _ (by linarith) fun w => ?_⟩
  · rw [Real.exp_add (h + 2 * E)]
    have h1 := hzt w
    have h2 := hxW w
    have h3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos (h + 2 * E)).le
    linarith
  · have := (w952903 w).1
    nlinarith
  · have e : (u₁ : F) * x = m₀ - w188269 * z := by rw [hrel]; push_cast; ring
    have h1 : w (u₁ : F) * w (x : F) ≤ w (m₀ :      F) + w (w188269 : F) * w (z : F) := by
      rw [← map_mul, e]
      refine (AbsoluteValue.sub_le_add _ _ _).trans ?_
      rw [map_mul]
      exact le_rfl
    have h4 := w514598 hμ hh (hxw                   w).1 (hxw w).2 (hzt w) (w952903 w).1 (w952903 w).2 (apply_nonneg w _) h1
    have h5 : (8 / 3) * ((3 * μ) * (3 * μ)) * Real.exp h ≤ Real.exp 2 * Real.exp (4 * E) * Real.exp h := by
      have := mul_le_mul (by linarith : (8 / 3      : ℝ) ≤ Real.exp 2) w370334 (by positivity) (Real.exp_pos 2).le
      exact mul_le_mul_of_nonneg_right this w851370.le
    have e2 : Real.exp (h + 4 * E + 2) = Real.exp   2 * Real.exp (4 * E) * Real.exp h := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [e2]
    linarith
  · rw [Real.exp_add]
    have h1 := (w952903 w).2
    have h2 := (hxw w).2
    have h3 : μ * w (x : F) ≤ μ * (3 * μ * Real.exp h) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 := mul_le_mul_of_nonneg_right w370334 w851370.le
    nlinarith

theorem w044000 (m₀ : 𝓞 F) (m : Fin 5 →₀ ℕ) :
    w168457 ((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
      MvPolynomial (Fin 5) (𝓞 F)).coeff m) ≤ w168457 m₀ + 2 := by
  have w716333 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have w477127 : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
      𝓞 F)) : F) ≤ 1 := by
    intro i j
    classical
    rw [MvPolynomial.coeff_X_mul']
    split_ifs
    · rw [MvPolynomial.coeff_X]
      split_ifs
      · simpa using w716333.le
      · simp [NumberField.house]
    · simp [NumberField.house]
  have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
      house ((m₀ : 𝓞 F) : F) := by
    classical
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact le_rfl
    · simp [NumberField.house]
  have w371883 := w763970 m₀
  have w308160 : 0 ≤ w168457 m₀ := Real.log_nonneg (le_max_left _ _)
  have w439291 := w029619
  have e0 : 1 ≤ Real.exp (w168457 m₀) := Real.one_le_exp w308160
  have w033666 : 6 * Real.exp (w168457 m₀) ≤ Real.exp 2 * Real.exp (w168457 m₀) :=
    mul_le_mul_of_nonneg_right w439291 (Real.exp_pos _).le
  have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
      MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤ Real.exp (w168457 m₀ + 2) := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
    push_cast
    calc _ ≤ house _ + house _ + house _ := by
          refine (w842730 _ _).trans ?_
          gcongr
          exact w842730 _ _
      _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, w477127 3 0, w477127 4 2]
      _ ≤ Real.exp 2 * Real.exp (w168457 m₀) := by linarith
      _ = Real.exp (w168457 m₀ + 2) := by rw [← Real.exp_add, add_comm]
  exact w212577 _ (by linarith) hb

theorem w093264 {a N : ℕ} {Λ : ℝ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w977590 a N G) (hΛ : 0 ≤ Λ)
    (hs : ∀ i m, w168457 ((G.coeff i).coeff m) ≤ Λ) (m : Fin 5 →₀ ℕ) : w168457 ((w118198 G).coeff m) ≤ N + Λ := by
  have hc : ∀ i m, house (((G.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := fun i m =>
    (w763970 _).trans (Real.exp_le_exp.2 (hs i m))
  have hb := w216068 hG (Real.exp_pos Λ).le hc m
  have hb' : house (((w118198 G).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
    refine hb.trans ?_
    rw [Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp (N : ℝ)]
  exact w212577 _ (by positivity) hb'

theorem w754498 {a N : ℕ} {Λ B : ℝ} (y : 𝓞 F) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B)
    (hy : house (y : F) ≤ N * ((a * N + 1) * Real.exp Λ * Real.exp B ^ a)) :
    w168457 y ≤ N + a * N + Λ + a * B := by
  have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * B) := by
    refine hy.trans ?_
    have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
    have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
    have w694113 : Real.exp B ^ a = Real.exp (a * B) := (Real.exp_nat_mul _ _).symm
    rw [w694113]
    calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * B))
        ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * B)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  exact w212577 _ (by positivity) hb

end w439130.w906888
