module
public import P.M88599

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

private lemma w432358 {X : Type} [MetricSpace X] {f : X → ℂ} (hf : Continuous f)
    (x : X) : ∃ r : ℝ, 0 < r ∧ ∀ y, dist y x < r → ‖f y‖ ≤ ‖f x‖ + 1 := by
  obtain ⟨r, hr, h⟩ := Metric.continuous_iff.1 hf x 1 one_pos
  refine ⟨r, hr, fun y hy => ?_⟩
  have h1 := h y hy
  rw [dist_eq_norm] at h1
  linarith [norm_sub_norm_le (f y) (f x)]

private lemma w004109 {a b c : ℂ} {x y z : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) (hc : ‖c‖ ≤ z) :
    ‖a * b * c‖ ≤ x * y * z := by
  have hx : 0 ≤ x := (norm_nonneg _).trans ha
  have hy : 0 ≤ y := (norm_nonneg _).trans hb
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hx) hc (norm_nonneg _) (mul_nonneg hx hy)

private lemma w800711 (γ : SL(2, ℤ)) (z w : ℍ) : dist (γ • z) (γ • w) = dist z w := by
  have h : ∀ x : ℍ, γ • x = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) • x := fun x => rfl
  rw [h, h, dist_smul]

theorem w733909 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) {τ₁ τ₂ : ℍ}
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)) (hs : ∀ X ∈ s, w109447 ψ X ∧ w891620 X τ₁ τ₂ ∧ -X ∉ s)
    {T₁ T₂ : ℍ → ℂ} (hc₁ : Continuous T₁) (hc₂ : Continuous T₂)
    (hv₁ : ∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₁ ≠ γ • τ₁) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₁) ≤ ε →
        ‖T₁ z‖ ≤ C * ε ^ (N * s.card))
    (hv₂ : ∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₂ ≠ γ • τ₂) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₂) ≤ ε →
        ‖T₂ z‖ ≤ C * ε ^ (N * s.card))
    (g h : SL(2, ℤ)) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε → dist z₂ τ₂ ≤ ε →
      ‖R ψ (g • z₁) (h • z₂) * T₁ (g • z₁) * T₂ (h • z₂)‖ ≤ C * ε ^ (N * s.card) := by
  classical
  set μ := N * s.card with hμ
  have w797648 : Continuous fun q : ℍ × ℍ => R ψ q.1 q.2 := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.pos.2.ne'
    have hb : ∀ i, Continuous (b i) := fun i => (hR.expansion i).1.continuous
    have heq : (fun q : ℍ × ℍ => R ψ q.1 q.2) =
        fun q => (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i q.1 * b i' q.2 := by
      funext q
      rw [← hR.tensor ψ q.1 q.2 hψ, inv_mul_cancel_left₀ hn]
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun i' _ => (continuous_const.mul ((hb i).comp continuous_fst)).mul ((hb i').comp continuous_snd))
  have hR₁ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ w₁ w₂,
      R ψ (δ • w₁) w₂ = R ψ w₁ w₂ := by
    intro δ hδ w₁ w₂
    rw [(hR.w635701 ψ δ 1 w₁ w₂ hψ).2, hδ, mul_one]
  have hR₂ : ∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ w₁ w₂,
      R ψ w₁ (δ • w₂) = R ψ w₁ w₂ := by
    intro δ hδ w₁ w₂
    have h := (hR.w635701 ψ 1 δ w₁ w₂ hψ).1
    rwa [hδ, one_mul] at h
  obtain ⟨rR, hrR, w126389⟩ := w432358 w797648 (g • τ₁, h • τ₂)
  obtain ⟨r₁, hr₁, hM₁⟩ := w432358 hc₁ (g • τ₁)
  obtain ⟨r₂, hr₂, hM₂⟩ := w432358 hc₂ (h • τ₂)
  set w202300 := ‖R ψ (g • τ₁) (h • τ₂)‖ + 1 with w867239
  set M₁ := ‖T₁ (g • τ₁)‖ + 1 with w550873
  set M₂ := ‖T₂ (h • τ₂)‖ + 1 with w570024
  have w457901 : ∀ z₁ z₂ : ℍ, dist z₁ τ₁ < rR → dist z₂ τ₂ < rR → ‖R ψ (g • z₁) (h • z₂)‖ ≤ w202300 := by
    intro z₁ z₂ h₁ h₂
    refine w126389 (g • z₁, h • z₂) ?_
    rw [Prod.dist_eq, w800711, w800711]
    exact max_lt h₁ h₂
  have hb₁ : ∀ z₁ : ℍ, dist z₁ τ₁ < r₁ → ‖T₁ (g • z₁)‖ ≤ M₁ := fun z₁ h₁ =>
    hM₁ _ (by rwa [w800711])
  have hb₂ : ∀ z₂ : ℍ, dist z₂ τ₂ < r₂ → ‖T₂ (h • z₂)‖ ≤ M₂ := fun z₂ h₂ =>
    hM₂ _ (by rwa [w800711])
  have w740289 : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ τ₁ ≤ ε →
      dist z₂ τ₂ ≤ ε → ‖R ψ (g • z₁) (h • z₂) * T₁ (g • z₁) * T₂ (h • z₂)‖ ≤ C * ε ^ μ := by
    by_cases hA₁ : ∃ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ δ • τ₁ = g • τ₁
    · by_cases hA₂ : ∃ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ δ • τ₂ = h • τ₂
      · obtain ⟨δ₁, hδ₁, hτ₁⟩ := hA₁
        obtain ⟨δ₂, hδ₂, hτ₂⟩ := hA₂
        obtain ⟨C, r₀, hr₀, hC⟩ := hR.order ψ τ₁ τ₂ s hψ hs
        refine ⟨C * M₁ * M₂, min r₀ (min r₁ r₂), lt_min hr₀ (lt_min hr₁ hr₂),
          fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
        have hε₀ : ε < r₀ := hε.trans_le (min_le_left _ _)
        have hε₁ : ε < r₁ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hε₂ : ε < r₂ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have w924505 : R ψ (g • z₁) (h • z₂) = R ψ (δ₁⁻¹ • g • z₁) (δ₂⁻¹ • h • z₂) := by
          symm
          rw [← hR₁ δ₁ hδ₁, smul_inv_smul, ← hR₂ δ₂ hδ₂, smul_inv_smul]
        have hd₁ : dist (δ₁⁻¹ • g • z₁) τ₁ ≤ ε := by
          rw [show τ₁ = δ₁⁻¹ • g • τ₁ by rw [← hτ₁, inv_smul_smul], w800711, w800711]
          exact h₁
        have hd₂ : dist (δ₂⁻¹ • h • z₂) τ₂ ≤ ε := by
          rw [show τ₂ = δ₂⁻¹ • h • τ₂ by rw [← hτ₂, inv_smul_smul], w800711, w800711]
          exact h₂
        refine (w004109 (w924505 ▸ hC _ _ ε hε₀ hd₁ hd₂) (hb₁ z₁ (h₁.trans_lt hε₁))
          (hb₂ z₂ (h₂.trans_lt hε₂))).trans_eq ?_
        ring
      · obtain ⟨C, r₀, hr₀, hC⟩ := hv₂ h fun δ hδ he => hA₂ ⟨δ, hδ, he⟩
        refine ⟨w202300 * M₁ * C, min r₀ (min rR r₁), lt_min hr₀ (lt_min hrR hr₁),
          fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
        have hε₀ : ε < r₀ := hε.trans_le (min_le_left _ _)
        have w537197 : ε < rR := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hε₁ : ε < r₁ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        refine (w004109 (w457901 z₁ z₂ (h₁.trans_lt w537197) (h₂.trans_lt w537197))
          (hb₁ z₁ (h₁.trans_lt hε₁)) (hC _ ε hε₀ (by rwa [w800711]))).trans_eq ?_
        ring
    · obtain ⟨C, r₀, hr₀, hC⟩ := hv₁ g fun δ hδ he => hA₁ ⟨δ, hδ, he⟩
      refine ⟨w202300 * C * M₂, min r₀ (min rR r₂), lt_min hr₀ (lt_min hrR hr₂),
        fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
      have hε₀ : ε < r₀ := hε.trans_le (min_le_left _ _)
      have w537197 : ε < rR := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hε₂ : ε < r₂ := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      refine (w004109 (w457901 z₁ z₂ (h₁.trans_lt w537197) (h₂.trans_lt w537197))
        (hC _ ε hε₀ (by rwa [w800711])) (hb₂ z₂ (h₂.trans_lt hε₂))).trans_eq ?_
      ring
  exact w740289

end w387988
