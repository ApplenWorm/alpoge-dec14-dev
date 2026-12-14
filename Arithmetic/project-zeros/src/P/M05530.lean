module
public import P.M91130
public import P.M66799
public import P.M86618
public import P.M52190
public import P.M01033
public import P.M10148

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w652680

open w920300.Base w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v599355

open Classical

theorem w065388 : ∀ C₀ C w915899 : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ U β : ℝ) (n κ w625294 N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → w665743.w864537 ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log w625294 ≤ w915899 * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      w737879 w sc h η β n (Fin κ) q q₁ (fun α => w891380 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log w625294 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (w737879 w sc h η β n (Fin κ × Fin N) q q₁
        (w102161 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (w122754 κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (w122754 κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (w122754 κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C w915899 hC₀ hC
  refine ⟨w920300.Base.w013444.w909082 C₀ C w915899, w920300.Base.w013444.w640996 hC₀ hC, ?_⟩
  intro ϑ A w370961 K
  refine ⟨w920300.Base.w013444.w849719 C₀ K, ?_⟩
  intro ce B
  refine ⟨w920300.Base.w013444.w411516 C₀ C w915899 ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ w625294 N q q₁ _ _ hx hS hε hκ hxn hnx _ _ w719298 w671688 w271105 _ _ hN1 hN2 w360284 I
  have H : w920300.Base.w013444.w306008 C₀ C w915899 ϑ B K ce x sc h ε Θ n κ w625294 N :=
    w920300.Base.w013444.w620569 hC₀ hC w370961 hx hS hε hκ hxn hnx w719298 w671688 w271105 hN1 hN2 w360284
  have w140021 : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (w122754 κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [w122754, Fintype.card_prod, Fintype.card_fin]
  rw [w140021] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.w304993]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.w354834)) (Real.sqrt_nonneg _)
  have w043364 : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := w920300.v599355.w737879.w427422 H.w315591 N hN1 H.w998467 H.w371881 H.w934843 w043364 H.w671745 hδ hδ₁ I
  obtain ⟨I₂, -⟩ := w920300.Base.w737879.mono I₁ H.v050269 H.v351515 H.w595755 H.v798563 le_rfl le_rfl
    (H.w564146 A) H.w418468 H.w602064 H.w692784
  exact ⟨I₂⟩

end w920300.Base.w652680
