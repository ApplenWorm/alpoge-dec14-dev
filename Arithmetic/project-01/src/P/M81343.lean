import P.M91970
import P.M68319
import P.M21477

open MvPolynomial Metric Filter Topology w439130 w439130.w772194

namespace w675311
open w311042

theorem w503527 : w605869 → w112353 → w470576 → w397796 → w009306 → w969428 := by
  intro w302158 dp w684822 w684624 cp E _ _ p m A τ δ₀ δ y w747348 w583709 w462446 W π B c ⟨φ₀, p0⟩ w779923 sh
  have w641148 : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have w492572 : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := w641148 φ; (w779923 φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g w586492 => by
    obtain ⟨B₀, c₀, w971503, w302158⟩ := w302158 ℂ E p m A τ δ₀ δ y w747348 w583709 w462446
    obtain ⟨R, w588463, hR⟩ := w641148 φ₀
    obtain ⟨Φ, s, e, -⟩ := w302158 φ₀ R w588463 hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y w747348 w583709 w462446 g w586492).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y w747348 w583709 w462446 g₀ h0
    obtain ⟨B'', d, -, hd⟩ := w008230.w127987 Z.w739387
    have u0 : ∀ q ∈ Z.w715738, (eval q.1 Z.w739387 ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have w130284 : ∀ U t, Z.w166675 U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.w739387 ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (w464246 Z.w739387 _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, w649985⟩ := w684624 p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.w739387 ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (w492572 _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, w130284, fun ε ε0 U t s =>
        ⟨⟨(((w130284 U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => w684822 p _ ψ ξ v 0 (v224196 a ξ) b
          (w433197 (W := fun ξ => W (ev (ξ, t ξ))) (w464246 Z.w739387 _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact w354133 (W := fun ξ => W (ev (ξ, t ξ))) (w464246 Z.w739387 _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => w609506 hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (w779923 (ev q) R a b).2
    obtain ⟨f, g, -, e, w085608⟩ := h4 S
    have w085608 : f ≠ 0 := fun h => S0 (w085608 h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero w085608 g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (w492572 _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := w649985 (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', w586492, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero w586492 w085608) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, w085608, h⟩ := (step 1 one_ne_zero).1
  exact (step f w085608).2 h

end w675311
