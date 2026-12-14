import P.M47792
import P.M94561

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w146692
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X] {C : w166840 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem w789895 (sh : w742713) (hC : C.w169128) (h : C.w038698 β e σ r) {f : X → ℂ}
    (hf : C.w750543 f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (w940834 (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (v728938.w236005 (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, w040810⟩ := w334082 sh hC (hmem s₀ hs₀).1
  have w000881 := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [w040810] at w000881
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => w946858 (β i) (e i) s := by
    filter_upwards [ht.eventually w000881, hD] with s hs w599326
    simp only [Function.comp_apply]
    rw [← v728938.w036956 h i w599326, hs]
  have w060693 : DifferentiableAt ℂ (f ∘ τ) fun _ => w946858 (β i) (e i) s₀ := by
    rw [← v728938.w036956 h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => w946858 (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => v728938.w661765 _ _ hs₀.1
  exact ((w060693.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem w854148 (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖w946858 b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖w946858 none e s‖ ^ 2 = 1 := by
      simp only [w946858, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖w946858 (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem w014690 (sh : w742713) (hC : C.w169128) (h : C.w038698 β e σ r) {f : X → ℂ}
    (hf : C.w418478 f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := v728938.w090159 he h.1
  obtain ⟨a, K, hK, hb⟩ := (w822464 hf).exists
  obtain ⟨c, hc⟩ := w854148 (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => w946858 (β i) (e i) s) C.Δ with w134855
  have w866059 : MeromorphicAt D 0 := v728938.w257319 _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine w551987 (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((w789895 sh hC h hf.1 i).differentiableAt ((v728938.w236005 _ _).mem_nhds hs))
      exact ((w247572 C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => v728938.w661765 _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [v728938.w273930, v728938.w036956 h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖w946858 (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖w946858 (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (w866059.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have w713276 : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [v728938.w036956 h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ w713276)

end w439130.w705092.v776857.w146692
