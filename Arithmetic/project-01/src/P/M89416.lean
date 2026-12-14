import P.M29184
import P.M50536

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.w438592.w925543.w316091

open w439130.w772194

variable {N n : ℕ}

theorem w813733 (u v : v506607 N) : ‖u ⬝ᵥ v‖ ≤ N * ‖u‖ * ‖v‖ := by
  calc ‖u ⬝ᵥ v‖ = ‖∑ i, u i * v i‖ := rfl
    _ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖u‖ * ‖v‖ := by
        gcongr with i
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = N * ‖u‖ * ‖v‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem w909421 {k : ℕ} {B L : Fin k → v506607 N}
    (w637352 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) : LinearIndependent ℂ B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun w => L i ⬝ᵥ w) hg
  simpa [dotProduct_sum, dotProduct_smul, w637352] using h

theorem w301498 {k : ℕ} {B L : Fin k → v506607 N} {V : v506607 N}
    (w637352 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hV : V ∈ Submodule.span ℂ (Set.range B)) :
    V = ∑ a, (L a ⬝ᵥ V) • B a := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hV
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [dotProduct_sum, dotProduct_smul, w637352]

private theorem w402546 {X : Type*} [TopologicalSpace X] {f g : X → v506607 N}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => f x ⬝ᵥ g x :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hf).mul ((continuous_apply i).comp hg)

private theorem w576284 (G : MvPolynomial (Fin N) ℂ) : Continuous (w466165 G) :=
  continuous_pi fun _ => MvPolynomial.continuous_eval _

theorem w780660 (C : Cone N n) {T ρ : ℝ}
    {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N}
    (hE : ∀ y B L, C.w012146 y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ → ‖B‖ ≤ T → ‖L‖ ≤ T →
      (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → ∀ v ∈ closedBall (0 : v506607 (n + 1)) ρ,
        AnalyticAt ℂ E (y, L, v)) :
    ∃ ε > 0, ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ y B L v, C.w012146 y B → ‖y‖ ≤ T → 1 ≤ T * ‖y‖ → ‖B‖ ≤ T →
      ‖L‖ ≤ T → (∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) → ‖v‖ ≤ ρ → ∀ p, dist p (y, L, v) ≤ ε →
        AnalyticAt ℂ E p ∧ ‖E p‖ ≤ M₀ ∧ ‖fderiv ℂ E p‖ ≤ M₁ := by
  classical
  set S : Set (v506607 N × (Fin (n + 1) → v506607 N) × (Fin (n + 1) → v506607 N) × v506607 (n + 1)) :=
    {q | (∀ j, MvPolynomial.eval q.1 (C.eqn j) = 0) ∧ 1 ≤ T * ‖q.1‖ ∧ ‖q.1‖ ≤ T ∧
      (∀ a j, w466165 (C.eqn j) q.1 ⬝ᵥ q.2.1 a = 0) ∧ ‖q.2.1‖ ≤ T ∧ ‖q.2.2.1‖ ≤ T ∧
      (∀ a b, q.2.2.1 a ⬝ᵥ q.2.1 b = if a = b then 1 else 0) ∧ ‖q.2.2.2‖ ≤ ρ} with hS
  have hy : Continuous fun q : v506607 N × (Fin (n + 1) → v506607 N) × (Fin (n + 1) → v506607 N) × v506607 (n + 1) =>
      q.1 := continuous_fst
  have hB : Continuous fun q : v506607 N × (Fin (n + 1) → v506607 N) × (Fin (n + 1) → v506607 N) × v506607 (n + 1) =>
      q.2.1 := continuous_snd.fst
  have hL : Continuous fun q : v506607 N × (Fin (n + 1) → v506607 N) × (Fin (n + 1) → v506607 N) × v506607 (n + 1) =>
      q.2.2.1 := continuous_snd.snd.fst
  have w573381 : Continuous fun q : v506607 N × (Fin (n + 1) → v506607 N) × (Fin (n + 1) → v506607 N) × v506607 (n + 1) =>
      q.2.2.2 := continuous_snd.snd.snd
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · simp only [hS, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (isClosed_iInter fun j => isClosed_eq
        ((MvPolynomial.continuous_eval _).comp hy) continuous_const) ?_
      refine IsClosed.inter (isClosed_le continuous_const (continuous_const.mul hy.norm)) ?_
      refine IsClosed.inter (isClosed_le hy.norm continuous_const) ?_
      refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun j => isClosed_eq
        (w402546 ((w576284 _).comp hy) ((continuous_apply a).comp hB))
        continuous_const) ?_
      refine IsClosed.inter (isClosed_le hB.norm continuous_const) ?_
      refine IsClosed.inter (isClosed_le hL.norm continuous_const) ?_
      refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
        (w402546 ((continuous_apply a).comp hL) ((continuous_apply b).comp hB))
        continuous_const) ?_
      exact isClosed_le w573381.norm continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max T ρ, fun q hq => ?_⟩
      rw [mem_closedBall_zero_iff]
      simp only [Prod.norm_def]
      obtain ⟨-, -, h1, -, h2, h3, -, h4⟩ := hq
      exact max_le (h1.trans (le_max_left _ _)) (max_le (h2.trans (le_max_left _ _))
        (max_le (h3.trans (le_max_left _ _)) (h4.trans (le_max_right _ _))))
  set K := (fun q : v506607 N × (Fin (n + 1) → v506607 N) × (Fin (n + 1) → v506607 N) × v506607 (n + 1) =>
    (q.1, q.2.2.1, q.2.2.2)) '' S with hK
  have hKc : IsCompact K := hSc.image (hy.prodMk (hL.prodMk w573381))
  have hframe : ∀ q ∈ S, C.w012146 q.1 q.2.1 := by
    intro q hq
    obtain ⟨h0, h1, -, h2, -, -, h3, -⟩ := hq
    refine ⟨⟨fun h => ?_, h0⟩, fun a j => h2 a j, w909421 h3⟩
    rw [h, norm_zero, mul_zero] at h1
    exact absurd h1 (by norm_num)
  have hKU : K ⊆ {p | AnalyticAt ℂ E p} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hE q.1 q.2.1 q.2.2.1 (hframe q hq) hq.2.2.1 hq.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1
      q.2.2.2 (mem_closedBall_zero_iff.2 hq.2.2.2.2.2.2.2)
  obtain ⟨ε, hε, hεU⟩ := hKc.exists_cthickening_subset_open (isOpen_analyticAt ℂ E) hKU
  have w254792 : IsCompact (cthickening ε K) := hKc.cthickening
  obtain ⟨M₀, w140021⟩ := w254792.exists_bound_of_continuousOn (f := E)
    (fun p hp => (hεU hp).continuousAt.continuousWithinAt)
  obtain ⟨M₁, hM₁⟩ := w254792.exists_bound_of_continuousOn (f := fderiv ℂ E)
    (fun p hp => (AnalyticAt.fderiv (hεU hp)).continuousAt.continuousWithinAt)
  refine ⟨ε, hε, max M₀ 0, max M₁ 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro y B L v w310462 hy1 hy2 w109975 w452441 hd w865778 p hp
  have hq : (y, B, L, v) ∈ S := ⟨w310462.1.2, hy2, hy1, fun a j => w310462.2.1 a j, w109975, w452441, hd, w865778⟩
  have w859421 : p ∈ cthickening ε K := mem_cthickening_of_dist_le p (y, L, v) ε K ⟨_, hq, rfl⟩ hp
  exact ⟨hεU w859421, (w140021 p w859421).trans (le_max_left _ _), (hM₁ p w859421).trans (le_max_left _ _)⟩

theorem w848511 (C : Cone N n) {y : v506607 N} {B L : Fin (n + 1) → v506607 N} {ρ : ℝ}
    {E : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1) → v506607 N}
    (w477261 : ∀ V, C.v864413 y V → V ∈ Submodule.span ℂ (Set.range B))
    (w637352 : ∀ a b, L a ⬝ᵥ B b = if a = b then 1 else 0) (hρ : 0 < ρ) (w076856 : E (y, L, 0) = y)
    (hE : ∀ v ∈ closedBall (0 : v506607 (n + 1)) ρ, AnalyticAt ℂ E (y, L, v) ∧ E (y, L, v) ∈ C.w715738 ∧
      ∀ a, L a ⬝ᵥ (E (y, L, v) - y) = v a) (c : v506607 (n + 1)) :
    fderiv ℂ E (y, L, 0) (0, 0, c) = ∑ a, c a • B a := by
  have h0 : (0 : v506607 (n + 1)) ∈ closedBall (0 : v506607 (n + 1)) ρ := mem_closedBall_self hρ.le
  have hdiff : HasFDerivAt E (fderiv ℂ E (y, L, 0)) (y, L, 0) :=
    (hE 0 h0).1.differentiableAt.hasFDerivAt
  set u := fderiv ℂ E (y, L, 0) (0, 0, c) with hu
  have hγ : HasDerivAt (fun t : ℂ => ((y, L, t • c) : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1)))
      ((0 : v506607 N), (0 : Fin (n + 1) → v506607 N), c) 0 := by
    have := (hasDerivAt_id (0 : ℂ)).smul_const c
    simp only [id, one_smul] at this
    exact (hasDerivAt_const _ y).prodMk ((hasDerivAt_const _ L).prodMk this)
  have hφ : HasDerivAt (fun t : ℂ => E (y, L, t • c)) u 0 := by
    have h1 : HasFDerivAt E (fderiv ℂ E (y, L, 0))
        ((fun t : ℂ => ((y, L, t • c) : v506607 N × (Fin (n + 1) → v506607 N) × v506607 (n + 1))) 0) := by
      simpa using hdiff
    exact h1.comp_hasDerivAt (0 : ℂ) hγ
  have w000881 : ∀ᶠ t : ℂ in 𝓝 0, t • c ∈ closedBall (0 : v506607 (n + 1)) ρ := by
    have hc : Continuous fun t : ℂ => t • c := continuous_id.smul continuous_const
    have : Tendsto (fun t : ℂ => t • c) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
    exact this (closedBall_mem_nhds _ hρ)
  have htan : C.v864413 y u := by
    intro j
    have hd := w839052.w079593 (C.eqn j) hφ
    have hz : HasDerivAt (fun t : ℂ => MvPolynomial.eval (E (y, L, t • c)) (C.eqn j)) 0 0 := by
      refine (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [w000881] with t ht
      exact (hE _ ht).2.1.2 j
    have := hd.unique hz
    simpa [w466165, dotProduct, w076856] using this
  have w721131 : ∀ a, L a ⬝ᵥ u = c a := by
    intro a
    have hi : ∀ i, HasDerivAt (fun t : ℂ => L a i * (E (y, L, t • c) - y) i) (L a i * u i) 0 := fun i =>
      ((hasDerivAt_pi.1 (hφ.sub_const y)) i).const_mul (L a i)
    have hd : HasDerivAt (fun t : ℂ => L a ⬝ᵥ (E (y, L, t • c) - y)) (L a ⬝ᵥ u) 0 := by
      have := HasDerivAt.sum (u := Finset.univ) (fun i _ => hi i)
      rw [Finset.sum_fn] at this
      simpa [dotProduct] using this
    have hl : HasDerivAt (fun t : ℂ => L a ⬝ᵥ (E (y, L, t • c) - y)) (c a) 0 := by
      refine (hasDerivAt_mul_const (c a)).congr_of_eventuallyEq ?_
      filter_upwards [w000881] with t ht
      rw [(hE _ ht).2.2 a]
      simp
    exact hd.unique hl
  rw [w301498 w637352 (w477261 u htan)]
  simp only [w721131]

end w439130.w772194.w438592.w925543.w316091
