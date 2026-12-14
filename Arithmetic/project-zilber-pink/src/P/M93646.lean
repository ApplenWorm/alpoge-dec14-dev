import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.w909238.w038516
open MvPolynomial Filter Topology Metric Matrix

theorem w220534 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {β : E → F} {g : F → ℂ}
    {T : F → Prop} {w₀ : E} (h : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ β w ∧ T (β w)) (d : ∀ y, T y → DifferentiableAt ℂ g y)
    (c : ∀ c : ℂ → F, DifferentiableOn ℂ c (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, T (c t)) → deriv (fun t => g (c t)) 0 = 0) :
    ∀ᶠ w in 𝓝 w₀, g (β w) = g (β w₀) := by
  obtain ⟨ε, o, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [ball_mem_nhds w₀ (show 0 < ε / 3 by positivity)] with w m
  have k : ∀ t : ℂ, ‖t‖ ≤ 3 → DifferentiableAt ℂ (fun t : ℂ => β (w₀ + t • (w - w₀))) t ∧ T (β (w₀ + t • (w - w₀))) := fun t l => by
    have := h (y := w₀ + t • (w - w₀)) (by
      rw [dist_self_add_left, norm_smul]
      linarith [mul_le_mul_of_nonneg_right l (norm_nonneg (w - w₀)), mem_ball_iff_norm.1 m])
    exact ⟨this.1.comp t (by fun_prop), this.2⟩
  have := isOpen_ball.is_const_of_deriv_eq_zero (f := fun t : ℂ => g (β (w₀ + t • (w - w₀)))) (convex_ball (0 : ℂ) 2).isPreconnected
    (fun t l => have := k t (by linarith [mem_ball_zero_iff.1 l]); ((d _ this.2).comp t this.1).differentiableWithinAt)
    (fun t l => ?_) (x := 1) (y := 0) (by simp) (by simp)
  · simpa using this
  have u := fun s (a : s ∈ ball (0 : ℂ) 1) => k (t + s) (by linarith [mem_ball_zero_iff.1 l, mem_ball_zero_iff.1 a, norm_add_le t s])
  have := c (fun s => β (w₀ + (t + s) • (w - w₀))) (fun s a => ((u s a).1.comp s (f := (t + ·)) (by fun_prop)).differentiableWithinAt) fun s a => (u s a).2
  rwa [deriv_comp_const_add (fun t : ℂ => g (β (w₀ + t • (w - w₀)))), add_zero] at this

theorem w361913 {X Y ι : Type} [TopologicalSpace X] [SecondCountableTopology X] {B : Set X} {g : X → Y} {τ : X → ι} (c : (Set.range τ).Countable)
    (l : ∀ b ∈ B, ∀ᶠ y in 𝓝 b, τ y = τ b → g y = g b) : (g '' B).Countable := by
  refine (c.biUnion (t := fun i _ => g '' {b ∈ B | τ b = i}) fun i _ => ?_).mono ?_
  · obtain ⟨t, -, p, q⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun b => {y | g y = g b}) (s := {b ∈ B | τ b = i})
      fun b m => eventually_nhdsWithin_iff.2 ((l b m.1).mono fun y k n => k (n.2.trans m.2.symm))
    refine (p.image g).mono ?_
    rintro _ ⟨b, m, rfl⟩
    obtain ⟨x, u, e⟩ := Set.mem_iUnion₂.1 (q m)
    exact ⟨x, u, Eq.symm e⟩
  · rintro _ ⟨b, m, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨_, ⟨b, rfl⟩, b, ⟨m, rfl⟩, rfl⟩

theorem w510753 {ι : Type} {K : Subfield ℂ} {P : MvPolynomial ι ℂ} : (∀ m, P.coeff m ∈ K) ↔ P ∈ Set.range (MvPolynomial.map K.subtype) :=
  ⟨fun h => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 m; exact ⟨⟨_, h n⟩, rfl⟩, by rintro ⟨P, rfl⟩ m; rw [coeff_map]; exact Subtype.prop _⟩
theorem w876644 {ι κ : Type} {K : Subfield ℂ} {P : MvPolynomial ι ℂ} (f : ι → κ) (h : ∀ m, P.coeff m ∈ K) : ∀ m, (rename f P).coeff m ∈ K := by
  obtain ⟨P, rfl⟩ := w510753.1 h
  exact w510753.2 ⟨_, map_rename _ _ _⟩
theorem w684624 {σ : Type} [Fintype σ] (K : Subfield ℂ) [Countable K] : (Set.range fun b : σ → ℂ =>
    zeroLocus ℂ (Ideal.span {P : MvPolynomial σ ℂ | (∀ m, P.coeff m ∈ (K : Set ℂ)) ∧ eval b P = 0})).Countable := by
  have : Countable (MvPolynomial σ K) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans (by simp))
  refine ((Set.countable_ofPred_finite_subset (Set.countable_range (MvPolynomial.map (σ := σ) K.subtype))).image
    fun T => zeroLocus ℂ (Ideal.span T)).mono ?_
  rintro _ ⟨b, rfl⟩
  obtain ⟨T, a, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial σ ℂ)
    {P : MvPolynomial σ ℂ | (∀ m, P.coeff m ∈ (K : Set ℂ)) ∧ eval b P = 0}).1 (IsNoetherian.noetherian _)
  exact ⟨T, ⟨T.finite_toSet, fun P m => w510753.1 (a m).1⟩, congrArg (zeroLocus ℂ) e.symm⟩

theorem w395834 {X μ : Type} [Fintype μ] {S : X → Prop} (v : X → μ → ℂ) {x₀ : X} (h : S x₀) : ∃ xs : μ → X, (∀ m, S (xs m)) ∧
    ∀ c : μ → ℂ, (∀ m, ∑ i, c i * v (xs m) i = 0) → ∀ x, S x → ∑ i, c i * v x i = 0 := by
  classical
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ fun x : Subtype S => v x
  have := li.finite
  have := Fintype.ofFinite κ
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (li.fintype_card_le_finrank.trans_eq (Module.finrank_fintype_fun_eq_card ℂ))
  refine ⟨fun m => (Function.extend e a (fun _ => ⟨x₀, h⟩) m).1, fun m => Subtype.prop _, fun c z x m => ?_⟩
  refine (s.ge.trans (Submodule.span_le (p := LinearMap.ker (dotProductBilin ℂ ℂ c)).2 ?_)) (Submodule.subset_span ⟨⟨x, m⟩, rfl⟩)
  rintro _ ⟨k, rfl⟩
  have := z (e k)
  simp only [e.injective.extend_apply] at this
  exact this

end w399838.w909238.w038516
