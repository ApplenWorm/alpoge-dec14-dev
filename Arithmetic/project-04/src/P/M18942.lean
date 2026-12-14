import P.M79214

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

section w086897
variable {X ι : Type*} [Fintype ι] {τ : ι → X} {F : Set X}

theorem w583274 {M : Type*} [AddCommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∑ᶠ x ∈ F, g x = ∑ i, g (τ i) := by
  rw [← finsum_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

theorem w952889 {M : Type*} [CommMonoid M] (h : BijOn τ univ F) (g : X → M) :
    ∏ᶠ x ∈ F, g x = ∏ i, g (τ i) := by
  rw [← finprod_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finprod_mem_univ,
    finprod_eq_prod_of_fintype]

theorem w296567 (h : BijOn τ univ F) (g : X → ℝ≥0∞) : ∑' x : F, g x = ∑ i, g (τ i) := by
  rw [← h.image_eq, tsum_image g h.injOn, tsum_univ (fun i => g (τ i)), tsum_fintype]

end w086897

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

theorem w266021 (hU : U.w169128) {ξ : v506607 n} (h : MvPolynomial.eval ξ U.Δ = 0) : U.v288850 ξ = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => hU.2.1 x hx.1 ?_
  rw [show U.p x = ξ from hx.2, h]

theorem w653116 (sh : w742713) (hU : U.w169128) {ξ : v506607 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : Fin U.v957260 → v506607 n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.w166675 (ball ξ r) (σ i)) ∧ ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.v288850 ζ) := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (w637747 U.Δ) ξ hξ
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 (ball ξ r) isOpen_ball (convex_ball ξ r) hs
  exact ⟨r, hr, σ, hs, h1, h2⟩

theorem w862612 (sh : w742713) (hU : U.w169128) {O : Set (v506607 n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (hΔ : ∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) {x : X} (hx : x ∈ U.Ω) (hp : U.p x ∈ O) :
    ∃ σ, U.w166675 O σ ∧ σ (U.p x) = x := by
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 O hO hc hΔ
  obtain ⟨i, -, hi⟩ := (h2 _ hp).surjOn (show x ∈ U.v288850 (U.p x) from ⟨hx, rfl⟩)
  exact ⟨σ i, h1 i, hi⟩

theorem w334082 (sh : w742713) (hU : U.w169128) {x : X} (hx : x ∈ U.Ω) :
    ∃ r > (0 : ℝ), ∃ σ, U.w166675 (ball (U.p x) r) σ ∧ σ (U.p x) = x := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 (w637747 U.Δ) _ (hU.2.1 x hx)
  exact ⟨r, hr, w862612 sh hU isOpen_ball (convex_ball _ r) hs hx (mem_ball_self hr)⟩

theorem w302841 (sh : w742713) (hU : U.w169128) {O O' : Set (v506607 n)} {σ σ' : v506607 n → X}
    (h : U.w166675 O σ) (h' : U.w166675 O' σ') {ξ : v506607 n} (hξ : ξ ∈ O) (w474137 : ξ ∈ O') (e : σ ξ = σ' ξ) :
    σ =ᶠ[𝓝 ξ] σ' := by
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  rw [e] at h1
  filter_upwards [(w195662 h' w474137).eventually h1, h'.1.mem_nhds w474137] with ζ h2 h3
  rwa [(h'.2.2 ζ h3).2] at h2

theorem w347426 (sh : w742713) (hU : U.w169128) {O : Set (v506607 n)} {σ σ' : v506607 n → X} (h : U.w166675 O σ)
    (h' : U.w166675 O σ') (hO : IsPreconnected O) {ξ : v506607 n} (hξ : ξ ∈ O) (e : σ ξ = σ' ξ) : EqOn σ σ' O := by
  have key : O ⊆ {ζ | σ =ᶠ[𝓝 ζ] σ'} := by
    refine hO.subset_left_of_subset_union (v := {ζ | ∀ᶠ η in 𝓝 ζ, σ η ≠ σ' η})
      isOpen_setOfPred_eventually_nhds isOpen_setOfPred_eventually_nhds ?_ ?_
      ⟨ξ, hξ, w302841 sh hU h h' hξ hξ e⟩
    · exact Set.disjoint_left.2 fun ζ h1 h2 => h2.self_of_nhds (Filter.EventuallyEq.eq_of_nhds h1)
    · intro ζ hζ
      by_cases hc : σ ζ = σ' ζ
      · exact Or.inl (w302841 sh hU h h' hζ hζ hc)
      · right
        have hΔ : MvPolynomial.eval ζ U.Δ ≠ 0 := by
          have := hU.2.1 _ (h.2.2 ζ hζ).1
          rwa [(h.2.2 ζ hζ).2] at this
        obtain ⟨r, hr, τ, -, h1, h2⟩ := w653116 sh hU hΔ
        have hm := mem_ball_self (x := ζ) hr
        obtain ⟨i, -, hi⟩ := (h2 ζ hm).surjOn (show σ ζ ∈ U.v288850 ζ from h.2.2 ζ hζ)
        obtain ⟨j, -, hj⟩ := (h2 ζ hm).surjOn (show σ' ζ ∈ U.v288850 ζ from h'.2.2 ζ hζ)
        have hij : i ≠ j := fun hij => hc (by rw [← hi, ← hj, hij])
        filter_upwards [w302841 sh hU (h1 i) h hm hζ hi, w302841 sh hU (h1 j) h' hm hζ hj,
          ball_mem_nhds ζ hr] with η e1 e2 w694113 w033666
        exact hij ((h2 η w694113).injOn (mem_univ i) (mem_univ j) (e1.trans (w033666.trans e2.symm)))
  exact fun ζ hζ => Filter.EventuallyEq.eq_of_nhds (key hζ)

theorem w827561 (sh : w742713) (hU : U.w169128) {O : Set (v506607 n)} {σ : v506607 n → X} (h : U.w166675 O σ)
    {ξ : v506607 n} (hξ : ξ ∈ O) : map σ (𝓝 ξ) = 𝓝[U.Ω] (σ ξ) := by
  refine le_antisymm (w195662 h hξ) ?_
  have h1 := (sh n X U hU).2.2.2.1 O σ h ξ hξ
  have h2 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
    have := (sh n X U hU).1 _ (h.2.2 ξ hξ).1
    rwa [ContinuousWithinAt, (h.2.2 ξ hξ).2] at this
  intro s hs
  filter_upwards [h1, h2 hs] with x e1 e2
  rwa [mem_preimage, mem_preimage, e1] at e2

theorem w606155 (sh : w742713) (hU : U.w169128) {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun ξ => ∑ᶠ x ∈ U.v288850 ξ, φ x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := w653116 sh hU hξ
  have hm := mem_ball_self (x := ξ) hr
  have : ContinuousAt (fun ζ => ∑ i, φ (σ i ζ)) ξ :=
    tendsto_finsetSum _ fun i _ => (hφ _ ((h1 i).2.2 ξ hm).1).tendsto.comp (w195662 (h1 i) hm)
  refine (this.congr ?_).continuousWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using (w583274 (h2 ζ hζ) φ).symm

theorem w962735 (sh : w742713) (hU : U.w169128) {f : X → ℂ} (hf : U.w750543 f) :
    DifferentiableOn ℂ (fun ξ => ∏ᶠ x ∈ U.v288850 ξ, f x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := w653116 sh hU hξ
  have : DifferentiableAt ℂ (fun ζ => ∏ i, f (σ i ζ)) ξ :=
    (HasFDerivAt.finsetProd fun i _ =>
      ((hf _ _ (h1 i)).differentiableAt (ball_mem_nhds ξ hr)).hasFDerivAt).differentiableAt
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using w952889 (h2 ζ hζ) f

theorem w888721 (sh : w742713) (li : Liouville) (hU : U.w169128) {f : X → ℂ} (hf : U.w750543 f)
    {m : ℕ} {C : ℝ} (h : ∀ x ∈ U.Ω, ‖f x‖ ≤ C * (1 + w142498 (U.p x)) ^ m) : ∃ Q : MvPolynomial (Fin n) ℂ,
      ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → ∏ᶠ x ∈ U.v288850 ξ, f x = MvPolynomial.eval ξ Q := by
  obtain ⟨Q, -, hQ⟩ := li n (2 * m * U.v957260) U.Δ _ ((C ^ 2) ^ U.v957260) hU.1 (w962735 sh hU hf) (by
    intro ξ hξ
    obtain ⟨r, hr, σ, -, h1, h2⟩ := w653116 sh hU hξ
    have hm := mem_ball_self (x := ξ) hr
    rw [w952889 (h2 ξ hm) f, norm_prod, ← Finset.prod_pow, pow_mul, ← mul_pow]
    calc ∏ i, ‖f (σ i ξ)‖ ^ 2 ≤ ∏ _i : Fin U.v957260, C ^ 2 * (1 + w142498 ξ) ^ (2 * m) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
          have h3 := h _ ((h1 i).2.2 ξ hm).1
          rw [((h1 i).2.2 ξ hm).2] at h3
          rw [mul_comm 2 m, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = _ := by simp)
  exact ⟨Q, hQ⟩

end w439130.w705092.v776857
