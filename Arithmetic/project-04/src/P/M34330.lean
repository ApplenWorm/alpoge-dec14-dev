import P.M18942

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w385842

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

omit [TopologicalSpace X] in
private theorem w895927 (f : X → ℂ) (x : X) : v728589 (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
  simp [v728589, w142498]

omit [TopologicalSpace X] in
private theorem w845534 {S : Set X} (hS : S.Finite) {g : X → ℝ} {c : ℝ} (h : ∀ x ∈ S, g x ≤ c) :
    ∑ᶠ x ∈ S, g x ≤ S.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS, Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => h x (hS.mem_toFinset.1 hx)

omit [TopologicalSpace X] in
private theorem w113238 {S : Set X} (hS : S.Finite) {g : X → ℝ} (h : ∀ x, 0 ≤ g x) {x : X} (hx : x ∈ S) :
    g x ≤ ∑ᶠ x ∈ S, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS]
  exact Finset.single_le_sum (fun y _ => h y) (hS.mem_toFinset.2 hx)

private theorem w721455 {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) : max 1 (t / r) * r ≤ 1 + t := by
  rw [max_mul_of_nonneg _ _ hr.le, div_mul_cancel₀ _ hr.ne', one_mul]
  exact max_le (by linarith) (by linarith)

theorem w575811 (sh : w742713) (be : v693902) (hU : U.w169128) {m : ℕ} {f : X → ℂ}
    (hf : f ∈ U.v832321 ((m : ℝ) • U.α)) {ξ : v506607 n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) {C : ℝ}
    (h : ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.v288850 ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ (m + 1)) : f = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and ((w637747 U.Δ).mem_nhds hξ))
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hf.2.1 x hx
  set t := ‖U.p x - ξ‖ with ht
  set K := (U.v957260 : ℝ) * C ^ 2 * (1 + t) ^ (2 * m) with hK
  have key : ∀ r, 0 < r → r < r₀ → r ≤ 1 → ‖f x‖ ^ 2 ≤ K * r ^ 2 := by
    intro r hr hr₁ hr₂
    have hb := be n X U Unit (fun _ => f) m ξ r (U.v957260 * (C ^ 2 * r ^ (2 * m + 2))) hU (fun _ => hf) hr
      (fun ζ hζ => by
        obtain ⟨h₁, h₂⟩ := hball ζ (closedBall_subset_ball hr₁ hζ)
        refine ⟨h₂, ?_⟩
        rw [← (sh n X U hU).2.1 ζ h₂]
        refine w845534 (hU.2.2.2 ζ) fun y hy => ?_
        rw [w895927]
        have h₃ : ‖ζ - ξ‖ ≤ r := mem_closedBall_iff_norm.1 hζ
        calc ‖f y‖ ^ 2 ≤ (|C| * r ^ (m + 1)) ^ 2 := by
              gcongr
              exact (h₁ y hy).trans (by gcongr; exact le_abs_self C)
          _ = C ^ 2 * r ^ (2 * m + 2) := by rw [mul_pow, sq_abs]; ring) (U.p x)
    have h₁ := w113238 (hU.2.2.2 (U.p x)) (g := v728589 fun _ : Unit => f) (fun y => w584610 _)
      (x := x) ⟨hx, rfl⟩
    rw [w895927] at h₁
    calc ‖f x‖ ^ 2 ≤ _ := h₁.trans hb
      _ = U.v957260 * C ^ 2 * (max 1 (t / r) * r) ^ (2 * m) * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := by
        have := w721455 hr hr₂ (norm_nonneg (U.p x - ξ))
        rw [hK]
        gcongr
  have lim : Tendsto (fun r : ℝ => K * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => K * r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₀ : ‖f x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
    exact key r hr.1 (hr.2.trans_le (min_le_left _ _)) (hr.2.le.trans (min_le_right _ _))
  simpa using le_antisymm h₀ (sq_nonneg _)

theorem w182231 (sh : w742713) (w845128 : w145061) (be : v693902) (w022695 : w234647) (hU : U.w169128) (m : ℕ) :
    Module.Finite ℂ (Submodule.span ℂ (U.v832321 ((m : ℝ) • U.α))) ∧
      dim (U.v832321 ((m : ℝ) • U.α)) ≤ U.v957260 * (m + n).choose n := by
  obtain ⟨ξ, hξ⟩ := w060488 hU.1
  have hA : ∀ f ∈ Submodule.span ℂ (U.v832321 ((m : ℝ) • U.α)), f ∈ U.v832321 ((m : ℝ) • U.α) := fun f hf => by
    rw [← (w845128 n X U hU).2.2.1]
    exact hf
  obtain ⟨l, hl⟩ := w022695 n (m + 1) X U _ ξ hU hξ fun f hf => (hA f hf).1
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨C, hC⟩ := hl f hf
    exact Subtype.ext (w575811 sh be hU (hA f.1 f.2) hξ hC)
  refine ⟨Module.Finite.of_injective l inj, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fin_fun, show m + 1 + n - 1 = m + n by omega] at this

end w385842

end w439130.w705092.v776857
