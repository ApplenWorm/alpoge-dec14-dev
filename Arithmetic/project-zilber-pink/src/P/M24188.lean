import Mathlib
import P.M21610
import P.M63649
import P.M11101
import P.M85095
import P.M96409
import P.M72181
import P.M30276
import P.M87250
import P.M36434

set_option autoImplicit false
noncomputable section
namespace w810138.w987014
open Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem w286323 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hL : w816164 g M 𝒯) (j : w529675 g M) :
    w429824 M 1 (fun τ => w814753 M τ j) := by
  simpa [eval_X] using (w146316 g M 𝒯 hL).2.2.2.2.2.2.2 1 (X j) (isHomogeneous_X ℂ j)

private theorem w674475 (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 (γ⁻¹).1 (v089970 γ.1 τ) = τ := by
  obtain ⟨h1, h2, h3, h4⟩ := w465531 g
  have hmul : v886128 (γ⁻¹).1 * v886128 γ.1 = 1 := by
    have h : (γ⁻¹).1 * γ.1 = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]
      rfl
    have hm := Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℚ)
    simp only [Int.coe_castRingHom] at hm
    unfold v886128
    rw [← hm, h, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [h1, h1, ← ((h4 _ (h2 γ).1).2 τ hτ).2.2 _ (h2 γ⁻¹).1, hmul, (h3 τ).1]

private theorem w042210 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hL : w816164 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : w300491 g} (hN : w496948 𝔩 τ₀) {κ : Type} [Fintype κ] (B : w529675 g M ⊕ κ → ℕ)
    (U : w529675 g M ⊕ κ → w300491 g → ℂ) (hU : ∀ i, w429824 M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (w721042 : ∀ j τ, U (.inl j) τ = w814753 M τ j) (T : Finset (w529675 g M)) (hT : T ∈ 𝒯)
    (x : w529675 g M ⊕ κ → ℂ) (hx : x ∈ closure (v439092 B U (v460018 𝔩 τ₀)))
    (w254762 : ∏ i ∈ T, x (.inl i) ≠ 0) : x ∈ v439092 B U (v460018 𝔩 τ₀) := by
  obtain ⟨hstab, -, -, hnz, -, -, -, -⟩ := w146316 g M 𝒯 hL
  have hcard : T.card = 4 ^ g := by
    obtain ⟨-, -, c, c', η, -, -, -, -, -, hb⟩ := hL
    exact hb.card T hT
  have w172530 : T.Nonempty := Finset.card_pos.1 (by rw [hcard]; positivity)
  set N := 4 ^ g
  set p : ℝ := ‖∏ i ∈ T, x (.inl i)‖
  set ε : ℝ := p / (2 * (‖fun j => x (.inl j)‖ ^ N + 1))
  have hp : 0 < p := norm_pos_iff.2 w254762
  have hε : 0 < ε := by positivity
  obtain ⟨K, hKs, hK, w040200⟩ := w070886 g M 𝒯 hL ε hε
  obtain ⟨xs, w451565, hxs⟩ := mem_closure_iff_seq_limit.1 hx
  choose s hs τ hτ w531162 using w451565
  let F : (w529675 g M ⊕ κ → ℂ) → ℝ := fun z => ‖∏ i ∈ T, z (.inl i)‖ - ε * ‖fun j => z (.inl j)‖ ^ N
  have hFc : Continuous F := by fun_prop
  have w644548 : 0 < F x := by
    have hq : 0 ≤ ‖fun j => x (.inl j)‖ ^ N := by positivity
    have h2 : ε * ‖fun j => x (.inl j)‖ ^ N ≤ p / 2 := by
      rw [show ε * ‖fun j => x (.inl j)‖ ^ N =
          p / 2 * (‖fun j => x (.inl j)‖ ^ N / (‖fun j => x (.inl j)‖ ^ N + 1)) by
        simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    show 0 < p - ε * _
    linarith
  have w000881 : ∀ᶠ n in atTop, 0 < F (xs n) := (hFc.tendsto x |>.comp hxs).eventually_const_lt w644548
  have hloc : ∀ n, 0 < F (xs n) → ∃ γ ∈ w006465 g M, ∃ τ' ∈ K, τ n = v089970 γ.1 τ' := by
    intro n hn
    have w908846 : (fun j => xs n (.inl j)) = s n • w814753 M (τ n) := by
      funext j
      simp [w531162 n (.inl j), hB, w721042]
    have w728137 : ∏ i ∈ T, xs n (.inl i) = s n ^ N * w344779 M T (τ n) := by
      simp only [w531162, hB, w721042, pow_one, w344779]
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hsn : 0 < ‖s n‖ ^ N := by
      have := hs n
      positivity
    have hF : F (xs n) = ‖s n‖ ^ N * (‖w344779 M T (τ n)‖ - ε * ‖w814753 M (τ n)‖ ^ N) := by
      show ‖∏ i ∈ T, xs n (.inl i)‖ - ε * ‖fun j => xs n (.inl j)‖ ^ N = _
      rw [w728137, w908846, norm_smul, norm_mul, norm_pow, mul_pow]
      ring
    have := pos_of_mul_pos_right (hF ▸ hn) hsn.le
    exact w040200 T hT (τ n) (hτ n).1 (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 w000881
  choose γ hγ τ' w211239 hττ' using fun n => hloc (n + N₀) (hN₀ _ (Nat.le_add_left _ _))
  have : FirstCountableTopology (w300491 g) := UniformSpace.firstCountableTopology (Fin g → Fin g → ℂ)
  obtain ⟨τ'', w559275, φ, hφ, hlim⟩ := hK.tendsto_subseq w211239
  have w278475 := hKs w559275
  have w484628 : ∀ n, ∃ c : ℂ, c ≠ 0 ∧ w814753 M (τ (n + N₀)) = c • w814753 M (τ' n) := by
    intro n
    rw [hττ' n]
    exact (hstab (γ n)).1 (hγ n) (τ' n) (hKs (w211239 n))
  choose c hc w901096 using w484628
  set t : ℕ → ℂ := fun n => s (n + N₀) * c n
  have hrep : ∀ n i, xs (n + N₀) i = t n ^ B i * U i (τ' n) := by
    intro n i
    rw [w531162, (hU i).inv (τ' n) (hKs (w211239 n)) (τ (n + N₀)) (hτ _).1 (c n) (w901096 n), mul_pow]
    ring
  have w342513 : ∀ i, Tendsto (fun n => U i (τ' (φ n))) atTop (𝓝 (U i τ'')) := fun i =>
    ((hU i).w499379.continuousOn τ'' w278475).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hKs (w211239 _)⟩)
  have hxs' : Tendsto (fun n => xs (φ n + N₀)) atTop (𝓝 x) :=
    hxs.comp ((tendsto_add_atTop_nat N₀).comp hφ.tendsto_atTop)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hnz τ'' w278475)
  have hden : Tendsto (fun n => w814753 M (τ' (φ n)) j) atTop (𝓝 (w814753 M τ'' j)) := by
    simpa [w721042] using w342513 (.inl j)
  have ht : Tendsto (fun n => t (φ n)) atTop (𝓝 (x (.inl j) / w814753 M τ'' j)) := by
    refine ((tendsto_pi_nhds.1 hxs' (.inl j)).div hden hj).congr' ?_
    filter_upwards [hden.eventually_ne hj] with n hn
    show xs (φ n + N₀) (.inl j) / w814753 M (τ' (φ n)) j = t (φ n)
    rw [hrep, hB, w721042, pow_one, mul_div_assoc, div_self hn, mul_one]
  set σ := x (.inl j) / w814753 M τ'' j
  have w689345 : ∀ i, x i = σ ^ B i * U i τ'' := fun i =>
    tendsto_nhds_unique (tendsto_pi_nhds.1 hxs' i)
      (((ht.pow (B i)).mul (w342513 i)).congr fun n => (hrep (φ n) i).symm)
  have hσ : σ ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := w172530
    exact w254762 (Finset.prod_eq_zero hi (by rw [w689345, h0, hB]; simp))
  have hmem : ∀ n, τ' n ∈ w059429 (w006465 g M) (v460018 𝔩 τ₀) := fun n =>
    ⟨(γ n)⁻¹, inv_mem (hγ n), τ (n + N₀), hτ _, by rw [hττ' n, w674475 _ (hKs (w211239 n))]⟩
  have w005232 : τ'' ∈ closure (w059429 (w006465 g M) (v460018 𝔩 τ₀)) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hmem (φ n))
  obtain ⟨δ, hδ, ρ, hρ, w194284⟩ := ((w458990 g 𝔩 τ₀ hN).2 (w006465 g M)).1 τ'' w278475 w005232
  obtain ⟨d, hd, w970312⟩ := (hstab δ).1 hδ ρ hρ.1
  refine ⟨σ * d, mul_ne_zero hσ hd, ρ, hρ, fun i => ?_⟩
  rw [w689345 i, w194284, (hU i).inv ρ hρ.1 (v089970 δ.1 ρ) (w194284 ▸ w278475) d w970312, mul_pow, mul_assoc]

private theorem w711510 {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hL : w816164 g M 𝒯)
    {𝔩 : Lie g} {τ₀ : w300491 g} (hN : w496948 𝔩 τ₀) {κ : Type} [Fintype κ] (B : w529675 g M ⊕ κ → ℕ)
    (U : w529675 g M ⊕ κ → w300491 g → ℂ) (hU : ∀ i, w429824 M (B i) (U i)) (hB : ∀ j, B (.inl j) = 1)
    (w721042 : ∀ j τ, U (.inl j) τ = w814753 M τ j) (x : w529675 g M ⊕ κ → ℂ)
    (hx : x ∈ v439092 B U (v460018 𝔩 τ₀)) :
    ∃ (Φ : (Fin (w457948 𝔩 τ₀ + 1) → ℂ) → w529675 g M ⊕ κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
      ∀ w ∈ Metric.ball (0 : Fin (w457948 𝔩 τ₀ + 1) → ℂ) r, Φ w ∈ v439092 B U (v460018 𝔩 τ₀) := by
  obtain ⟨s, hs, τ, hτ, w972444⟩ := hx
  obtain ⟨-, w847376, -⟩ := w504161 g 𝔩 τ₀ hN
  obtain ⟨w812059, hws, w424745⟩ := w847376 τ hτ
  have w003287 := w079355 g 𝔩 τ w812059
  rw [hws, w424745] at w003287
  obtain ⟨D, Φ, hC⟩ := w003287
  obtain ⟨w938110, hinj⟩ := w580270 g M 𝒯 hL (v460018 𝔩 τ₀) τ (w457948 𝔩 τ₀) D Φ (fun _ h => h.1) hC
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 hC.op 0 hC.zero
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs
  set r := min r₁ ‖s‖ with hr
  have hr0 : 0 < r := lt_min hr₁ hs0
  set Ψ : (Fin (w457948 𝔩 τ₀ + 1) → ℂ) → w529675 g M ⊕ κ → ℂ :=
    fun w i => (s + w 0) ^ B i * U i (Φ (Fin.tail w)) with hΨ
  have htail : ∀ w ∈ Metric.ball (0 : Fin (w457948 𝔩 τ₀ + 1) → ℂ) r, Fin.tail w ∈ D := by
    intro w hw
    apply hball
    rw [mem_ball_zero_iff] at hw ⊢
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_)
      (lt_of_lt_of_le hw (min_le_left _ _))
    exact norm_le_pi_norm w i.succ
  have w903114 : ∀ w ∈ Metric.ball (0 : Fin (w457948 𝔩 τ₀ + 1) → ℂ) r, s + w 0 ≠ 0 := by
    intro w hw h
    rw [mem_ball_zero_iff] at hw
    have h0 : w 0 = -s := by linear_combination h
    have : ‖w 0‖ < ‖s‖ := lt_of_le_of_lt (norm_le_pi_norm w 0) (lt_of_lt_of_le hw (min_le_right _ _))
    rw [h0, norm_neg] at this
    exact lt_irrefl _ this
  have hdiff : DifferentiableOn ℂ Ψ (Metric.ball 0 r) := by
    have hT : Differentiable ℂ (fun w : Fin (w457948 𝔩 τ₀ + 1) → ℂ => Fin.tail w) :=
      differentiable_pi.2 fun j => differentiable_apply j.succ
    refine differentiableOn_pi.2 fun i => ?_
    refine (((differentiable_const s).add (differentiable_apply 0)).pow (B i)).differentiableOn.mul ?_
    exact (w938110 (U i) (hU i).w499379).comp hT.differentiableOn htail
  refine ⟨Ψ, r, hr0, ?_, hdiff, ?_, ?_⟩
  · funext i
    have h0 : Fin.tail (0 : Fin (w457948 𝔩 τ₀ + 1) → ℂ) = 0 := rfl
    simp only [hΨ, h0, hC.val, w972444, Pi.zero_apply, add_zero]
  · let π : (w529675 g M ⊕ κ → ℂ) →L[ℂ] (w529675 g M → ℂ) :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (.inl j)
    have hcomp : (fun w : Fin (w457948 𝔩 τ₀ + 1) → ℂ => (s + w 0) • w814753 M (Φ (Fin.tail w))) = π ∘ Ψ := by
      funext w j
      simp [π, hΨ, hB, w721042, smul_eq_mul]
    have w358223 : HasFDerivAt Ψ (fderiv ℂ Ψ 0) 0 :=
      (hdiff.differentiableAt (Metric.ball_mem_nhds 0 hr0)).hasFDerivAt
    have h := hinj s hs
    rw [hcomp, (π.hasFDerivAt.comp 0 w358223).fderiv, ContinuousLinearMap.coe_comp] at h
    exact h.of_comp
  · intro w hw
    refine ⟨s + w 0, w903114 w hw, Φ (Fin.tail w), ?_, fun i => rfl⟩
    rw [← hC.w373349]
    exact ⟨_, htail w hw, rfl⟩

theorem w927574 (hF : w666576) : w731612 := by
  intro g M 𝒯 hL 𝔩 τ₀ hN κ _ b u hu
  dsimp only
  intro x hx ⟨T, hT, w254762⟩
  set B : w529675 g M ⊕ κ → ℕ := Sum.elim (fun _ => 1) b
  set U : w529675 g M ⊕ κ → w300491 g → ℂ := Sum.elim (fun i τ => w814753 M τ i) u
  have hU : ∀ i, w429824 M (B i) (U i) := by
    rintro (j | i)
    exacts [w286323 hL j, hu i]
  have hB : ∀ j, B (.inl j) = 1 := fun _ => rfl
  have w721042 : ∀ j τ, U (.inl j) τ = w814753 M τ j := fun _ _ => rfl
  have w281000 := w441515 g M 𝒯 hL 𝔩 τ₀ hN (w529675 g M ⊕ κ) B U hU
  have hh : ∀ y : w529675 g M ⊕ κ → ℂ, eval y (∏ i ∈ T, X (.inl i)) = ∏ i ∈ T, y (.inl i) := by
    intro y
    simp [map_prod]
  refine hF (w529675 g M ⊕ κ) _ (∏ i ∈ T, X (.inl i)) (w457948 𝔩 τ₀ + 1) (v439092 B U (v460018 𝔩 τ₀)) w281000.1 rfl
    w281000.2 ?_ ?_ x hx (by rwa [hh])
  · intro y hy hyT
    rw [hh] at hyT
    exact w042210 hL hN B U hU hB w721042 T hT y hy hyT
  · intro y hy _
    exact w711510 hL hN B U hU hB w721042 y hy

end w810138.w987014
