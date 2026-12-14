import P.M51216

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w439130.w705092.w057328
open w439130.w705092.Order
open w772194 (v506607 w142498)

section Lemmas
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma w796519 (w681908 : w624356) {C : w166840 X 1} {π : Z → X} (w217862 : C.w169128)
    (hpr : v431334 G π C.Ω) {t : ℂ} (ht : t ∉ v852754 C) : ∃ O ∈ 𝓝 t, ∃ τ : Fin C.v957260 → ℂ → Z,
      (∀ i, w359631 (C.pull π) O (τ i)) ∧ ∀ t' ∈ O, ∀ g : X → ℝ, ∑ᶠ x ∈ C.v288850 (v749107 t'), g x = ∑ i, g (π (τ i t')) := by
  obtain ⟨-, hfin, w158458, -, -⟩ := w681908 X Z G C π w217862 hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := w158458 (ball t ε) isOpen_ball (convex_ball t ε) hball
  refine ⟨ball t ε, ball_mem_nhds t hε, τ, hτ, fun t' ht' g => ?_⟩
  rw [← (hbij t' ht').image_eq, finsum_mem_image (hbij t' ht').injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

private lemma w104769 (w681908 : w624356) {C : w166840 X 1} {π : Z → X} (w217862 : C.w169128)
    (hpr : v431334 G π C.Ω) {L : X → ℝ} (hL : ContinuousOn L C.Ω) {t : ℂ} (ht : t ∉ v852754 C) :
    ContinuousAt (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), L x) t := by
  obtain ⟨O, hO, τ, hτ, hsum⟩ := w796519 w681908 w217862 hpr ht
  have hi : ∀ i, ContinuousAt (fun t' => L (π (τ i t'))) t := fun i =>
    (hL.comp (hpr.covering.continuousOn.comp (hτ i).2.1 fun t' ht' => ((hτ i).2.2 t' ht').1)
      fun t' ht' => ((hτ i).2.2 t' ht').1).continuousAt hO
  have hcont : ContinuousAt (fun t' => ∑ i, L (π (τ i t'))) t := tendsto_finsetSum Finset.univ fun i _ => hi i
  exact hcont.congr (eventually_of_mem hO fun t' ht' => (hsum t' ht' L).symm)

end Lemmas

private lemma w821748 {X : Type} (C : w166840 X 1) (L : X → ℝ) (δ c : ℝ) (a : ℂ →₀ ℝ)
    (hcont : ∀ t ∉ v852754 C, ContinuousAt (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), L x) t)
    (ha : ∀ s : v506607 1, MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.v288850 s, L x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + w142498 s)| ≤ c) :
    ↑a.support ⊆ v852754 C := by
  intro β hβ
  by_contra hr
  have hβ' : β ∈ a.support := hβ
  have w645343 : a β ≠ 0 := Finsupp.mem_support_iff.1 hβ'
  have w654061 : ∀ t : ℂ, w142498 (v749107 t) = ‖t‖ ^ 2 := fun t => by simp [w142498, v749107]
  set E := a.support.erase β with hE
  set f : ℂ → ℝ := fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), L x -
    ((∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2)) + δ * Real.log (1 + ‖t‖ ^ 2)) with hf
  have hfc : ContinuousAt f β := by
    refine (hcont β hr).sub (ContinuousAt.add ?_ ?_)
    · refine tendsto_finsetSum E fun β' hβ' => ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log (by fun_prop) ?_
      have : β' ≠ β := (Finset.mem_erase.1 hβ').1
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this.symm))
    · refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
  have w036682 : ∀ t, t ≠ β → t ∉ E → t ∉ v852754 C → |f t - a β * Real.log (‖t - β‖ ^ 2)| ≤ c := by
    intro t w959106 w021880 w592256
    have h1 : MvPolynomial.eval (v749107 t) C.Δ ≠ 0 := w592256
    have h2 : (v749107 t) 0 ∉ a.support := by
      intro h
      exact w021880 (Finset.mem_erase.2 ⟨w959106, h⟩)
    have := ha (v749107 t) h1 h2
    have hsum : (a.sum fun β r => r * Real.log (‖(v749107 t) 0 - β‖ ^ 2)) =
        a β * Real.log (‖t - β‖ ^ 2) + ∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hβ']
      rfl
    rw [hsum, w654061] at this
    convert this using 2
    simp only [hf]
    ring
  have w039659 : ∀ᶠ t in 𝓝[≠] β, |f t - f β| < 1 := by
    have := hfc.eventually (Metric.ball_mem_nhds (f β) one_pos)
    refine nhdsWithin_le_nhds (this.mono fun t ht => ?_)
    simpa [Real.dist_eq] using ht
  have w699822 : ∀ᶠ t in 𝓝[≠] β, t ∉ E := by
    have w152810 : β ∉ E := Finset.notMem_erase β a.support
    exact nhdsWithin_le_nhds ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds w152810)
  have w738015 : ∀ᶠ t in 𝓝[≠] β, t ∉ v852754 C := by
    have hcont' : Continuous fun t : ℂ => MvPolynomial.eval (v749107 t) C.Δ :=
      (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
    have : {t : ℂ | MvPolynomial.eval (v749107 t) C.Δ ≠ 0} ∈ 𝓝 β :=
      (isOpen_ne_fun hcont' continuous_const).mem_nhds hr
    exact nhdsWithin_le_nhds this
  have w748943 : ∀ᶠ t in 𝓝[≠] β, t ≠ β := self_mem_nhdsWithin
  set M := (c + |f β| + 1) / |a β| with hM
  have hlim : Tendsto (fun t : ℂ => Real.log (‖t - β‖ ^ 2)) (𝓝[≠] β) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => ‖t - β‖ ^ 2) (𝓝 β) (𝓝 (‖β - β‖ ^ 2)) := by
        exact ((continuous_id.sub continuous_const).norm.pow 2).tendsto β
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [w748943] with t ht
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht)) 2
  have w856486 : ∀ᶠ t in 𝓝[≠] β, Real.log (‖t - β‖ ^ 2) < -M := hlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (w039659.and (w699822.and (w738015.and (w748943.and w856486)))).exists
  have hk := w036682 t h4 h2 h3
  have hpos : 0 < |a β| := abs_pos.2 w645343
  have hbound : |a β| * |Real.log (‖t - β‖ ^ 2)| ≤ c + |f β| + 1 := by
    rw [← abs_mul]
    have e1 : |a β * Real.log (‖t - β‖ ^ 2)| ≤ |f t - a β * Real.log (‖t - β‖ ^ 2)| + |f t| := by
      have := abs_sub (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))]
    have e2 : |f t| ≤ |f β| + 1 := by
      have := abs_sub_abs_le_abs_sub (f t) (f β)
      linarith
    linarith
  have hlt : M < |Real.log (‖t - β‖ ^ 2)| := by
    rw [abs_of_neg (by
      have : 0 ≤ M := div_nonneg (by linarith [abs_nonneg (f β), show 0 ≤ c from (abs_nonneg _).trans hk]) hpos.le
      linarith)]
    linarith
  have : c + |f β| + 1 < |a β| * |Real.log (‖t - β‖ ^ 2)| := by
    have := mul_lt_mul_of_pos_left hlt hpos
    rwa [hM, mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma w559497 {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] [MulAction G T] {C : w166840 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hd : w736986 G C π c s L) : ∃ K, 0 ≤ K ∧ ∀ x ∈ C.Ω, Real.log (v333875 π s x) ≤ L x + K := by
  obtain ⟨-, C₀, hC₀⟩ := hd.w060921
  refine ⟨max (Real.log C₀) 0, le_max_right _ _, fun x hx => ?_⟩
  have hsum : ∀ u : Finset (π ⁻¹' {x}), ∑ z ∈ u, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro u
    have w428092 : ∑ z ∈ u, ‖s z‖ ^ 2 = ∑ z ∈ u.map (Function.Embedding.subtype _), ‖s z‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [w428092]
    refine hC₀ x hx _ fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
    exact y.2
  have hnn : 0 ≤ fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := fun z => by positivity
  have w387345 : Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := summable_of_sum_le hnn hsum
  have hle : v333875 π s x ≤ C₀ * Real.exp (L x) := w387345.tsum_le_of_sum_le hsum
  obtain ⟨z, hz, w240261⟩ := hd.alive (C.p x) x ⟨hx, rfl⟩
  have hpos : 0 < v333875 π s x :=
    lt_of_lt_of_le (by positivity) (w387345.le_tsum ⟨z, hz⟩ fun j _ => hnn j)
  have hC : 0 < C₀ := pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos _).le
  calc Real.log (v333875 π s x) ≤ Real.log (C₀ * Real.exp (L x)) := Real.log_le_log hpos hle
    _ = Real.log C₀ + L x := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ L x + max (Real.log C₀) 0 := by linarith [le_max_left (Real.log C₀) 0]

theorem w219559 : w722902 := by
  intro _ w681908 hgauge hconn htrace w829438 w669846 X Z G T _ _ _ _ _ _ C π c s L δ k β e σ r₀ m hd w795580 w234761
    w836948
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  obtain ⟨u, hu⟩ := hgauge X Z G T C π c s L t₀ hd
  obtain ⟨μ, a, ha⟩ := hconn X Z G T C π c s L t₀ u hd hu
  obtain ⟨-, -, hμ, hW, hA, w915532⟩ :=
    htrace X Z G T C π c (fun x => Real.log (v333875 π s x)) μ a u hd.w946033 hd.principal ha
  obtain ⟨-, hfin, -⟩ := w681908 X Z G C π hd.w946033 hd.principal
  set S := hfin.toFinset with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = (v852754 C)ᶜ := by simp [hS]
  have w903681 : ∀ t, t ∈ S ↔ t ∈ v852754 C := fun t => hfin.mem_toFinset
  obtain ⟨b, c₀, hb⟩ := w795580
  have hsupp := w821748 C L δ c₀ b
    (fun t ht => w104769 w681908 hd.w946033 hd.principal hd.cont ht) hb
  obtain ⟨K, hK0, hK⟩ := w559497 hd
  have w738607 : w492511 S (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), Real.log (v333875 π s x)) δ := by
    refine ⟨hSc ▸ hW, fun t ht => ?_, b, c₀ + C.v957260 * K, fun t ht => ?_⟩
    · rw [(w915532 t ((w903681 t).not.1 ht)).1]
      exact finsum_nonneg fun x => finsum_nonneg fun hx => hμ x hx.1
    · have w592256 : t ∉ v852754 C := (w903681 t).not.1 ht
      obtain ⟨O, hO, τ, hτ, hsum⟩ := w796519 w681908 hd.w946033 hd.principal w592256
      have w686547 := mem_of_mem_nhds hO
      have h1 := hb (v749107 t) w592256 fun h => w592256 (hsupp h)
      have w654061 : w142498 (v749107 t) = ‖t‖ ^ 2 := by simp [w142498, v749107]
      have hbs : (b.sum fun β r => r * Real.log (‖(v749107 t) 0 - β‖ ^ 2)) =
          ∑ β ∈ S, b β * Real.log (‖t - β‖ ^ 2) :=
        Finsupp.sum_of_support_subset b (fun x hx => (w903681 x).2 (hsupp hx)) _ fun _ _ => by simp
      rw [hbs, w654061] at h1
      have h2 : ∑ᶠ x ∈ C.v288850 (v749107 t), Real.log (v333875 π s x) ≤ ∑ᶠ x ∈ C.v288850 (v749107 t), L x + C.v957260 * K := by
        rw [hsum t w686547, hsum t w686547]
        calc ∑ i, Real.log (v333875 π s (π (τ i t))) ≤ ∑ i, (L (π (τ i t)) + K) :=
              Finset.sum_le_sum fun i _ => hK _ ((hτ i).2.2 t w686547).1
          _ = ∑ i, L (π (τ i t)) + C.v957260 * K := by simp [Finset.sum_add_distrib]
      linarith [(abs_le.1 h1).2]
  have w033323 : ∀ i, β i ∈ S.insertNone := by
    intro i
    cases hi : β i with
    | none => exact Finset.none_mem_insertNone
    | some b' => exact Finset.some_mem_insertNone.2 ((w903681 b').2 ((w234761.2.2.1 i).2.1 b' hi))
  have key := w829438 S (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), Real.log (v333875 π s x))
    (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), a x) (fun b' => ∑ i with β i = b', m i) δ C.v957260 w738607 (hSc ▸ hA)
    (fun t ht => by rw [(w915532 t ((w903681 t).not.1 ht)).1]; exact (w915532 t ((w903681 t).not.1 ht)).2) fun b' hb' =>
      w669846 X Z G T C π c _ μ a u k β e σ r₀ m b' hd.w946033 hd.principal ha w234761 w836948 fun c' hc' => by
        subst hc'
        exact (w903681 c').1 (Finset.some_mem_insertNone.1 hb')
  rwa [Finset.sum_fiberwise_of_maps_to fun i _ => w033323 i] at key

end w439130.w705092.w057328
