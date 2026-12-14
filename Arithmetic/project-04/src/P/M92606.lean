import P.M91589
import P.M19857
import P.M59145

noncomputable section

open Metric Set Filter Topology

namespace w439130.w705092.v746865
open w772194 (v506607 w142498 v748001 w823593 w021680 w492717 w379750)

variable {n : ℕ}

private theorem w511719 (Z : v748001 n) (w545084 : v506607 n) :
    {p : v506607 n × ℂ | p.1 = w545084 ∧ w021680 Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval w545084)).ne_zero)).image
    fun s => (w545084, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, w021680] using hs

private theorem w323000 {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, w617200, w496416, w000881⟩ := h x
  obtain ⟨V, w069016, hV, hxV⟩ := mem_nhds_iff.1 w000881
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from w069016 hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [w496416 y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => w069016 hx'.1
      right_inv' := fun y hy => w496416 y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := w617200.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := w617200.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem w704023 (hS : w823593) (Z : v748001 n) :
    IsCoveringMapOn (fun q : Z.w715738 => q.1.1) {ξ | MvPolynomial.eval ξ Z.w739387 ≠ 0} := by
  set S : Set (v506607 n) := {ξ | MvPolynomial.eval ξ Z.w739387 ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.w739387) continuous_const
  have hcont : Continuous (w021680 Z.eqn) := (w772194.w504107.w088022 Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.w715738 → S := fun q => ⟨q.1.1, q.2.2⟩
  have w783857 : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨w783857, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (v506607 n)) := hK.image continuous_subtype_val
    obtain ⟨w230289, w927134, w050874, w432456⟩ := w772194.w504107.w603721 Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : v506607 n × ℂ | p.1 ∈ Subtype.val '' K ∧ w021680 Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.w715738 := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := w230289 * (1 + M) ^ w927134))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (w432456 p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (w511719 Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine w323000 w783857 fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, w291618, w710418, -⟩ := ha q.1 q.2
    set r := Z.w938749 a q.1.1
    have w654061 : 0 ≤ w142498 q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t w291618 (mem_ball_self hr0) w710418
    let σ : S → Z.w715738 := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), w291618.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), w291618.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (w291618.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem w565201 (hS : w823593) (Z : v748001 n) {O : Set (v506607 n)} {τ : v506607 n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.w715738) : DifferentiableOn ℂ τ O := by
  intro w183258 w856923
  obtain ⟨-, hloc, w000881⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := w000881.exists
  obtain ⟨-, -, t', ht', w758230, -⟩ := ha (w183258, τ w183258) (hmem w183258 w856923)
  have w654061 : 0 ≤ w142498 w183258 := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.w938749 a w183258 :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem w183258 w856923).2) (pow_pos (by linarith) _)) _
  have w503237 := hloc (w183258, τ w183258) (hmem w183258 w856923) _ t' ht' (mem_ball_self hr) w758230
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 w183258) (𝓝[Z.w715738] (w183258, τ w183258)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds w856923)),
      Filter.mem_of_superset (hO.mem_nhds w856923) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 w183258] t' := (htend.eventually w503237).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' w183258 :=
    (ht'.2.1 w183258 (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem w818752 (x : v506607 n) (i : Fin n) : ‖x i‖ ≤ 1 + w142498 x := by
  have h : ‖x i‖ ^ 2 ≤ w142498 x := by
    unfold w142498
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem w014240 (x : v506607 n) : ‖x‖ ≤ 1 + w142498 x :=
  (pi_norm_le_iff_of_nonneg (by unfold w142498; positivity)).2 fun i => w818752 x i

private theorem w419549 (D : MvPolynomial (Fin n) ℂ) (x : v506607 n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + w142498 x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + w142498 x := by unfold w142498; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + w142498 x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (w818752 x i) _
    _ = (1 + w142498 x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + w142498 x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem w827545 (Z : v748001 n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.w715738, ∀ v : ℂ, MvPolynomial.eval p.1 Z.w739387 ^ e * v = w021680 S p →
      ‖MvPolynomial.eval p.1 Z.w739387‖ ^ a * ‖v‖ ≤ C * (1 + w142498 p.1) ^ (a * (Z.w739387.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := w772194.w438592.w829726.w868063.w324537 S
  obtain ⟨C₂, D₂, hC₂, w432456⟩ := w772194.w504107.w603721 Z.eqn Z.monic
  set c := ∑ d ∈ Z.w739387.support, ‖Z.w739387.coeff d‖
  set T := Z.w739387.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v w573381 => ?_⟩
  set x := p.1
  set m := 1 + w142498 x
  have hm : 1 ≤ m := by
    simp only [m, w142498]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have w831488 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [w014240 x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := w432456 x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ w831488
    nlinarith
  have hSp : ‖w021680 S p‖ ≤ B * m ^ N := by
    have h1 : ‖w021680 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖w021680 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.w739387‖ ≤ c * m ^ T := w419549 Z.w739387 x
  have hv' : ‖MvPolynomial.eval x Z.w739387‖ ^ e * ‖v‖ = ‖w021680 S p‖ := by
    rw [← norm_pow, ← norm_mul, w573381]
  calc ‖MvPolynomial.eval x Z.w739387‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.w739387‖ ^ N * (‖MvPolynomial.eval x Z.w739387‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem v939105 {R : Subalgebra k K} (φ : w703009 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [w703009.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem v855644 {R : Subalgebra k K} (φ : w703009 R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [w703009.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, v939105 φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem w934319 : w859518 := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z w512847
  obtain ⟨w246726, hrange, -, w107972, w724196⟩ := hP k K n ξ t Δ Z w512847
  have hdisc : Z.w739387 = MvPolynomial.map (algebraMap k ℂ) Δ := w512847.1
  have w557215 : ∀ φ : w703009 (w894713 ξ t Δ), (φ.v821038 ξ, φ.val t) ∈ Z.w715738 := fun φ => hrange ▸ ⟨φ, rfl⟩
  have w844863 : MvPolynomial.aeval ξ Δ ∈ w894713 ξ t Δ := by
    simpa [w492717] using (w107972 (Polynomial.C Δ)).1
  have hD : ∀ φ : w703009 (w894713 ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.v821038 ξ) Z.w739387 := by
    intro φ
    have := (w107972 (Polynomial.C Δ)).2 φ
    simpa [w492717, w379750, w021680, hdisc] using this
  let H : w703009 (w894713 ξ t Δ) ≃ₜ Z.w715738 := w246726.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.w176771
  · intro φ _
    show MvPolynomial.eval (φ.v821038 ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (w557215 φ).2
  · have h := (w704023 hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro w545084
    refine Set.Finite.of_finite_image (f := fun φ : w703009 (w894713 ξ t Δ) => (φ.v821038 ξ, φ.val t)) ?_
      (w246726.injective.injOn)
    refine (w511719 Z w545084).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (w557215 φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (w724196 s hs).exists
    have w012739 : ∀ φ : w703009 (w894713 ξ t Δ),
        MvPolynomial.eval (φ.v821038 ξ) Z.w739387 ^ m * φ.val s = w021680 (w379750 S) (φ.v821038 ξ, φ.val t) := by
      intro φ
      rw [← (w107972 S).2 φ, hS', v939105 φ (Subalgebra.pow_mem _ w844863 m) hs, v855644 φ w844863, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, w617200, w201214⟩ := hσ
      have w619250 : ∀ ζ ∈ O, (σ ζ).v821038 ξ = ζ := fun ζ hζ => (w201214 ζ hζ).2
      have hcont : Continuous fun φ : w703009 (w894713 ξ t Δ) => φ.val t :=
        continuous_snd.comp w246726.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine w565201 hS Z hO (hcont.comp_continuousOn w617200) fun ζ hζ => ?_
        simpa [w619250 ζ hζ] using w557215 (σ ζ)
      intro ζ hζ
      have w854223 : MvPolynomial.eval ζ Z.w739387 ≠ 0 := by simpa [w619250 ζ hζ] using (w557215 (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => w021680 (w379750 S) (ζ', (σ ζ').val t)) ζ :=
        w772194.w438592.w829726.w868063.w896297 (w379750 S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.w739387 ^ m) ζ :=
        (w772194.w438592.w829726.w868063.w247572 Z.w739387 ζ).pow m
      have w713276 : (fun ζ' => MvPolynomial.eval ζ' Z.w739387 ^ m) ζ ≠ 0 := pow_ne_zero m w854223
      have hf : DifferentiableAt ℂ (fun ζ' => w021680 (w379750 S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.w739387 ^ m)⁻¹) ζ := h1.mul (h2.inv w713276)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := w012739 (σ ζ')
      rw [w619250 ζ' hζ'] at h
      have w870431 : MvPolynomial.eval ζ' Z.w739387 ≠ 0 := by simpa [w619250 ζ' hζ'] using (w557215 (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m w870431), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := w827545 Z (w379750 S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (w557215 φ) (φ.val s) (w012739 φ)
      rw [hdisc] at this
      exact this

end w439130.w705092.v746865
