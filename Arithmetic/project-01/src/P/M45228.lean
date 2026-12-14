module
public import P.M19553

public import P.M49949

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private theorem w498412 (g : ℕ) : Fintype.card (w574215 g) = g * (g + 1) / 2 := by
  have w908846 : ∀ b : Fin g, (∑ a : Fin g, if a ≤ b then 1 else 0) = (b : ℕ) + 1 := fun b => by
    rw [← Finset.card_filter, ← Fin.card_Iic b]
    congr 1
    ext a
    simp
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hcard : Fintype.card (w574215 g) = ∑ i ∈ Finset.range g, (i + 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
    simp_rw [w908846]
    exact Fin.sum_univ_eq_sum_range (fun i => i + 1) g
  have := hsum g
  omega

private theorem w771202 {ι : Type} (x : ι → ℂ) (p : MvPolynomial ι ℂ) :
    aeval x p = eval x p := rfl

private theorem w021153 {ι σ : Type} (y : ι → ℂ) (q : σ → MvPolynomial ι ℂ)
    (R : MvPolynomial σ ℂ) : eval y (aeval q R) = eval (fun j => eval y (q j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem w548148 (g M : ℕ) :
    w479845 g M ⊆ zeroLocus ℂ (w405514 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem w822111 {g M : ℕ} {T : Finset (w935068 g M)}
    (hT : w699993 M T) : eval 0 (w787330 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [w787330, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem w959811 {g M d : ℕ} (w592256 : w597083)
    {h : MvPolynomial (w935068 g M) ℂ} {𝒢 : w969611 (w935068 g M) d}
    (h𝒢 : 𝒢.v381033 (w405514 g M) h) : d ≤ g * (g + 1) / 2 + 1 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + 2 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := w592256 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem w612528 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2 := by
  simp only [w588340, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem w358500 {ι : Type} [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : w969611 ι d} (w171211 : w587018)
    (h𝒢 : 𝒢.v381033 P h) :
    IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0}) := by
  obtain ⟨w295639, hirr, hD, -, -, w432456, hnum, hlift, hsep⟩ := h𝒢
  have hC := (w171211 d 𝒢.eqn 𝒢.w739387 w295639 hirr hD hsep).isPreconnected
  let ψ : (Fin d → ℂ) × ℂ → ι → ℂ := fun p i => w588340 (𝒢.w136368 i) p.1 p.2 / eval p.1 𝒢.w739387
  have hψ : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      ψ (𝒢.v812463 x, eval x 𝒢.sep) = x := fun x hx hs => funext fun i => by
    change w588340 (𝒢.w136368 i) (𝒢.v812463 x) (eval x 𝒢.sep) / eval (𝒢.v812463 x) 𝒢.w739387 = x i
    rw [div_eq_iff hs, mul_comm]
    exact ((hnum x hx hs).2 i).symm
  have himage : ψ '' {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.w739387 ≠ 0 ∧ w588340 𝒢.eqn p.1 p.2 = 0} =
      zeroLocus ℂ P ∩ {x | eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0} := by
    ext x
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      obtain ⟨x, hx, rfl, rfl⟩ := hlift s y hs hy
      rw [hψ x hx hs]
      exact ⟨hx, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨(𝒢.v812463 x, eval x 𝒢.sep), ⟨hs, w432456 x hx⟩, hψ x hx hs⟩
  rw [← himage]
  refine hC.image ψ (continuousOn_pi.2 fun i => ?_)
  exact (w612528 _).continuousOn.div
    ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1

private theorem w066419 {X : Type*} [TopologicalSpace X] {W K : Set X}
    (hW : IsPreconnected W) (hopen : ∀ x ∈ W ∩ K, ∃ O ∈ nhds x, W ∩ O ⊆ K)
    (hclosed : W ∩ closure K ⊆ K) (w713276 : (W ∩ K).Nonempty) : W ⊆ K := by
  have := isPreconnected_iff_preconnectedSpace.1 hW
  let S : Set W := {y | (y : X) ∈ K}
  have hS : IsClopen S := by
    constructor
    · have hSc : S = Subtype.val ⁻¹' closure K := by
        ext y
        exact ⟨fun hy => subset_closure hy, fun hy => hclosed ⟨y.2, hy⟩⟩
      rw [hSc]
      exact isClosed_closure.preimage continuous_subtype_val
    · rw [isOpen_iff_mem_nhds]
      intro y hy
      obtain ⟨O, hO, w398159⟩ := hopen y ⟨y.2, hy⟩
      exact Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        fun z hz => w398159 ⟨z.2, hz⟩
  obtain ⟨x, hxW, hxK⟩ := w713276
  have huniv := (isClopen_iff.1 hS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨⟨x, hxW⟩, hxK⟩)
  intro y hy
  have hyS : (⟨y, hy⟩ : W) ∈ S := huniv ▸ Set.mem_univ _
  exact hyS

private theorem w342797 {g M d : ℕ} (w387345 : w555604)
    (w556729 : w816565) {h : MvPolynomial (w935068 g M) ℂ}
    {𝒢 : w969611 (w935068 g M) d} (h𝒢 : 𝒢.v381033 (w405514 g M) h)
    (hd : d ≤ g * (g + 1) / 2 + 1) (h0 : eval 0 h = 0)
    (w083319 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0)
    {x : w935068 g M → ℂ} (hxK : x ∈ w479845 g M)
    (hxD : eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (w405514 g M) ∩ O ⊆ w479845 g M := by
  obtain ⟨τ, hτ, s, rfl⟩ := hxK
  have w859824 := w548148 g M ⟨τ, hτ, s, rfl⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact (h𝒢.2.2.2.2.2.2.1 _ w859824 hxD).1 (by rw [zero_smul]; exact h0)
  obtain ⟨ε, hε, w003287, hsmooth⟩ := w387345 g M τ hτ
  obtain ⟨f, hf⟩ := w083319 τ hτ
  let θ : w935068 g M → (w574215 g → ℂ) → ℂ :=
    fun c t => w667951 M (w730529 τ t) c
  let Φ : ℂ × (w574215 g → ℂ) → w935068 g M → ℂ := fun w c => w.1 * θ c w.2
  have w446291 : w730529 τ 0 = τ := by simp [w730529]
  have hΦ : ∀ w, Φ w = w.1 • w453003 M (w730529 τ w.2) := fun w => rfl
  have w120671 : Φ (s, 0) = s • w453003 M τ := by rw [hΦ, w446291]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero).hasFDerivAt
  have w409795 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have w706694 : ∀ c p, fderiv ℂ (θ c) 0 (Pi.single p 1) =
      2 * Real.pi * I * w424508 M τ c p := fun c p => by
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : w574215 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : w574215 g → ℂ)
    have hc := (hdiff c).comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : (θ c ∘ fun z : ℂ => z • (Pi.single p 1 : w574215 g → ℂ)) =
        fun z => w667951 M (τ + z • w629181 p) c := by
      funext z
      simp only [Function.comp, θ, w730529]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [w424508, hc.deriv]
    field_simp
  have hD : ∀ c (v : w574215 g → ℂ), fderiv ℂ (θ c) 0 v =
      ∑ p, v p * (2 * Real.pi * I * w424508 M τ c p) := fun c v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show (Pi.single p (v p) : w574215 g → ℂ) = v p • Pi.single p 1 by
      ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, w706694]
  have w469143 : HasFDerivAt Φ (ContinuousLinearMap.pi fun c =>
      s • (fderiv ℂ (θ c) 0).comp (ContinuousLinearMap.snd ℂ ℂ (w574215 g → ℂ)) +
        θ c 0 • ContinuousLinearMap.fst ℂ ℂ (w574215 g → ℂ)) (s, 0) :=
    hasFDerivAt_pi.2 fun c => by
      have h1 : HasFDerivAt (fun w : ℂ × (w574215 g → ℂ) => w.1)
          (ContinuousLinearMap.fst ℂ ℂ (w574215 g → ℂ)) (s, 0) := hasFDerivAt_fst
      have h2 := (hdiff c).comp ((s, 0) : ℂ × (w574215 g → ℂ))
        (hasFDerivAt_snd (𝕜 := ℂ) (p := ((s, 0) : ℂ × (w574215 g → ℂ))))
      exact h1.mul h2
  have hinj : Function.Injective (fderiv ℂ Φ (s, 0)) := by
    rw [w469143.fderiv, injective_iff_map_eq_zero]
    rintro ⟨μ, v⟩ w573381
    have w908846 : ∀ c, s * fderiv ℂ (θ c) 0 v + w667951 M τ c * μ = 0 := fun c => by
      have := congrFun w573381 c
      simpa [θ, w446291] using this
    let u : Option (w574215 g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have hu : (Matrix.of fun a t : Option (w574215 g) =>
        t.elim (w667951 M τ (f a)) fun p => w424508 M τ (f a) p) *ᵥ u = 0 := by
      funext a
      rw [Pi.zero_apply, ← w908846 (f a), hD, mulVec, dotProduct, Fintype.sum_option, Finset.mul_sum,
        add_comm]
      simp only [of_apply, Option.elim, u]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero hf hu
    have hμ : μ = 0 := congrFun hu0 none
    have w961853 : v = 0 := funext fun p => by
      have := congrFun hu0 (some p)
      simpa [u, hs, Real.pi_ne_zero, I_ne_zero] using this
    rw [hμ, w961853]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ Metric.ball 0 ε) :=
    contDiffOn_pi.2 fun c => contDiffOn_fst.mul ((hsmooth c).comp contDiffOn_snd fun w hw => hw.2)
  have hmaps : ∀ w ∈ Set.univ ×ˢ Metric.ball (0 : w574215 g → ℂ) ε,
      Φ w ∈ zeroLocus ℂ (w405514 g M) := fun w hw =>
    w548148 g M
      ⟨w730529 τ w.2, w003287 _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩
  have hdim : d ≤ Module.finrank ℂ (ℂ × (w574215 g → ℂ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      w498412]
    omega
  obtain ⟨O, hO, w916612⟩ := w556729 _ _ h d 𝒢 h𝒢 (ℂ × (w574215 g → ℂ)) hdim Φ
    (Set.univ ×ˢ Metric.ball 0 ε) (s, 0) (isOpen_univ.prod Metric.isOpen_ball)
    ⟨trivial, Metric.mem_ball_self hε⟩ hcont hinj hmaps (by rw [w120671]; exact hxD)
  refine ⟨O, w120671 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := w916612 hy
  exact ⟨w730529 τ w.2, w003287 _ (mem_ball_zero_iff.1 hw.2), w.1, hΦ w⟩

theorem w126282 : w960567.w539849 := by
  intro L₁ L₂ hprime w592256 w083319 w387345 hclosed w051258 w692779 w171211 w556729 g
  obtain ⟨hM₁, w190176⟩ := w083319 g
  obtain ⟨hM₂, w024332⟩ := hclosed g
  beta_reduce
  generalize L₁ g = M₁ at hM₁ w190176 ⊢
  generalize L₂ g = M₂ at hM₂ w024332 ⊢
  refine ⟨Nat.mul_pos hM₁ hM₂, fun M hM hdvd x hx hχ => ?_⟩
  have w864532 : M₁ ∣ M := dvd_trans (dvd_mul_right _ _) hdvd
  have w990244 : M₂ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, w318454⟩ := hχ
  have hP := hprime g M
  have w002306 : w787330 T ∉ w405514 g M := fun hmem => w318454 (hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := w051258 _ (w405514 g M) hP (w787330 T) w002306
  have w880090 : zeroLocus ℂ (w405514 g M) ∩ {y | eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0} ⊆
      w479845 g M := by
    refine w066419 (w358500 w171211 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, w492350⟩, w275887⟩
      obtain ⟨O, hO, w398159⟩ := w342797 w387345 w556729 h𝒢 (w959811 w592256 h𝒢)
        (w822111 hT) (w190176 M hM w864532) w275887 w492350
      exact ⟨O, hO, fun z hz => w398159 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨w687878, w492350⟩, w430943⟩
      exact w024332 M hM w990244 y w430943 ⟨T, hT, (h𝒢.2.2.2.2.2.2.1 y w687878 w492350).1⟩
    · have w713276 : aeval 𝒢.coord 𝒢.w739387 ∉ w405514 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [w405514, mem_vanishingIdeal_iff, not_forall] at w713276
      obtain ⟨y, w275887, hy⟩ := w713276
      refine ⟨y, ⟨w548148 g M w275887, ?_⟩, w275887⟩
      intro h0
      apply hy
      rw [w771202, w021153]
      exact h0
  exact w024332 M hM w990244 x (closure_mono w880090 (w692779 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, w318454⟩

end w439130.w611278
