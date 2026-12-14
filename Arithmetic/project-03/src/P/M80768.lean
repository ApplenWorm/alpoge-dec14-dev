module

public import P.M35908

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

private theorem w389073 (g M : ℕ) :
    w399290 g M ⊆ zeroLocus ℂ (w211493 g M) :=
  fun _ hx _ hp => hp _ hx

private theorem w822111 {g M : ℕ} {T : Finset (w935068 g M)}
    (hT : w699993 M T) : eval 0 (w787330 T) = 0 := by
  obtain ⟨c, hc, -⟩ := hT.2.surjOn (show ((0 : Fin g → ℕ), (0 : Fin g → ℕ)) ∈
    {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} from fun j => by simp)
  simp only [w787330, map_prod, eval_X]
  exact Finset.prod_eq_zero hc rfl

private theorem w959811 {g M d : ℕ} (w592256 : w808318)
    {h : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ}
    {𝒢 : w969611 (w935068 g M ⊕ w935068 g M) d}
    (h𝒢 : 𝒢.v381033 (w211493 g M) h) : d ≤ g * (g + 1) / 2 + g + 2 := by
  by_contra hd
  have hd' : g * (g + 1) / 2 + g + 3 ≤ d := by omega
  obtain ⟨R, hR, hmem⟩ := w592256 g M fun j => 𝒢.coord (Fin.castLE hd' j)
  refine h𝒢.2.2.2.1 (rename (Fin.castLE hd') R) ?_ ?_
  · exact (rename_injective _ (Fin.castLE_injective hd')).ne_iff.2 hR
  · rw [aeval_rename]
    exact hmem

private theorem w604959 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (c : w935068 g M) {L : (w574215 g → ℂ) →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun t => w667951 M (w730529 τ t) c) L 0)
    (v : w574215 g → ℂ) :
    L v = ∑ p, v p * (2 * Real.pi * I * w424508 M τ c p) := by
  have w409795 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have w706694 : ∀ p, L (Pi.single p 1) = 2 * Real.pi * I * w424508 M τ c p := by
    intro p
    have hl : HasDerivAt (fun z : ℂ => z • (Pi.single p 1 : w574215 g → ℂ))
        (Pi.single p 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single p (1 : ℂ) : w574215 g → ℂ)
    have hc := hL.comp_hasDerivAt_of_eq 0 hl (by simp)
    have heq : ((fun t => w667951 M (w730529 τ t) c) ∘
        fun z : ℂ => z • (Pi.single p 1 : w574215 g → ℂ)) =
        fun z => w667951 M (τ + z • w629181 p) c := by
      funext z
      simp only [Function.comp, w730529]
      congr 2
      rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp)]
      simp
    rw [heq] at hc
    rw [w424508, hc.deriv]
    field_simp
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (Pi.single p (v p) : w574215 g → ℂ) = v p • Pi.single p 1 by
    ext q; by_cases hq : q = p <;> simp [hq], map_smul, smul_eq_mul, w706694]

private theorem w926876 {g : ℕ} (L : (Fin g → ℂ) →L[ℂ] ℂ) (u : Fin g → ℂ) :
    L u = ∑ j, u j * L (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (u j) : Fin g → ℂ) = u j • Pi.single j 1 by
    ext q; by_cases hq : q = j <;> simp [hq], map_smul, smul_eq_mul]

private theorem w042038 {g M d : ℕ} (w387345 : w555604)
    (w079035 : w639254) (w556729 : w816565)
    {h : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ}
    {𝒢 : w969611 (w935068 g M ⊕ w935068 g M) d}
    (h𝒢 : 𝒢.v381033 (w211493 g M) h) (hd : d ≤ g * (g + 1) / 2 + g + 2)
    (w623877 : ∀ y : w935068 g M ⊕ w935068 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inl c)) ≠ 0)
    (w522194 : ∀ y : w935068 g M ⊕ w935068 g M → ℂ, eval y h ≠ 0 →
      (fun c => y (Sum.inr c)) ≠ 0)
    (w083319 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∃ f : Frame g M, w593078 M τ f ≠ 0)
    (w144341 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ z : Fin g → ℂ,
      ∃ I : Option (Fin g) → w935068 g M, w938599 M τ z I ≠ 0)
    {x : w935068 g M ⊕ w935068 g M → ℂ} (hxK : x ∈ w399290 g M)
    (hxD : eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0) :
    ∃ O ∈ nhds x, zeroLocus ℂ (w211493 g M) ∩ O ⊆ w399290 g M := by
  obtain ⟨τ, hτ, z₁, s, r, rfl⟩ := hxK
  have w859824 := w389073 g M ⟨τ, hτ, z₁, s, r, rfl⟩
  have hxh := (h𝒢.2.2.2.2.2.2.1 _ w859824 hxD).1
  have hs : s ≠ 0 := by
    rintro rfl
    exact w623877 _ hxh (funext fun c => by simp)
  have hr : r ≠ 0 := by
    rintro rfl
    exact w522194 _ hxh (funext fun c => by simp)
  obtain ⟨ε₁, hε₁, -, hsmooth⟩ := w387345 g M τ hτ
  obtain ⟨ε₂, hε₂, w003287, w212816⟩ := w079035 g M τ hτ
  obtain ⟨f, hf⟩ := w083319 τ hτ
  obtain ⟨K, hK⟩ := w144341 τ hτ z₁
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  let θ : w935068 g M → (w574215 g → ℂ) → ℂ :=
    fun c t => w667951 M (w730529 τ t) c
  let F : w935068 g M → (w574215 g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => w304546 M (w730529 τ p.1) p.2 c
  let Φ : (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ)) →
      w935068 g M ⊕ w935068 g M → ℂ := fun w =>
    Sum.elim (w.1.1 • w453003 M (w730529 τ w.2.1))
      (w.1.2 • fun c => w304546 M (w730529 τ w.2.1) w.2.2 c)
  have w446291 : w730529 τ 0 = τ := by simp [w730529]
  have w120671 : Φ ((s, r), (0, z₁)) =
      Sum.elim (s • w453003 M τ) (r • fun c => w304546 M τ z₁ c) := by
    simp only [Φ, w446291]
  have hdiff : ∀ c, HasFDerivAt (θ c) (fderiv ℂ (θ c) 0) 0 := fun c =>
    (((hsmooth c).contDiffAt (Metric.ball_mem_nhds 0 hε₁)).differentiableAt
      one_ne_zero).hasFDerivAt
  have w622829 : ∀ c, HasFDerivAt (F c) (fderiv ℂ (F c) (0, z₁)) (0, z₁) := fun c =>
    (((w212816 c).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨Metric.mem_ball_self hε₂, Set.mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
  have w512847 : ∀ c (u : Fin g → ℂ), fderiv ℂ (F c) (0, z₁) (0, u) =
      ∑ j, u j * fderiv ℂ (fun w => w304546 M τ w c) z₁ (Pi.single j 1) := by
    intro c u
    have w660186 : HasFDerivAt (fun w : Fin g → ℂ => ((0 : w574215 g → ℂ), w))
        ((0 : (Fin g → ℂ) →L[ℂ] (w574215 g → ℂ)).prod (ContinuousLinearMap.id ℂ _)) z₁ :=
      (hasFDerivAt_const _ z₁).prodMk (hasFDerivAt_id z₁)
    have hcomp := (w622829 c).comp z₁ w660186
    have heq : (F c ∘ fun w : Fin g → ℂ => ((0 : w574215 g → ℂ), w)) =
        fun w => w304546 M τ w c := by
      funext w
      simp [F, w446291]
    rw [heq] at hcomp
    rw [hcomp.fderiv]
    simpa using w926876
      ((fderiv ℂ (F c) (0, z₁)).comp ((0 : (Fin g → ℂ) →L[ℂ] (w574215 g → ℂ)).prod
        (ContinuousLinearMap.id ℂ _))) u
  have w469143 : HasFDerivAt Φ (ContinuousLinearMap.pi (Sum.elim
      (fun c => s • (fderiv ℂ (θ c) 0).comp ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ)))) +
        θ c 0 • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ))))
      (fun c => r • (fderiv ℂ (F c) (0, z₁)).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ))) +
        F c (0, z₁) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ))))))
      ((s, r), (0, z₁)) := by
    refine hasFDerivAt_pi.2 ?_
    have hpT : HasFDerivAt (fun w : (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ)) => w.2.1)
        ((ContinuousLinearMap.fst ℂ _ _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_snd.fst
    have hpP : HasFDerivAt (fun w : (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ)) => w.2)
        (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ)))
        ((s, r), (0, z₁)) := hasFDerivAt_snd
    have hpS : HasFDerivAt (fun w : (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ)) => w.1.1)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.fst
    have w718960 : HasFDerivAt (fun w : (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ)) => w.1.2)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
          (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ((w574215 g → ℂ) × (Fin g → ℂ))))
        ((s, r), (0, z₁)) := hasFDerivAt_fst.snd
    rintro (c | c)
    · exact hpS.mul (HasFDerivAt.comp (g := θ c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ))) (hdiff c) hpT)
    · exact w718960.mul (HasFDerivAt.comp (g := F c) (((s, r), (0, z₁)) :
        (ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ))) (w622829 c) hpP)
  have hinj : Function.Injective (fderiv ℂ Φ ((s, r), (0, z₁))) := by
    rw [w469143.fderiv, injective_iff_map_eq_zero]
    rintro ⟨⟨μ, ν⟩, v, u⟩ w573381
    have w908846 : ∀ c, s * fderiv ℂ (θ c) 0 v + θ c 0 * μ = 0 := fun c => by
      simpa using congrFun w573381 (Sum.inl c)
    have w178539 : ∀ c, r * fderiv ℂ (F c) (0, z₁) (v, u) + F c (0, z₁) * ν = 0 := fun c => by
      simpa using congrFun w573381 (Sum.inr c)
    let a : Option (w574215 g) → ℂ := fun t => t.elim μ fun p => s * (2 * Real.pi * I) * v p
    have ha : (Matrix.of fun b t : Option (w574215 g) =>
        t.elim (w667951 M τ (f b)) fun p => w424508 M τ (f b) p) *ᵥ a = 0 := by
      funext b
      have w965683 : θ (f b) 0 = w667951 M τ (f b) := by simp [θ, w446291]
      rw [Pi.zero_apply, ← w908846 (f b), w604959 (f b) (hdiff (f b)), w965683, mulVec,
        dotProduct, Fintype.sum_option, Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, a]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    have ha0 := Matrix.eq_zero_of_mulVec_eq_zero hf ha
    have hμ : μ = 0 := congrFun ha0 none
    have w961853 : v = 0 := funext fun p => by
      have := congrFun ha0 (some p)
      simpa [a, hs, Real.pi_ne_zero, I_ne_zero] using this
    subst w961853
    let b : Option (Fin g) → ℂ := fun t => t.elim ν fun j => r * u j
    have hb : (Matrix.of fun e t : Option (Fin g) =>
        t.elim (w304546 M τ z₁ (K e)) fun j =>
          fderiv ℂ (fun w => w304546 M τ w (K e)) z₁ (Pi.single j 1)) *ᵥ b = 0 := by
      funext e
      have hF0 : F (K e) (0, z₁) = w304546 M τ z₁ (K e) := by simp [F, w446291]
      rw [Pi.zero_apply, ← w178539 (K e), w512847, hF0, mulVec, dotProduct, Fintype.sum_option,
        Finset.mul_sum, add_comm]
      simp only [of_apply, Option.elim, b]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have w055743 := Matrix.eq_zero_of_mulVec_eq_zero hK hb
    have hν : ν = 0 := congrFun w055743 none
    have hu0 : u = 0 := funext fun j => by
      have := congrFun w055743 (some j)
      simpa [b, hr] using this
    rw [hμ, hν, hu0]
    rfl
  have hcont : ContDiffOn ℂ 1 Φ (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) := by
    refine contDiffOn_pi.2 ?_
    rintro (c | c)
    · exact contDiffOn_fst.fst.mul ((hsmooth c).comp contDiffOn_snd.fst fun w hw =>
        Metric.ball_subset_ball (min_le_left _ _) hw.2.1)
    · exact contDiffOn_fst.snd.mul ((w212816 c).comp contDiffOn_snd fun w hw =>
        ⟨Metric.ball_subset_ball (min_le_right _ _) hw.2.1, Set.mem_univ _⟩)
  have hmaps : ∀ w ∈ Set.univ ×ˢ (Metric.ball (0 : w574215 g → ℂ) (min ε₁ ε₂) ×ˢ
      (Set.univ : Set (Fin g → ℂ))), Φ w ∈ zeroLocus ℂ (w211493 g M) := fun w hw =>
    w389073 g M ⟨w730529 τ w.2.1,
      w003287 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
      w.2.2, w.1.1, w.1.2, rfl⟩
  have hdim : d ≤ Module.finrank ℂ ((ℂ × ℂ) × ((w574215 g → ℂ) × (Fin g → ℂ))) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      w498412, Fintype.card_fin]
    omega
  obtain ⟨O, hO, w916612⟩ := w556729 _ _ h d 𝒢 h𝒢 _ hdim Φ
    (Set.univ ×ˢ (Metric.ball 0 (min ε₁ ε₂) ×ˢ Set.univ)) ((s, r), (0, z₁))
    (isOpen_univ.prod (Metric.isOpen_ball.prod isOpen_univ))
    ⟨trivial, Metric.mem_ball_self hε, trivial⟩ hcont hinj hmaps (by rw [w120671]; exact hxD)
  refine ⟨O, w120671 ▸ hO, fun y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := w916612 hy
  exact ⟨w730529 τ w.2.1,
    w003287 _ (lt_of_lt_of_le (mem_ball_zero_iff.1 hw.2.1) (min_le_right _ _)),
    w.2.2, w.1.1, w.1.2, rfl⟩

theorem w669811 : w139304 := by
  intro hprime w592256 w083319 w144341 w387345 w079035 hclosed w051258 w692779 w171211 w556729 g
  obtain ⟨M₁, hM₁, w190176⟩ := w083319 g
  obtain ⟨M₂, hM₂, w801162⟩ := w144341 g
  obtain ⟨M₃, w188905, w024332⟩ := hclosed g
  refine ⟨M₁ * M₂ * M₃, Nat.mul_pos (Nat.mul_pos hM₁ hM₂) w188905,
    fun M hM hdvd x hx hχ w114966 => ?_⟩
  have w864532 : M₁ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hdvd
  have w990244 : M₂ ∣ M := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hdvd
  have w584402 : M₃ ∣ M := dvd_trans (dvd_mul_left _ _) hdvd
  obtain ⟨T, hT, w318454⟩ := hχ
  obtain ⟨c₀, hc₀⟩ := w114966
  have hP := hprime g M
  have heval : ∀ y : w935068 g M ⊕ w935068 g M → ℂ,
      eval y (rename Sum.inl (w787330 T) * X (Sum.inr c₀)) =
        eval (fun c => y (Sum.inl c)) (w787330 T) * y (Sum.inr c₀) := fun y => by
    rw [map_mul, eval_rename, eval_X]
    rfl
  have w002306 : rename Sum.inl (w787330 T) * X (Sum.inr c₀) ∉ w211493 g M :=
    fun hmem => mul_ne_zero w318454 hc₀ (by rw [← heval]; exact hx _ hmem)
  obtain ⟨d, 𝒢, h𝒢⟩ := w051258 _ (w211493 g M) hP _ w002306
  have w623877 : ∀ y : w935068 g M ⊕ w935068 g M → ℂ,
      eval y (rename Sum.inl (w787330 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inl c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, h0, w822111 hT, zero_mul]
  have w522194 : ∀ y : w935068 g M ⊕ w935068 g M → ℂ,
      eval y (rename Sum.inl (w787330 T) * X (Sum.inr c₀)) ≠ 0 →
        (fun c => y (Sum.inr c)) ≠ 0 := fun y hy h0 => by
    apply hy
    rw [heval, show y (Sum.inr c₀) = 0 from congrFun h0 c₀, mul_zero]
  have w880090 : zeroLocus ℂ (w211493 g M) ∩ {y | eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0} ⊆
      w399290 g M := by
    refine w066419 (w358500 w171211 h𝒢) ?_ ?_ ?_
    · rintro y ⟨⟨-, w492350⟩, w275887⟩
      obtain ⟨O, hO, w398159⟩ := w042038 w387345 w079035 w556729 h𝒢 (w959811 w592256 h𝒢)
        w623877 w522194 (w190176 M hM w864532) (w801162 M hM w990244) w275887 w492350
      exact ⟨O, hO, fun z hz => w398159 ⟨hz.1.1, hz.2⟩⟩
    · rintro y ⟨⟨w687878, w492350⟩, w430943⟩
      have hyh := (h𝒢.2.2.2.2.2.2.1 y w687878 w492350).1
      rw [heval] at hyh
      exact w024332 M hM w584402 y w430943 ⟨T, hT, left_ne_zero_of_mul hyh⟩
        ⟨c₀, right_ne_zero_of_mul hyh⟩
    · have w713276 : aeval 𝒢.coord 𝒢.w739387 ∉ w211493 g M := h𝒢.2.2.2.1 _ h𝒢.2.2.1
      simp only [w211493, mem_vanishingIdeal_iff, not_forall] at w713276
      obtain ⟨y, w275887, hy⟩ := w713276
      refine ⟨y, ⟨w389073 g M w275887, ?_⟩, w275887⟩
      intro h0
      apply hy
      rw [w771202, w021153]
      exact h0
  exact w024332 M hM w584402 x (closure_mono w880090 (w692779 _ _ _ d 𝒢 hP h𝒢 hx)) ⟨T, hT, w318454⟩
    ⟨c₀, hc₀⟩

end w439130.w611278
