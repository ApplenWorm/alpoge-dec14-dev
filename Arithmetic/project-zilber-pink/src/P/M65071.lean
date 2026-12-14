module
public import Mathlib

@[expose] public section

noncomputable section

namespace w439130.w611278

open Filter Topology Metric

variable {ι X : Type*} [Fintype ι]

def w518246 (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ) : Set ℂ := {v | ∃ x, w x = w₀ ∧ y x = v}

omit [Fintype ι] in
theorem w030531 (P : Polynomial (MvPolynomial ι ℂ)) (w₀ : ι → ℂ) (v : ℂ)
    (w573381 : (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0) :
    ∀ᶠ q : (ι → ℂ) × ℂ × ℂ in 𝓝 (w₀, v, v), (P.map (MvPolynomial.eval q.1)).eval q.2.1 = 0 →
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = 0 → q.2.1 = q.2.2 := by
  set n := P.natDegree + 1 with hn
  have w795580 : ∀ a : ι → ℂ, (P.map (MvPolynomial.eval a)).natDegree < n :=
    fun a => lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  let R : (ι → ℂ) × ℂ × ℂ → ℂ := fun q => ∑ j ∈ Finset.range n,
    MvPolynomial.eval q.1 (P.coeff j) * ∑ k ∈ Finset.range j, q.2.1 ^ k * q.2.2 ^ (j - 1 - k)
  have hR : Continuous R :=
    continuous_finsetSum _ fun j _ => ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun k _ => by fun_prop)
  have w000881 : ∀ (a : ι → ℂ) (t : ℂ), (P.map (MvPolynomial.eval a)).eval t =
      ∑ j ∈ Finset.range n, MvPolynomial.eval a (P.coeff j) * t ^ j := by
    intro a t
    rw [Polynomial.eval_eq_sum_range' (w795580 a)]
    simp [Polynomial.coeff_map]
  have w221876 : R (w₀, v, v) ≠ 0 := by
    convert w573381 using 1
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) n (w795580 w₀)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, mul_assoc]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => v ^ (j - 1)) fun k hk => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega]
    simp
  have hsub : ∀ q : (ι → ℂ) × ℂ × ℂ, (P.map (MvPolynomial.eval q.1)).eval q.2.1 -
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = R q * (q.2.1 - q.2.2) := by
    intro q
    rw [w000881, w000881, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  filter_upwards [hR.continuousAt.eventually_ne w221876] with q hq h1 h2
  have h := hsub q
  rw [h1, h2, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hq)

theorem w896902 (s : Finset ℂ) (j : ℕ) {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) :
    ‖s.val.esymm j‖ ≤ s.card.choose j * B ^ j := by
  have he := Finset.esymm_map_val id s j
  rw [Multiset.map_id] at he
  rw [he]
  calc ‖∑ t ∈ s.powersetCard j, ∏ i ∈ t, id i‖ ≤ ∑ t ∈ s.powersetCard j, ‖∏ i ∈ t, id i‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s.powersetCard j, B ^ j := Finset.sum_le_sum fun t ht => by
        have ht' := Finset.mem_powersetCard.1 ht
        rw [norm_prod, ← ht'.2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => h i (ht'.1 hi)
    _ = s.card.choose j * B ^ j := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private theorem w132920 (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ)
    (P : Polynomial (MvPolynomial ι ℂ)) (w432456 : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hfin : (w518246 w y w₀).Finite)
    (w197245 : ∀ x, w x = w₀ → (P.map (MvPolynomial.eval w₀)).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x = w₀ → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball w₀ r) ∧
      β w₀ = y x ∧ ∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u)
    (w031074 : ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = w518246 w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        w518246 w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S := by
  classical
  set S := hfin.toFinset with hS
  have w939350 : (S : Set ℂ) = w518246 w y w₀ := hfin.coe_toFinset
  have w751357 : ∀ v ∈ S, ∃ r : ℝ, ∃ β : (ι → ℂ) → ℂ, 0 < r ∧ DifferentiableOn ℂ β (ball w₀ r) ∧ β w₀ = v ∧
      (∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u) ∧
      (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0 := by
    intro v w573381
    rw [hfin.mem_toFinset] at w573381
    obtain ⟨x, hx, rfl⟩ := w573381
    obtain ⟨r, hr, β, hβ, w655147, w522971⟩ := hloc x hx
    exact ⟨r, β, hr, hβ, w655147, w522971, w197245 x hx⟩
  choose! r β hr w675720 w814361 w522971 hd using w751357
  have w189853 : ∀ v ∈ S, DifferentiableAt ℂ (β v) w₀ := fun v w573381 =>
    (w675720 v w573381).differentiableAt (ball_mem_nhds w₀ (hr v w573381))
  have huniq : ∀ v ∈ S, ∃ η > 0, ∀ (a : ι → ℂ) (t t' : ℂ), dist a w₀ < η → dist t v < η → dist t' v < η →
      (P.map (MvPolynomial.eval a)).eval t = 0 → (P.map (MvPolynomial.eval a)).eval t' = 0 → t = t' := by
    intro v w573381
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (w030531 P w₀ v (hd v w573381))
    refine ⟨η, hη, fun a t t' ha ht ht' h1 h2 => h (y := (a, t, t')) ?_ h1 h2⟩
    simp only [Prod.dist_eq, max_lt_iff]
    exact ⟨ha, ht, ht'⟩
  choose! η hη w052094 using huniq
  have hsep : ∀ v ∈ S, ∀ v' ∈ S, ∀ᶠ ε in 𝓝 (0 : ℝ), v ≠ v' → 2 * ε < dist v v' := by
    intro v _ v' _
    by_cases w920957 : v = v'
    · exact Eventually.of_forall fun _ h => absurd w920957 h
    · have ht : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) :=
        (by fun_prop : Continuous fun ε : ℝ => 2 * ε).tendsto' 0 0 (by simp)
      exact (ht.eventually (gt_mem_nhds (dist_pos.2 w920957))).mono fun _ h _ => h
  obtain ⟨ε, hε, w665038, w677144⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
      ∀ v ∈ S, ε < η v := by
    have w264725 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
        ∀ v ∈ S, ε < η v := by
      refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
      exact ((eventually_all_finset S).2 fun v w573381 => (eventually_all_finset S).2 fun v' hv' =>
        hsep v w573381 v' hv').and ((eventually_all_finset S).2 fun v w573381 => gt_mem_nhds (hη v w573381))
    exact w264725.exists
  have w752278 : ∃ ρ > 0, ∀ x, dist (w x) w₀ < ρ → ∃ v ∈ S, dist (y x) v < ε := by
    by_contra! hcon
    choose s hs1 w344415 using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have ht : Tendsto (fun k => w (s k)) atTop (𝓝 w₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hs1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨x₀, hx₀, φ, -, hy⟩ := w031074 s ht
    have hmem : y x₀ ∈ S := by
      rw [hfin.mem_toFinset]
      exact ⟨x₀, hx₀, rfl⟩
    obtain ⟨k, hk⟩ := (hy.eventually (ball_mem_nhds (y x₀) hε)).exists
    exact absurd (w344415 (φ k) (y x₀) hmem) (not_le.2 (mem_ball.1 hk))
  obtain ⟨ρ, hρ, w046161⟩ := w752278
  have hball : ∀ δ > 0, ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < δ := fun δ hδ =>
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun _ h => h⟩
  have w000881 : ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < ρ ∧
      ∀ v ∈ S, dist w₁ w₀ < r v ∧ dist w₁ w₀ < η v ∧ dist (β v w₁) v < ε := by
    refine (hball ρ hρ).and ((eventually_all_finset S).2 fun v w573381 => ?_)
    refine (hball _ (hr v w573381)).and ((hball _ (hη v w573381)).and ?_)
    have hc := ((w189853 v w573381).continuousAt.eventually (ball_mem_nhds (β v w₀) hε))
    exact hc.mono fun w₁ h => by rwa [w814361 v w573381] at h
  refine ⟨S, β, w939350, w189853, w000881.mono fun w₁ ⟨h1, h2⟩ => ?_⟩
  have hinj : Set.InjOn (fun v => β v w₁) S := by
    intro v w573381 v' hv' heq
    by_contra w713276
    have hs := w665038 v w573381 v' hv' w713276
    have a1 := (h2 v w573381).2.2
    have a2 := (h2 v' hv').2.2
    have w631905 : dist v v' ≤ dist (β v w₁) v + dist (β v' w₁) v' := by
      calc dist v v' ≤ dist v (β v w₁) + dist (β v w₁) v' := dist_triangle _ _ _
        _ = dist (β v w₁) v + dist (β v' w₁) v' := by
          simp only at heq
          rw [heq, dist_comm v]
    linarith
  refine ⟨Set.ext fun u => ⟨?_, ?_⟩, hinj⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, w573381, w672845⟩ := w046161 x (by rwa [hx])
    obtain ⟨x', hx', hy'⟩ := w522971 v w573381 w₁ (h2 v w573381).1
    have h1 : (P.map (MvPolynomial.eval w₁)).eval (y x) = 0 := by rw [← hx]; exact w432456 x
    have h2' : (P.map (MvPolynomial.eval w₁)).eval (β v w₁) = 0 := by rw [← hy', ← hx']; exact w432456 x'
    have := w052094 v w573381 w₁ (y x) (β v w₁) (h2 v w573381).2.1 (w672845.trans (w677144 v w573381))
      ((h2 v w573381).2.2.trans (w677144 v w573381)) h1 h2'
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨v, w573381, this.symm⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro ⟨v, w573381, rfl⟩
    exact w522971 v w573381 w₁ (h2 v w573381).1

theorem w504749 (w : X → ι → ℂ) (y : X → ℂ) {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (w371901 : U.Nonempty) (P : Polynomial (MvPolynomial ι ℂ))
    (w432456 : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hP : ∀ w₀ ∈ U, P.map (MvPolynomial.eval w₀) ≠ 0)
    (w197245 : ∀ x, w x ∈ U → (P.map (MvPolynomial.eval (w x))).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x ∈ U → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball (w x) r) ∧
      β (w x) = y x ∧ ∀ u ∈ ball (w x) r, ∃ x', w x' = u ∧ y x' = β u)
    (w031074 : ∀ w₀ ∈ U, ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ K : ℕ, (∀ w₀ ∈ U, ∃ hf : (w518246 w y w₀).Finite, hf.toFinset.card = K) ∧
      ∀ (j : ℕ) (F : (ι → ℂ) → ℂ), (∀ w₁ ∈ U, ∀ hf : (w518246 w y w₁).Finite,
        F w₁ = hf.toFinset.val.esymm j) → DifferentiableOn ℂ F U := by
  classical
  have hfin : ∀ w₀ ∈ U, (w518246 w y w₀).Finite := fun w₀ hw₀ =>
    (Polynomial.finite_setOfPred_isRoot (hP w₀ hw₀)).subset fun v ⟨x, hx, w573381⟩ => by
      subst hx w573381
      exact w432456 x
  have hl : ∀ w₀ ∈ U, ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = w518246 w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        w518246 w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S :=
    fun w₀ hw₀ => w132920 w y w₀ P w432456 (hfin w₀ hw₀)
      (fun x hx => by subst hx; exact w197245 x hw₀) (fun x hx => by subst hx; exact hloc x hw₀) (w031074 w₀ hw₀)
  have hcard : ∀ w₀ ∈ U, ∀ᶠ w₁ in 𝓝 w₀, (w518246 w y w₁).ncard = (w518246 w y w₀).ncard := by
    intro w₀ hw₀
    obtain ⟨S, β, hS, -, w000881⟩ := hl w₀ hw₀
    filter_upwards [w000881] with w₁ h
    rw [h.1, ← hS, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injOn h.2]
  obtain ⟨w', hw'⟩ := w371901
  refine ⟨(w518246 w y w').ncard, fun w₀ hw₀ => ⟨hfin w₀ hw₀, ?_⟩, fun j F hF => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (hfin w₀ hw₀)]
    exact hUc.constant (f := fun a => (w518246 w y a).ncard)
      (fun a ha => (continuousAt_const.congr ((hcard a ha).mono fun _ h => h.symm)).continuousWithinAt) hw₀ hw'
  · intro w₀ hw₀
    obtain ⟨S, β, -, hβ, w000881⟩ := hl w₀ hw₀
    have w728137 : ∀ t : Finset ℂ, t ⊆ S → DifferentiableAt ℂ (fun w₁ => ∏ v ∈ t, β v w₁) w₀ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hsub
        simp only [Finset.prod_insert ha]
        exact (hβ a (hsub (Finset.mem_insert_self a t))).mul (ih ((Finset.subset_insert a t).trans hsub))
    have hG : DifferentiableAt ℂ (fun w₁ => ∑ t ∈ S.powersetCard j, ∏ v ∈ t, β v w₁) w₀ :=
      DifferentiableAt.fun_sum fun t ht => w728137 t (Finset.mem_powersetCard.1 ht).1
    refine (hG.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [w000881, hUo.mem_nhds hw₀] with w₁ h hw₁
    rw [hF w₁ hw₁ (hfin w₁ hw₁)]
    have ht : (hfin w₁ hw₁).toFinset = S.image fun v => β v w₁ := by
      ext u
      rw [Set.Finite.mem_toFinset, h.1, Finset.mem_coe]
    rw [ht, Finset.image_val_of_injOn h.2, Finset.esymm_map_val]

end w439130.w611278
