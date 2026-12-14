module
public import P.M94780

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem w041438 {τ : Matrix (Fin g) (Fin g) ℂ} (h : w137641 τ) :
    τ ∈ w069772 g := by
  obtain ⟨hs, hpd⟩ := h
  have heq : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hs.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [heq]
  exact hpd.add hpd

private theorem w606604 {c : Polynomial ℂ} (hc : c.Monic) {z : ℂ} (hz : c.IsRoot z) :
    ‖z‖ ≤ max 1 (∑ i ∈ Finset.range c.natDegree, ‖c.coeff i‖) := by
  have hsum : z ^ c.natDegree = -∑ i ∈ Finset.range c.natDegree, c.coeff i * z ^ i := by
    have h : c.eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hc.coeff_natDegree, one_mul] at h
    linear_combination h
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · exact le_max_of_le_left h1
  refine le_max_of_le_right ?_
  obtain ⟨m, hm⟩ : ∃ m, c.natDegree = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at hsum
    simp at hsum
  rw [hm] at hsum ⊢
  have hle : ‖z‖ ^ m * ‖z‖ ≤ (∑ i ∈ Finset.range (m + 1), ‖c.coeff i‖) * ‖z‖ ^ m := by
    calc ‖z‖ ^ m * ‖z‖ = ‖z ^ (m + 1)‖ := by rw [norm_pow, pow_succ]
      _ = ‖∑ i ∈ Finset.range (m + 1), c.coeff i * z ^ i‖ := by rw [hsum, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (m + 1), ‖c.coeff i‖ * ‖z‖ ^ i := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ ≤ ∑ i ∈ Finset.range (m + 1), ‖c.coeff i‖ * ‖z‖ ^ m := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hpos : 0 < ‖z‖ ^ m := pow_pos (zero_lt_one.trans h1) m
  rw [mul_comm _ (‖z‖ ^ m)] at hle
  exact le_of_mul_le_mul_left hle hpos

private theorem w248452 {b c : Polynomial ℂ} (hb : b.Monic) (hc : c.Monic)
    (w795580 : c.natDegree = b.natDegree) (z : ℂ) :
    b.eval z - c.eval z = ∑ i ∈ Finset.range b.natDegree, (b.coeff i - c.coeff i) * z ^ i := by
  have w621878 : c.coeff b.natDegree = 1 := w795580 ▸ hc.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, w795580, ← Finset.sum_sub_distrib,
    Finset.sum_range_succ, hb.coeff_natDegree, w621878]
  simp [sub_mul]

private theorem w240684 {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (s : Multiset ℂ)
    (hs : ∀ ρ ∈ s, ε ≤ ‖z - ρ‖) : ε ^ Multiset.card s ≤ ‖(s.map fun ρ => z - ρ).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun ρ hρ => hs ρ (Multiset.mem_cons_of_mem hρ)) (pow_nonneg hε _) (norm_nonneg _)

private theorem w697409 {b : Polynomial ℂ} (hb : b.Monic) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c : Polynomial ℂ, c.Monic → c.natDegree = b.natDegree →
      (∀ i < b.natDegree, ‖c.coeff i - b.coeff i‖ < δ) →
      ∀ z, c.IsRoot z → ∃ ρ ∈ b.roots, ‖z - ρ‖ < ε := by
  set n := b.natDegree
  set K : ℝ := max 1 (∑ i ∈ Finset.range n, (‖b.coeff i‖ + 1)) 
  set M : ℝ := ∑ i ∈ Finset.range n, K ^ i with hM
  have hK1 : 1 ≤ K := le_max_left _ _
  have w646646 : 0 ≤ M := Finset.sum_nonneg fun i _ => pow_nonneg (zero_le_one.trans hK1) _
  have w277446 : 0 < ε ^ n := pow_pos hε n
  refine ⟨min 1 (ε ^ n / (M + 1)), lt_min one_pos (div_pos w277446 (by linarith)), ?_⟩
  intro c hc w795580 w639332 z hz
  by_contra hcon
  push Not at hcon
  have w769612 : ‖z‖ ≤ K := by
    refine (w606604 hc hz).trans ?_
    rw [w795580]
    refine max_le_max le_rfl (Finset.sum_le_sum fun i hi => ?_)
    have h1 := w639332 i (Finset.mem_range.mp hi)
    have h2 := norm_sub_norm_le (c.coeff i) (b.coeff i)
    have h3 : min 1 (ε ^ n / (M + 1)) ≤ 1 := min_le_left _ _
    linarith
  have w800715 : ε ^ n ≤ ‖b.eval z‖ := by
    rw [(IsAlgClosed.splits b).eval_eq_prod_roots_of_monic hb z]
    have := w240684 hε.le b.roots hcon
    rwa [IsAlgClosed.card_roots_eq_natDegree] at this
  have w579418 : c.eval z = 0 := hz
  have w974735 : ‖b.eval z‖ ≤ min 1 (ε ^ n / (M + 1)) * M := by
    rw [← sub_zero (b.eval z), ← w579418, w248452 hb hc w795580, hM, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow, norm_sub_rev]
    exact mul_le_mul (w639332 i (Finset.mem_range.mp hi)).le (pow_le_pow_left₀ (norm_nonneg _) w769612 i)
      (by positivity) (le_min zero_le_one (by positivity))
  have hlt : ε ^ n / (M + 1) * M < ε ^ n := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have w159613 : min 1 (ε ^ n / (M + 1)) * M ≤ ε ^ n / (M + 1) * M :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) w646646
  linarith

private theorem w242003 (s : Finset ℂ) :
    ∃ ε > 0, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * ε ≤ dist x y := by
  classical
  set D := ((s ×ˢ s).filter fun p : ℂ × ℂ => p.1 ≠ p.2).image fun p => dist p.1 p.2
  have hmem : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y ∈ D := fun x hx y hy hxy =>
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
  rcases D.eq_empty_or_nonempty with w739702 | w547519
  · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
    have := hmem x hx y hy hxy
    rw [w739702] at this
    simp at this
  · refine ⟨D.min' w547519 / 2, ?_, fun x hx y hy hxy => ?_⟩
    · have hpos : 0 < D.min' w547519 := by
        obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp (D.min'_mem w547519)
        rw [← hpd]
        exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      linarith
    · have := D.min'_le _ (hmem x hx y hy hxy)
      linarith

private theorem w700288 {E : Type} [TopologicalSpace E] {X : Set E}
    {p q : E → ℂ} (hp : ContinuousOn p X) (hq : ContinuousOn q X) (c : E → Polynomial ℂ) (n : ℕ)
    (w672386 : ∀ τ, (c τ).Monic) (hcd : ∀ τ, (c τ).natDegree = n)
    (hcc : ∀ i, ContinuousOn (fun τ => (c τ).coeff i) X)
    (w432456 : ∀ τ ∈ X, q τ ≠ 0 → (c τ).IsRoot (p τ / q τ))
    (w005232 : X ⊆ closure {τ | τ ∈ X ∧ q τ ≠ 0})
    (hconn : ∀ τ ∈ X, ∀ U ∈ 𝓝 τ, ∃ V ∈ 𝓝 τ, V ⊆ U ∧ IsPreconnected (V ∩ {τ | τ ∈ X ∧ q τ ≠ 0})) :
    ∃ v : E → ℂ, ContinuousOn v X ∧ ∀ τ ∈ X, q τ * v τ = p τ := by
  set A := {τ | τ ∈ X ∧ q τ ≠ 0}
  have w611673 : A ⊆ X := fun τ hτ => hτ.1
  set f : E → ℂ := fun τ => p τ / q τ with hf
  have hfc : ContinuousOn f A := (hp.mono w611673).div (hq.mono w611673) fun τ hτ => hτ.2
  have hlim : ∀ x ∈ X, ∃ y, Tendsto f (𝓝[A] x) (𝓝 y) := by
    intro x hx
    set b := c x
    have w367314 : b.Monic := w672386 x
    have w543004 : ∀ ε > 0, ∀ᶠ τ in 𝓝[A] x, ∃ ρ ∈ b.roots, dist (f τ) ρ < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hroots⟩ := w697409 w367314 hε
      have w734129 : ∀ᶠ τ in 𝓝[A] x, ∀ i ∈ Finset.range n, dist ((c τ).coeff i) (b.coeff i) < δ := by
        rw [Filter.eventually_all_finset]
        intro i _
        exact Metric.tendsto_nhds.mp (((hcc i) x hx).mono w611673) δ hδ
      filter_upwards [w734129, self_mem_nhdsWithin] with τ hτ w336141
      obtain ⟨ρ, hρ, hd⟩ := hroots (c τ) (w672386 τ) ((hcd τ).trans (hcd x).symm)
        (fun i hi => by
          rw [← dist_eq_norm]
          exact hτ i (Finset.mem_range.mpr (by rw [← hcd x]; exact hi)))
        (f τ) (w432456 τ w336141.1 w336141.2)
      exact ⟨ρ, hρ, by rw [dist_eq_norm]; exact hd⟩
    obtain ⟨ε₀, hε₀, hsep⟩ := w242003 b.roots.toFinset
    have w974988 : ∀ ρ ∈ b.roots, ∀ ρ' ∈ b.roots, ρ ≠ ρ' → 2 * ε₀ ≤ dist ρ ρ' :=
      fun ρ hρ ρ' w694965 => hsep ρ (Multiset.mem_toFinset.mpr hρ) ρ' (Multiset.mem_toFinset.mpr w694965)
    obtain ⟨U, hU, w767853⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (w543004 ε₀ hε₀)
    obtain ⟨V, hV, hVU, w202929⟩ := hconn x hx U hU
    obtain ⟨τ₀, w242663⟩ : (V ∩ A).Nonempty := mem_closure_iff_nhds.mp (w005232 hx) V hV
    obtain ⟨ρ₀, w150613, hd₀⟩ := w767853 ⟨hVU w242663.1, w242663.2⟩
    have w752278 : ∀ τ ∈ V ∩ A, dist (f τ) ρ₀ < ε₀ := by
      set W := ⋃ ρ ∈ {ρ | ρ ∈ b.roots ∧ ρ ≠ ρ₀}, Metric.ball ρ ε₀
      have w909655 : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      have hsub : f '' (V ∩ A) ⊆ Metric.ball ρ₀ ε₀ := by
        refine (w202929.image f (hfc.mono Set.inter_subset_right)).subset_left_of_subset_union
          (v := W) Metric.isOpen_ball w909655 ?_ ?_
          ⟨f τ₀, Set.mem_image_of_mem f w242663, hd₀⟩
        · refine Set.disjoint_left.mpr fun z hz₀ w925840 => ?_
          obtain ⟨ρ, ⟨hρ, w713276⟩, hz⟩ := Set.mem_iUnion₂.mp w925840
          have h2 := w974988 ρ₀ w150613 ρ hρ (Ne.symm w713276)
          have h3 := dist_triangle_left ρ₀ ρ z
          rw [Metric.mem_ball] at hz₀ hz
          linarith
        · rintro _ ⟨τ, hτ, rfl⟩
          obtain ⟨ρ, hρ, hd⟩ := w767853 ⟨hVU hτ.1, hτ.2⟩
          by_cases w194284 : ρ = ρ₀
          · exact Or.inl (by rw [← w194284]; exact hd)
          · exact Or.inr (Set.mem_iUnion₂.mpr ⟨ρ, ⟨hρ, w194284⟩, hd⟩)
      exact fun τ hτ => hsub (Set.mem_image_of_mem f hτ)
    refine ⟨ρ₀, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [w543004 (min ε ε₀) (lt_min hε hε₀), mem_nhdsWithin_of_mem_nhds hV,
      self_mem_nhdsWithin] with τ ⟨ρ, hρ, hd⟩ w619818 w336141
    have w952422 := w752278 τ ⟨w619818, w336141⟩
    by_cases w194284 : ρ = ρ₀
    · rw [← w194284]; exact hd.trans_le (min_le_left _ _)
    · have h2 := w974988 ρ hρ ρ₀ w150613 w194284
      have h3 := dist_triangle_left ρ ρ₀ (f τ)
      have h4 : dist (f τ) ρ < ε₀ := hd.trans_le (min_le_right _ _)
      linarith
  refine ⟨extendFrom A f, continuousOn_extendFrom w005232 hlim, fun τ hτ => ?_⟩
  obtain ⟨y, hy⟩ := hlim τ hτ
  rw [extendFrom_eq (w005232 hτ) hy]
  have : (𝓝[A] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (w005232 hτ)
  have h1 : Tendsto (fun σ => q σ * f σ) (𝓝[A] τ) (𝓝 (q τ * y)) :=
    (((hq τ hτ).mono w611673).tendsto).mul hy
  have h2 : Tendsto (fun σ => q σ * f σ) (𝓝[A] τ) (𝓝 (p τ)) := by
    refine ((hp τ hτ).mono w611673).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [hf]
    rw [mul_div_cancel₀ _ hσ.2]
  exact tendsto_nhds_unique h1 h2

private theorem w494889 {τ : Matrix (Fin g) (Fin g) ℂ}
    {U : Set (Matrix (Fin g) (Fin g) ℂ)} (hU : U ∈ 𝓝 τ) :
    ∃ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V ∧ IsOpen V ∧ τ ∈ V ∧ V ⊆ U := by
  let τ' : Fin g → Fin g → ℂ := τ
  let U' : Set (Fin g → Fin g → ℂ) := U
  have hU' : U' ∈ 𝓝 τ' := hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU'
  have key : ∃ V : Set (Fin g → Fin g → ℂ), Convex ℝ V ∧ IsOpen V ∧ τ' ∈ V ∧ V ⊆ U' :=
    ⟨Metric.ball τ' r, convex_ball τ' r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball⟩
  exact key

theorem w108390 : w330220 := by
  intro w724196 w759487 hconn g σ _ F hF P Q a ha hQ w432456
  have hdom : {τ : Matrix (Fin g) (Fin g) ℂ | w137641 τ} ⊆ w069772 g :=
    fun τ hτ => w041438 hτ
  have w986192 := (w724196 g σ F hF Q).1
  refine w700288 ((w724196 g σ F hF P).2.mono hdom)
    ((w724196 g σ F hF Q).2.mono hdom)
    (fun τ => a.map (aeval fun s => F s τ).toRingHom) a.natDegree (fun τ => ha.map _)
    (fun τ => ha.natDegree_map _) (fun i => ?_) (fun τ hτ hq => w432456 τ hτ hq) ?_ ?_
  · have heq : (fun τ => (a.map (aeval fun s => F s τ).toRingHom).coeff i) =
        fun τ => aeval (fun s => F s τ) (a.coeff i) := by
      funext τ
      simp [Polynomial.coeff_map]
    rw [heq]
    exact (w724196 g σ F hF (a.coeff i)).2.mono hdom
  · intro τ hτ
    rw [mem_closure_iff_nhds]
    intro t ht
    by_contra w713276
    have w579418 : ∀ᶠ σ' in 𝓝[{τ | w137641 τ}] τ, aeval (fun s => F s σ') Q = 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with σ' h1 h2
      by_contra h3
      exact w713276 ⟨σ', h1, h2, h3⟩
    obtain ⟨τ', h1, h2⟩ := hQ
    exact h2 (w759487 g _ w986192 τ hτ w579418 τ' h1)
  · intro τ _ U hU
    obtain ⟨V, hVc, hVo, w619818, hVU⟩ := w494889 hU
    exact ⟨V, hVo.mem_nhds w619818, hVU, hconn g _ w986192 V hVc hVo⟩

end w439130.w611278
