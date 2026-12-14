import P.M31198

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w541206.w911996
open w772194 (v506607)

private lemma w787611 {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : w253765 σ φ a)
    (hb : ∃ C, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s)| ≤ C) : a = 0 := by
  by_contra ha
  obtain ⟨c, hc⟩ := h
  obtain ⟨C, hC⟩ := hb
  have w463900 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] 0) atBot := by
    simp_rw [Real.log_pow]
    exact ((Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by norm_num))
  have habs : Tendsto (fun s : ℂ => |a| * |Real.log (‖s‖ ^ 2)|) (𝓝[≠] 0) atTop :=
    (tendsto_abs_atBot_atTop.comp w463900).const_mul_atTop (abs_pos.2 ha)
  obtain ⟨s, hs1, w344415, w874173⟩ := (hc.and (hC.and (habs.eventually_gt_atTop (c + C)))).exists
  have : |a * Real.log (‖s‖ ^ 2)| ≤ c + C := by
    calc |a * Real.log (‖s‖ ^ 2)| = |φ (σ s) - (φ (σ s) - a * Real.log (‖s‖ ^ 2))| := by ring_nf
      _ ≤ |φ (σ s)| + |φ (σ s) - a * Real.log (‖s‖ ^ 2)| := abs_sub _ _
      _ ≤ c + C := by linarith
  rw [abs_mul] at this
  linarith

variable {X : Type} [TopologicalSpace X]

private lemma w282603 (A : v298554 X) {τ : ℂ → X} {P : A.G → Prop}
    (hτ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt τ s) (h : A.v858877 τ P) : ∃ g, P g := by
  obtain ⟨ε, hε, hcont⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hτ)
  have w740289 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ε ∧ 0 < r :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hε)).and self_mem_nhdsWithin
  obtain ⟨r, hr, hrε, hr0⟩ := (h.and w740289).exists
  have w645889 : ∀ t : ℝ, ContinuousAt τ (circleMap 0 r t) := fun t => hcont
    (by rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr0]; exact hrε)
    (by rw [mem_compl_singleton_iff, ← norm_ne_zero_iff, norm_circleMap_zero]; exact (abs_pos.2 hr0.ne').ne')
  let L : C(unitInterval, X) := ⟨fun t => τ (circleMap 0 r (2 * Real.pi * t)), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := τ ∘ circleMap 0 r) ((w645889 _).comp (continuous_circleMap 0 r).continuousAt)
      (continuous_const.mul continuous_subtype_val).continuousAt⟩
  have w511153 : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  obtain ⟨z, hz⟩ := A.principal.surj (L 0) trivial
  obtain ⟨Γ, hΓ, -⟩ := w511153.exists_path_lifts L z hz.symm
  let γ : ℝ → A.Z := fun θ => Γ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
  have hγ : Continuous γ := Γ.continuous.comp (continuous_projIcc.comp (continuous_id.div_const _))
  have w006247 : ∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = τ (circleMap 0 r θ) := by
    intro θ hθ
    have hmem : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hθ.1 (by positivity)
      · rw [div_le_one (by positivity)]; exact hθ.2
    have := congrFun hΓ (projIcc 0 1 zero_le_one (θ / (2 * Real.pi)))
    simp only [Function.comp, L, ContinuousMap.coe_mk, projIcc_of_mem _ hmem] at this
    rw [mul_div_cancel₀ _ (by positivity)] at this
    simp only [γ, projIcc_of_mem _ hmem]
    exact this
  have w234761 : A.π (γ (2 * Real.pi)) = A.π (γ 0) := by
    rw [w006247 _ ⟨by positivity, le_rfl⟩, w006247 _ ⟨le_rfl, by positivity⟩, ← zero_add (2 * Real.pi),
      periodic_circleMap]
  obtain ⟨g, hg, -⟩ := A.principal.trans (γ 0) (γ (2 * Real.pi)) trivial w234761
  exact ⟨g, hr γ hγ.continuousOn w006247 g hg.symm⟩

private lemma w978537 (A : v298554 X) {m : ℝ} (h : A.w648708 m 1) : m = 0 := by
  obtain ⟨l, hl, b, hb⟩ := h
  have := hb A.t₀
  simp only [one_pow, one_smul, left_eq_add, mul_eq_zero, Nat.cast_eq_zero] at this
  exact this.resolve_left (by omega)

variable {Y : Type} [TopologicalSpace Y]

private lemma w313028 {C : w166840 Y 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y}
    {r : ℝ} (hE : C.w038698 β e σ r) (i : Fin k) : C.w650034 (σ i) := by
  obtain ⟨hr, -, w234761, -⟩ := hE
  obtain ⟨he, -, hcont, hmaps⟩ := w234761 i
  have hopen : IsOpen (w940834 (e i) r) :=
    isOpen_compl_singleton.inter (isOpen_lt (continuous_norm.pow (e i)) continuous_const)
  have w752278 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := by
      have : Continuous fun s : ℂ => ‖s‖ ^ e i := by fun_prop
      exact this.continuousAt.eventually_lt continuousAt_const (by simp [zero_pow he.ne', hr])
    exact (eventually_nhdsWithin_of_eventually_nhds h0).and self_mem_nhdsWithin |>.mono
      fun s hs => ⟨hs.2, hs.1⟩
  refine ⟨w752278.mono fun s hs => ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmaps s hs).1⟩, fun j => ?_⟩
  have w926604 : MeromorphicAt (w946858 (β i) (e i)) 0 := by
    cases β i with
    | none => exact ((analyticAt_id.pow _).meromorphicAt).inv
    | some b => exact (analyticAt_const.add (analyticAt_id.pow _)).meromorphicAt
  refine w926604.congr (w752278.mono fun s hs => ?_)
  rw [Subsingleton.elim j 0]
  exact (hmaps s hs).2.symm

private lemma w223226 {C : w166840 Y 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → Y}
    {r ρ : ℝ} (hE : C.w038698 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {x : Y} (hx : x ∈ C.Ω)
    (w965006 : ρ⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) :
    ∃ i s, s ∈ w940834 (e i) r ∧ ‖s‖ ^ e i < ρ ∧ σ i s = x := by
  obtain ⟨hr, hroots, w234761, hcover⟩ := hE
  have w368581 : r⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hρr
  obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hcover x hx (w965006.imp (fun h => w368581.trans_lt h)
    fun ⟨b, hb, h⟩ => ⟨b, hb, h.trans_le hρr⟩)
  dsimp only at hs hσ
  refine ⟨i, s, hs, ?_, hσ⟩
  obtain ⟨-, hβ, -, hmaps⟩ := w234761 i
  have hp : C.p x 0 = w946858 (β i) (e i) s := hσ ▸ (hmaps s hs).2
  have hs0 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hsr : ‖s‖ ^ e i < r := hs.2
  cases w521748 : β i with
  | none =>
    simp only [w521748, w946858, Option.elim] at hp
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hp, norm_inv, norm_pow]
    rcases w965006 with h | ⟨b, hb, h⟩
    · rw [hnorm] at h
      exact (inv_lt_inv₀ hρ hs0).1 h
    · exfalso
      have h1 := norm_sub_norm_le (C.p x 0) b
      have h2 := (hroots b hb).1
      have h3 : r⁻¹ < (‖s‖ ^ e i)⁻¹ := (inv_lt_inv₀ hr hs0).2 hsr
      rw [hnorm] at h1
      linarith
  | some bi =>
    simp only [w521748, w946858, Option.elim] at hp
    have w432456 := hβ bi w521748
    have hd : ‖C.p x 0 - bi‖ = ‖s‖ ^ e i := by rw [hp, add_sub_cancel_left, norm_pow]
    rcases w965006 with h | ⟨b, hb, h⟩
    · exfalso
      have h1 := norm_sub_norm_le (C.p x 0) bi
      have h2 := (hroots bi w432456).1
      linarith
    · by_cases w917417 : b = bi
      · subst w917417
        rw [← hd]
        exact h
      · exfalso
        have h1 := (hroots bi w432456).2 b hb w917417
        have h2 : ‖b - bi‖ ≤ ‖C.p x 0 - bi‖ + ‖C.p x 0 - b‖ := by
          calc ‖b - bi‖ = ‖(C.p x 0 - bi) - (C.p x 0 - b)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith

private lemma w635873 {n : ℕ} {U : w166840 Y n} (hS : w742713) (hU : U.w169128) {F : Y → ℝ}
    (hF : ContinuousOn F U.Ω) {K : Set (v506607 n)} (hK : IsCompact K) (w898973 : ∀ ξ ∈ K, MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ M, ∀ x ∈ U.Ω, U.p x ∈ K → |F x| ≤ M := by
  refine hK.induction_on (p := fun S => ∃ M, ∀ x ∈ U.Ω, U.p x ∈ S → |F x| ≤ M) ⟨0, fun _ _ h => h.elim⟩
    (fun s t hst ⟨M, hM⟩ => ⟨M, fun x hx h => hM x hx (hst h)⟩)
    (fun s t ⟨M, hM⟩ ⟨N, hN⟩ => ⟨max M N, fun x hx h => h.elim (fun h => (hM x hx h).trans (le_max_left _ _))
      fun h => (hN x hx h).trans (le_max_right _ _)⟩) fun ξ hξ => ?_
  have hopen : IsOpen {ζ : v506607 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen ξ (w898973 ξ hξ)
  obtain ⟨-, -, w345188, -⟩ := hS n Y U hU
  obtain ⟨τ, hτ, hbij⟩ := w345188 (Metric.ball ξ ε) Metric.isOpen_ball (convex_ball ξ ε) fun ζ hζ => hball hζ
  have hsub : Metric.closedBall ξ (ε / 2) ⊆ Metric.ball ξ ε := Metric.closedBall_subset_ball (by linarith)
  have hbound : ∀ j, ∃ C, ∀ ζ ∈ Metric.closedBall ξ (ε / 2), ‖F (τ j ζ)‖ ≤ C := fun j =>
    (isCompact_closedBall ξ (ε / 2)).exists_bound_of_continuousOn
      ((hF.comp (hτ j).2.1 fun ζ hζ => ((hτ j).2.2 ζ hζ).1).mono hsub)
  choose C hC using hbound
  refine ⟨Metric.ball ξ (ε / 2), nhdsWithin_le_nhds (Metric.ball_mem_nhds ξ (by linarith)), ∑ j, |C j|,
    fun x hx hpx => ?_⟩
  obtain ⟨j, -, hj⟩ := (hbij (U.p x) (hsub (Metric.ball_subset_closedBall hpx))).surjOn ⟨hx, rfl⟩
  dsimp only at hj
  have := hC j (U.p x) (Metric.ball_subset_closedBall hpx)
  rw [hj, Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ j)))

private lemma w621924 {C : w166840 Y 1} (hS : w742713) (hC : C.w169128) {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → Y} {r : ℝ} (hE : C.w038698 β e σ r) {F : Y → ℝ} (hF : ContinuousOn F C.Ω)
    (w890221 : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |F (σ i s)| ≤ c) : ∃ M, ∀ x ∈ C.Ω, |F x| ≤ M := by
  choose c hc using w890221
  obtain ⟨δ, hδ, w752278⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (eventually_all.2 hc))
  set δ' := min δ 1 with w472162
  have w604623 : 0 < δ' := lt_min hδ one_pos
  set ρ := min r (δ' ^ ∑ i, e i) with w782590
  have hρ : 0 < ρ := lt_min hE.1 (pow_pos w604623 _)
  have hρr : ρ ≤ r := min_le_left _ _
  let K : Set (v506607 1) := {ξ | ‖ξ 0‖ ≤ ρ⁻¹ ∧ ∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ρ ≤ ‖ξ 0 - b‖}
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hK' : K = {ξ : v506607 1 | ‖ξ 0‖ ≤ ρ⁻¹} ∩
          ⋂ b : ℂ, ⋂ (_ : MvPolynomial.eval (fun _ => b) C.Δ = 0), {ξ : v506607 1 | ρ ≤ ‖ξ 0 - b‖} := by
        ext ξ
        simp only [K, mem_inter_iff, mem_iInter]
        rfl
      rw [hK']
      exact (isClosed_le (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
        (isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_le continuous_const
          (continuous_norm.comp ((continuous_apply 0).sub continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : v506607 1)) (r := ρ⁻¹)).subset fun ξ hξ => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (inv_nonneg.2 hρ.le)]
      intro j
      rw [Subsingleton.elim j 0]
      exact hξ.1
  have w898973 : ∀ ξ ∈ K, MvPolynomial.eval ξ C.Δ ≠ 0 := by
    intro ξ hξ h
    have w474137 : ξ = fun _ => ξ 0 := funext fun j => by rw [Subsingleton.elim j 0]
    rw [w474137] at h
    have := hξ.2 _ h
    simp only [sub_self, norm_zero] at this
    linarith
  obtain ⟨M, hM⟩ := w635873 hS hC hF hKc w898973
  refine ⟨max M (∑ i, |c i|), fun x hx => ?_⟩
  by_cases hxK : C.p x ∈ K
  · exact (hM x hx hxK).trans (le_max_left _ _)
  · have w965006 : ρ⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ := by
      simp only [K, mem_ofPred_eq, not_and_or, not_le, not_forall, exists_prop] at hxK
      exact hxK
    obtain ⟨i, s, hs, w054901, rfl⟩ := w223226 hE hρ hρr hx w965006
    have hsδ : ‖s‖ < δ' := by
      by_contra h
      replace h := not_lt.1 h
      have h1 : δ' ^ ∑ j, e j ≤ δ' ^ e i := pow_le_pow_of_le_one w604623.le (min_le_right _ _)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
      have h2 : δ' ^ e i ≤ ‖s‖ ^ e i := pow_le_pow_left₀ w604623.le h _
      have h3 : ρ ≤ δ' ^ ∑ j, e j := min_le_right _ _
      linarith
    have := w752278 (by rw [dist_zero_right]; exact hsδ.trans_le (min_le_left _ _)) hs.1 i
    exact this.trans ((le_abs_self _).trans
      ((Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)).trans (le_max_right _ _)))

theorem w860260 : w366211 := by
  intro w727006 w454279 n X Y _ _ U V ι A ψ θ hU hV hι w428092 w245098 hψ hθ w965683 w836948 w557112 w636478
  obtain ⟨k, β, e, σ, r, hE⟩ := w727006.w076362 Y V hV
  have w275348 := w454279 n X U hU
  have hV' := w275348.2 1 Y V ι hV hι w428092 w245098
  have w717070 : ContinuousOn (ψ ∘ ι) V.Ω :=
    ((w727006.w998366 1 Y V hV).2.2.2.2.2.2.2.2 _ (hV'.2.2.2 ψ hψ)).1
  have w890221 : ∀ i, ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |(ψ ∘ ι) (σ i s)| ≤ c := by
    intro i
    have w691869 := w313028 hE i
    have w835254 : U.w650034 (ι ∘ σ i) := hV'.1 _ w691869
    obtain ⟨a, ha⟩ := (w275348.1 _ w835254).2.2 θ hθ
    obtain ⟨b, hb⟩ := (w275348.1 _ w835254).2.2 ψ hψ
    obtain ⟨C₀, hC₀⟩ := w965683
    obtain ⟨C₁, hC₁⟩ := w636478
    have ha0 : a = 0 := by
      refine w787611 ha ⟨max C₁ C₀, w691869.1.mono fun s hs => ?_⟩
      have h1 := hC₁ _ hs.2
      have h0 := hC₀ _ (w428092 hs.2)
      simp only [Function.comp, Pi.zero_apply, zero_add] at h1 h0 ⊢
      rw [abs_le]
      constructor <;> [linarith [le_max_right C₁ C₀]; linarith [le_max_left C₁ C₀]]
    have hmono := (w557112 _ a w835254 ha).and (w836948 _ b w835254 hb)
    obtain ⟨g, hg1, hg⟩ := w282603 A (P := fun g => (g = 1 ↔ a = 0) ∧ A.w648708 (-b) g)
      (w835254.1.mono fun _ h => h.1)
      (hmono.mono fun _ h γ hc hγ g hg => ⟨h.1 γ hc hγ g hg, h.2 γ hc hγ g hg⟩)
    obtain rfl := hg1.2 ha0
    have w055743 : b = 0 := by simpa using w978537 A hg
    subst w055743
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, hc.mono fun s hs => by simpa using hs⟩
  obtain ⟨M, hM⟩ := w621924 w727006.w793227 hV hE w717070 w890221
  exact ⟨⟨M, fun x hx => by simpa using (abs_le.1 (hM x hx)).2⟩,
    ⟨M, fun x hx => by have := (abs_le.1 (hM x hx)).1; simp only [Pi.zero_apply]; linarith⟩⟩

end w439130.w705092.w541206.w911996
