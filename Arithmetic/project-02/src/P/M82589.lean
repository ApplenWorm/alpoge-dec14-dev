import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w753509

theorem w683829 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem w160762 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem w202280 {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : w253765 σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem w697611 {g : ℕ} {C C' : w569116 ℂ g} (w328243 : C.w658876 = C'.w658876) (hE : C.v307400)
    (w745764 : C'.v307400) (hc : ∀ j w : ℕ, C.c j w = C'.c j w) : C = C' := by
  have hf : C.f = C'.f := by
    funext j
    ext n
    by_cases hn : n + j < 0
    · have h1 := hE j (n + j) hn
      have h2 := w745764 j (n + j) hn
      simp only [w569116.c, add_sub_cancel_right] at h1 h2
      rw [h1, h2]
    · push_neg at hn
      have h := hc j (n + j).toNat
      rw [Int.toNat_of_nonneg hn] at h
      simpa only [w569116.c, add_sub_cancel_right] using h
  cases C
  cases C'
  simp only [w569116.mk.injEq]
  exact ⟨w328243, hf⟩

theorem w614988 (w727006 : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {U : w166840 X n}
    (hU : U.w712291) {f : X → ℂ} (hf : U.w750543 f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.v957260
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.v832321 (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := w727006.w329465 n X U hU.1
  have w123776 : U.w021741 (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, w245098, -⟩ := hfin.2 _ w123776
  have := w245098
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.v832321 (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.v832321 (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have w107972 : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.v832321 (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with w799076
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [w799076, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have w432456 : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [w799076, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using w107972 x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((w727006.w793227 n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => w432456 y hy) hx hx'

theorem w621924 {X : Type} [TopologicalSpace X] {U : w166840 X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.w038698 β e σ r) {f : X → ℂ} (hf : U.w418478 f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, w234761, huniq⟩ := hE
  choose M hM using hb
  choose ε hε w247811 using fun i => w683829 (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have w901280 : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' w901280 with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have w217079 : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have w592256 : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have w276637 : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have w752278 : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, w055743, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ w217079 w592256) h)
      · exact Or.inr ⟨b, w055743, lt_of_lt_of_le hb w592256⟩
    obtain ⟨⟨i, s⟩, ⟨w599326, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨w429416, hβ, -, hσ⟩ := w234761 i
    have hpx : U.p x 0 = w946858 (β i) (e i) s := by rw [← hsx]; exact (hσ s w599326).2
    have hs0 : s ≠ 0 := w599326.1
    have hsr : ‖s‖ ^ e i < r := w599326.2
    have w533691 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases w480332 : β i with _ | w277002
      · rw [w480332] at hpx
        simp only [w946858, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, w055743, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ w217079 w533691).mp h
        · exfalso
          have h1 := (hroots b w055743).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr w533691).mpr hsr
          linarith
      · rw [w480332] at hpx
        simp only [w946858, Option.elim] at hpx
        have w717596 := hβ w277002 w480332
        have hn : ‖U.p x 0 - w277002‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, w055743, hb⟩
        · exfalso
          have h1 := (hroots w277002 w717596).1
          have h2 := norm_sub_norm_le (U.p x 0) w277002
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ w217079 w592256
          linarith
        · by_cases w917417 : b = w277002
          · rw [← hn, ← w917417]; exact hb
          · exfalso
            have h1 := (hroots w277002 w717596).2 b w055743 w917417
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) w277002
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have w211589 : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le w429416.ne').mp (lt_of_lt_of_le hst (w276637 i))
    have := w247811 i s hs0 w211589
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, w145145, w906346⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, w790760⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, w333658, w159613⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp w159613 z hz⟩
      have := (mem_iInter₂.mp w333658.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|w145145| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (w752278 x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have w223827 : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact w790760 _ hmem
    have w724563 : 0 ≤ w142498 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have w654061 : w142498 (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [w142498, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le w223827 a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ w145145 * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := w906346 x hx
      _ ≤ |w145145| * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |w145145| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end w753509

theorem w753509 : w129365 := by
  unfold w129365 w778971
  intro w727006 w481695 g X _ U C G ψ hV hN w649543 x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := w727006.w076362 X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := w481695 g X U C G ψ k β e σ r hV.1 hE hN
  obtain ⟨K, hK⟩ := w649543
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine w753509.w202280 (K := K) ?_ (hi i).2.1
    obtain ⟨w429416, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [w753509.w160762 w429416 hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have w573381 : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hconst : ∀ j w : ℕ, (C x).c j w = (C x').c j w := by
    intro j w
    have w700477 : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := (hi i).2.2 j w
      refine ⟨M, ?_⟩
      filter_upwards [hM, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
      rw [w573381 i, add_zero] at hs
      have h1 : 1 ≤ ‖s‖ ^ ((w : ℝ) * b i) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
          (mem_ball_zero_iff.mp hs1).le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
    obtain ⟨M, hM⟩ := w753509.w621924 hE (hN.w998366 j w) w700477
    exact w753509.w614988 w727006 hV (hN.w998366 j w).1 hM x hx x' hx'
  exact w753509.w697611 ((hN.fibre x).2.2.2.1.trans (hN.fibre x').2.2.2.1.symm)
    (hN.fibre x).2.1 (hN.fibre x').2.1 hconst

end w439130.w705092.w303889
