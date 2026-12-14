import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

theorem w431931 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ w772194.w142498 v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem w159518 : w338593 := by
  classical
  intro w537204 w752587 w770113 density w776098 w959627 w287499
  obtain ⟨c0, hc0⟩ := w287499
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, w926297, hp, hbase, w938110, w749115⟩ := w776098 (n + 1) X U hU
  have w686596 := w537204.germ (n + 1) U.Ω C w926297
  have hdom : ∀ x : U.Ω, x ∈ C.v202846 := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.w750543 h → Continuous h := by
    intro h hh
    have h1 := (w686596.smooth ℂ h (w686596.w499379 h hh).1).1
    have h2 : C.v202846 = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have w190203 : ∀ x : X, 0 ≤ v728589 g x := fun x => w431931 _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + v728589 g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).v296260 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).v434556 g c m x).toNNReal
    with hM
  have w905566 : ∀ k, C.w969028 (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.v202846, ∃ ψ : w772194.v506607 (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ w772194.w292380 ψ (C.p x) v := by
      intro x hx
      let G : w772194.v506607 (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (w686596.w499379 (fun y : U.Ω => g i y) ((w938110 (g i)).1 (hg i))).2.1 x hx
      have L1 := (w770113 (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (w770113 (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + w772194.w142498 (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + w772194.w142498 (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [w686596.w043687 x hx] with ξ hξ
        simp only [Function.comp_apply, φ, w310941.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + w772194.w142498 (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : w772194.v506607 (n + 1) =>
            Real.log (1 + w772194.w142498 (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (w537204.second.w074797 (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (w537204.second.w074797 (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have w694113 := (w537204.second.w074797 (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 w694113
        rw [w694113, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ w772194.w292380 (φ k ∘ C.sec x) (C.p x) v
      rw [(w537204.second.w048799 (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l w794563 x
    simp only [φ]
    have := w190203 (x : X)
    gcongr
  have w800729 : C.w658539 a fun x => f x := (w959627 n X U C a hp).1 f hf.1
  have w387345 : ∀ k, C.w632355 a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((w959627 n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).v434556 g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + w772194.w142498 (C.p x) := by
      have := w431931 (C.p x); linarith
    have hd := density (f x) (v728589 g (x : X)) c (1 + w772194.w142498 (C.p x)) m (w190203 x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + v728589 g (x : X)) +
            m * Real.log (1 + w772194.w142498 (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, w310941.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + v728589 g (x : X)) +
              m * Real.log (1 + w772194.w142498 (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [w166840.v434556, w166840.slice]
          rw [← hp x]
          have h1 := (w752587 n a).1 (C.p x)
          have h2 := w431931 (Fin.tail (C.p x) : w772194.v506607 n)
          have h3 : w772194.w142498 (Fin.tail (C.p x) : w772194.v506607 n) ≤
              w772194.w142498 (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', w801706, w477029, w096776⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M w926297 hbase w905566 hanti w800729 w387345
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have w644548 : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have w733988 := hcont F' w801706
  have w783857 : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((w938110 (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => v728589 g (x : X) := by
    simp only [v728589, w772194.w142498]
    exact continuous_finsetSum _ fun i _ => ((w783857 i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact w926297.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.v434556 g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + w772194.w142498 (C.p x) := by
      have := w431931 (C.p x); linarith
    have hd := density (F' x) (v728589 g (x : X)) c (1 + w772194.w142498 (C.p x)) (m + 1) (w190203 x) hc ht
    have w958934 : F x = F' x := congrFun w644548 x
    rw [w958934]
    simp only [w166840.v434556]
    rw [← hp x, ← hd]
    have w354342 : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + v728589 g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + w772194.w142498 (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [w310941.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, w354342]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.v434556 g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.v434556 g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.v434556 g c (m + 1) x from
        funext fun x => by rw [← congrFun w644548 x]]
    simp only [w166840.v434556]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (v728589 g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + w772194.w142498 (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [w772194.w142498]
      fun_prop
    exact (w733988.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.v296260 (fun x => ‖F x‖ₑ ^ 2 * U.v434556 g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + w772194.w142498 a) *
        (U.slice a).v296260 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).v434556 g c m x := by
    rw [w749115 _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.v434556 g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := w096776
  refine ⟨F, ⟨(w938110 F).2 (by rw [w644548]; exact w801706), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨w535796, hx0⟩ := hx
  have := w477029 ⟨x, w535796⟩ (hdom _) (by
    rw [hp]
    simp only [w282760]
    exact sub_eq_zero.mpr hx0)
  simp [F, w535796]
  exact this

end w439130.w705092.v651840
