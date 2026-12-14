import P.M61363

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194

private lemma w946840 {n : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ≠ 0) :
    Dense {ξ : v506607 n | MvPolynomial.eval ξ h ≠ 0} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨z, hz⟩
  by_contra hempty
  have w579418 : (fun ξ : v506607 n => MvPolynomial.eval ξ h) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hO.mem_nhds hz] with ξ hξ
    by_contra w713276
    exact hempty ⟨ξ, hξ, w713276⟩
  have w264725 := (AnalyticOnNhd.eval_mvPolynomial h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) w579418
  exact hh (MvPolynomial.funext fun ξ => by simpa using w264725 (mem_univ ξ))

private lemma w736067 {k : ℕ} {y : v506607 k} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩

private lemma w678983 {n : ℕ} {U : Set (v506607 n)} {t : v506607 n → ℂ} (ht : AnalyticOnNhd ℂ t U)
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) : AnalyticOnNhd ℂ (fun ξ => w021680 S (ξ, t ξ)) U := by
  intro ξ hξ
  simp only [w021680, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((AnalyticOnNhd.eval_mvPolynomial _) ξ (mem_univ ξ)).mul ((ht ξ hξ).pow k)

private lemma w444945 {n : ℕ} (Z : v748001 n) {U : Set (v506607 n)} {t : v506607 n → ℂ}
    (w512847 : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.w715738) (ht : AnalyticOnNhd ℂ t U) {ι : Type}
    (S : ι → Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) (i : ι) :
    AnalyticOnNhd ℂ (fun ξ => Z.v455516 S e (ξ, t ξ) i) U := fun ξ hξ =>
  (w678983 ht (S i) ξ hξ).div
    (((AnalyticOnNhd.eval_mvPolynomial Z.w739387) ξ (mem_univ ξ)).pow e) (pow_ne_zero _ (w512847 ξ hξ).2)

private lemma w642281 {n M k : ℕ} {x : v506607 n} (l : Fin M → (Fin k → Fin M) → ℂ)
    {y : v506607 n → v506607 M} {B : v506607 n → Fin k → v506607 M} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => v137121 l (y ξ) (B ξ)) x := by
  simp only [v137121, v015178, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem w528002 : w782238 := by
  intro w903666 w501723 _ w214339 w266020 w840653 w186936 M n C Z u δ hn hδ hD w285542
  obtain ⟨K, hK⟩ := w214339 (M + 1) n C
  let C' : w109341 (M + 1) n := ⟨C, K, hK⟩
  let frame : v506607 n × ℂ → Fin (n + 1) → v506607 (M + 1) := fun p a => Z.v455516 (u.num a) u.e p
  let P : v506607 n × ℂ → ℂ := fun p => v137121 u.coeff (u.v779970 p) (frame p)
  let w : v506607 n × ℂ → ℝ := fun p =>
    w102475 δ (C'.w034933 δ) (u.v779970 p) (frame p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨c, hc⟩ := (w266020 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have w556666 : ∀ y, C'.w034933 δ y ≤ max c 0 := by
    intro y
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.w570344 δ ψ ∧ ψ y = a}
    · exact (csInf_le hb ⟨fun _ => c, hc, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have w462405 : ∀ p ∈ Z.w715738, 0 < w142498 (u.v779970 p) ∧ 0 < v376252 (frame p) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hfr := u.frame p hp
    have hY : 0 < w142498 (u.v779970 p) := w736067 hfr.1.1
    have hG : 0 < v376252 (frame p) := (((w501723 (M + 1) (n + 1)).1 (frame p)).2.1).2 hfr.2.2
    have hX : 0 < 1 + w142498 p.1 := by
      have : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : w142498 (u.v779970 p) * v376252 (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + w142498 p.1)) := (hB p hp).1
    have w728137 := lt_of_lt_of_le (mul_pos hY hG) hcmp
    have hQ : 0 ≤ ‖P p‖ ^ 2 * (1 + w142498 p.1) := by positivity
    have w633376 : 0 < B := by
      by_contra w109975
      rw [not_lt] at w109975
      nlinarith [mul_le_mul_of_nonneg_right w109975 hQ]
    refine ⟨hY, hG, w633376, ?_⟩
    by_contra hP
    have h0 : ‖P p‖ ^ 2 = 0 := le_antisymm (not_lt.1 hP) (by positivity)
    rw [h0, zero_mul, mul_zero] at w728137
    exact lt_irrefl _ w728137
  refine ⟨w, (1 + δ) * Real.log B + max c 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have w630299 : AnalyticOnNhd ℂ t U := ((w903666 n U hU).1 t htd).1
    have hfi : ∀ a i, AnalyticOnNhd ℂ (fun ξ => Z.v455516 (u.num a) u.e (ξ, t ξ) i) U :=
      fun a i => w444945 Z htp w630299 (u.num a) u.e i
    let χ : v506607 n → v506607 (M + 1) := fun ξ => u.v779970 (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => hfi 0 i
    have w560890 : ∀ ξ ∈ U, w926074 χ ξ = frame (ξ, t ξ) := u.w324956 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      w642281 u.coeff (fun i => hfi 0 i ξ hξ) (fun a i => hfi a i ξ hξ)
    refine w186936 (M + 1) n C' δ U χ (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hg ?_
    intro s hs
    refine ⟨by rw [w560890 s hs]; exact u.frame _ (htp s hs), ?_, by simp only [w]; rw [w560890 s hs], ?_⟩
    · intro h0
      have := (w462405 _ (htp s hs)).2.2.2
      simp only [h0, norm_zero] at this
      norm_num at this
    · obtain ⟨D, w755036⟩ := hD (s, t s) (htp s hs)
      obtain ⟨W, w285079, w909655, w217322⟩ := _root_.eventually_nhds_iff.1 w755036
      refine ⟨D, ?_⟩
      have hSo : IsOpen (U ∩ χ ⁻¹' W) := hχ.continuousOn.isOpen_inter_preimage hU w909655
      filter_upwards [hSo.mem_nhds ⟨hs, w217322⟩] with r hr φ hφ
      obtain ⟨δ', w188731, w472162⟩ := (((w266020 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, w767044, hh⟩ := w285542 δ' w472162
      have w864562 : ∀ r' ∈ (U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -D ≤ φ (χ r') := by
        rintro r' ⟨⟨w539875, w680869⟩, w325584⟩
        exact w840653 (M + 1) n C' δ' φ (χ r') D (by linarith) w188731
          (u.frame _ (htp r' w539875)).1 (w285079 _ w680869) (hh _ (htp r' w539875) w325584)
      have w005232 : r ∈ closure ((U ∩ χ ⁻¹' W) ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (w946840 w767044).open_subset_closure_inter hSo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) (U ∩ χ ⁻¹' W) r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono inter_subset_left)
          fun ξ hξ => (u.frame _ (htp ξ hξ.1)).1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 w005232
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall w864562)
  · intro p hp
    obtain ⟨hY, hG, w633376, hP⟩ := w462405 p hp
    have hX : 0 < 1 + w142498 p.1 := by
      have : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : w142498 (u.v779970 p) * v376252 (frame p) ≤ B * (‖P p‖ ^ 2 * (1 + w142498 p.1)) := (hB p hp).1
    have w463900 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul w633376.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at w463900
    have key := mul_le_mul_of_nonneg_left w463900 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := w556666 (u.v779970 p)
    simp only [w, w102475]
    push_cast
    linarith

end w439130.w772194
