import P.M98322

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194.v795747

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

private lemma w175947 {m N : ℕ} {x : v506607 m} {χ : v506607 m → v506607 N} (hχ : AnalyticAt ℂ χ x)
    (q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun ξ => MvPolynomial.eval (χ ξ) q) x :=
  (AnalyticOnNhd.eval_mvPolynomial q (χ x) (mem_univ _)).comp hχ

private lemma w404297 {N n m : ℕ} (C : Pair N n) {x : v506607 m} {χ : v506607 m → v506607 N}
    {b : v506607 m → Fin n → v506607 C.R} (hχ : AnalyticAt ℂ χ x) (hb : ∀ j r, AnalyticAt ℂ (fun ξ => b ξ j r) x)
    (a : Fin (n + 1)) (i : Fin C.P) : AnalyticAt ℂ (fun ξ => C.v157218 (χ ξ) (b ξ) a i) x := by
  cases a using Fin.cases with
  | zero => simpa only [Pair.v157218, Fin.cons_zero] using w175947 hχ (C.euler i)
  | succ j =>
    simp only [Pair.v157218, Fin.cons_succ, v279246]
    exact Finset.analyticAt_fun_sum _ fun r _ => (hb j r).mul (w175947 hχ _)

private lemma w642281 {n M k P : ℕ} {x : v506607 n} (l : Fin M → (Fin k → Fin P) → ℂ)
    {y : v506607 n → v506607 M} {B : v506607 n → Fin k → v506607 P} (hy : ∀ i, AnalyticAt ℂ (fun ξ => y ξ i) x)
    (hB : ∀ a i, AnalyticAt ℂ (fun ξ => B ξ a i) x) : AnalyticAt ℂ (fun ξ => v137121 l (y ξ) (B ξ)) x := by
  simp only [v137121, v015178, Matrix.det_apply', Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ =>
    analyticAt_const.mul ((hy i).mul (Finset.analyticAt_fun_sum _ fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hB _ _)))

theorem w528002 : w782238 := by
  intro w903666 w501723 _ w254772 w214339 w266020 w840653 w186936 M n C Z u δ hn hδ hD w285542
  obtain ⟨K, hK⟩ := w214339 (M + 1) n C
  let C' : w109341 (M + 1) n := ⟨C, K, hK⟩
  let y : v506607 n × ℂ → v506607 (M + 1) := Z.v455516 u.num 1
  let c : v506607 n × ℂ → Fin n → v506607 C.R := fun p j => Z.v455516 (u.lift j) 1 p
  let P : v506607 n × ℂ → ℂ := fun p => v137121 u.coeff (y p) (C.v157218 (y p) (c p))
  let w : v506607 n × ℂ → ℝ := fun p =>
    C.w102475 δ (C'.w034933 δ) (y p) (c p) - (1 + δ) * Real.log (‖P p‖ ^ 2)
  obtain ⟨a, ha⟩ := (w266020 (M + 1) n C' δ hn).1
  obtain ⟨B, hB⟩ := u.compare
  have w556666 : ∀ x, C'.w034933 δ x ≤ max a 0 := by
    intro x
    show sInf _ ≤ _
    by_cases hb : BddBelow {a | ∃ ψ, C'.w570344 δ ψ ∧ ψ x = a}
    · exact (csInf_le hb ⟨fun _ => a, ha, rfl⟩).trans (le_max_left _ _)
    · rw [Real.sInf_of_not_bddBelow hb]
      exact le_max_right _ _
  have w462405 : ∀ p ∈ Z.w715738, 0 < w142498 (y p) ∧ 0 < v376252 (C.v157218 (y p) (c p)) ∧ 0 < B ∧ 0 < ‖P p‖ ^ 2 := by
    intro p hp
    have hb := u.basis p hp
    have hY : 0 < w142498 (y p) := w736067 hb.1.1.1
    have hG : 0 < v376252 (C.v157218 (y p) (c p)) := (((w501723 C.P (n + 1)).1 _).2.1).2 hb.2.2
    have hX : 0 < 1 + w142498 p.1 := by
      have : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : w142498 (y p) * v376252 (C.v157218 (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + w142498 p.1)) := (hB p hp _ rfl).1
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
  refine ⟨w, (1 + δ) * Real.log B + max a 0, ?_, ?_⟩
  · intro U t hUt
    obtain ⟨hU, htd, htp⟩ := hUt
    have w630299 : AnalyticOnNhd ℂ t U := ((w903666 n U hU).1 t htd).1
    let χ : v506607 n → v506607 (M + 1) := fun ξ => y (ξ, t ξ)
    let b : v506607 n → Fin n → v506607 C.R := fun ξ => c (ξ, t ξ)
    have hχ : AnalyticOnNhd ℂ χ U := AnalyticOnNhd.pi fun i => w444945 Z htp w630299 u.num 1 i
    have hbj : ∀ j r, AnalyticOnNhd ℂ (fun ξ => b ξ j r) U := fun j r =>
      w444945 Z htp w630299 (u.lift j) 1 r
    have hb : AnalyticOnNhd ℂ b U := AnalyticOnNhd.pi fun j => AnalyticOnNhd.pi fun r => hbj j r
    have w560890 : ∀ ξ ∈ U, ∀ j, fderiv ℂ χ ξ (w984732 j) = v279246 C.field (χ ξ) (b ξ j) :=
      u.w324956 U t ⟨hU, htd, htp⟩
    have hg : AnalyticOnNhd ℂ (fun ξ => P (ξ, t ξ)) U := fun ξ hξ =>
      w642281 u.coeff (fun i => w444945 Z htp w630299 u.num 1 i ξ hξ)
        (w404297 C (hχ ξ hξ) fun j r => hbj j r ξ hξ)
    refine w186936 (M + 1) n C' δ U χ b (fun ξ => P (ξ, t ξ)) (fun ξ => w (ξ, t ξ)) hn hU hχ hb hg ?_
    intro s hs
    have hbs := u.basis _ (htp s hs)
    have hframe : w926074 χ s = Fin.cons (χ s) fun j => v279246 C.field (χ s) (b s j) := by
      simp only [w926074, w560890 s hs]
    refine ⟨?_, hbs.2, fun j => (w560890 s hs j).symm, ?_, rfl, ?_⟩
    · rw [hframe]
      exact ((w254772 (M + 1) n C (χ s) hbs.1.1).2.1 (b s) hbs.2).2.1 hbs.1
    · intro h0
      change P (s, t s) = 0 at h0
      have h2 := (w462405 _ (htp s hs)).2.2.2
      rw [h0, norm_zero] at h2
      norm_num at h2
    · obtain ⟨D, w755036⟩ := hD (s, t s) (htp s hs)
      obtain ⟨v, w573381⟩ := ((w254772 (M + 1) n C (χ s) hbs.1.1).2.2.1 hbs.1).2
      have hUs : U ∈ 𝓝 s := hU.mem_nhds hs
      have hχs : Tendsto χ (𝓝 s) (𝓝[C.w715738] (χ s)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hχ s hs).continuousAt.tendsto,
          Filter.mem_of_superset hUs fun r hr => (u.basis _ (htp r hr)).1.1⟩
      have w000881 : ∀ᶠ r in 𝓝 s, r ∈ U ∧ C.w292626 (χ r) D ∧ C.w538283 (χ r) v :=
        Filter.Eventually.and hUs (((hχ s hs).continuousAt.tendsto.eventually w755036).and (hχs.eventually w573381))
      obtain ⟨O, w483739, hOo, w290170⟩ := _root_.eventually_nhds_iff.1 w000881
      refine ⟨D + v, ?_⟩
      filter_upwards [hOo.mem_nhds w290170] with r hr φ hφ
      obtain ⟨δ', w188731, w472162⟩ := (((w266020 (M + 1) n C' δ hn).2.1 φ hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi δ ∈ 𝓝[>] δ)).exists
      obtain ⟨h, w767044, hh⟩ := w285542 δ' w472162
      have w864562 : ∀ r' ∈ O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}, -(D + v) ≤ φ (χ r') := by
        rintro r' ⟨w086762, w325584⟩
        obtain ⟨w539875, w378662, w012822⟩ := w483739 r' w086762
        have := w840653 (M + 1) n C' δ' φ (χ r') D v (by linarith) w188731
          (u.basis _ (htp r' w539875)).1 w378662 (hh _ (htp r' w539875) w325584) w012822
        linarith
      have w005232 : r ∈ closure (O ∩ {ξ | MvPolynomial.eval ξ h ≠ 0}) :=
        (w946840 w767044).open_subset_closure_inter hOo hr
      have hcont : ContinuousWithinAt (fun ξ => φ (χ ξ)) O r :=
        (hφ.1.1.continuousOn.comp (hχ.continuousOn.mono fun ξ hξ => (w483739 ξ hξ).1)
          fun ξ hξ => (u.basis _ (htp ξ (w483739 ξ hξ).1)).1.1.1) r hr
      have := mem_closure_iff_nhdsWithin_neBot.1 w005232
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_mono _ inter_subset_left))
        (eventually_nhdsWithin_of_forall w864562)
  · intro p hp
    obtain ⟨hY, hG, w633376, hP⟩ := w462405 p hp
    have hX : 0 < 1 + w142498 p.1 := by
      have : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    have hcmp : w142498 (y p) * v376252 (C.v157218 (y p) (c p)) ≤ B * (‖P p‖ ^ 2 * (1 + w142498 p.1)) := (hB p hp _ rfl).1
    have w463900 := Real.log_le_log (mul_pos hY hG) hcmp
    rw [Real.log_mul hY.ne' hG.ne', Real.log_mul w633376.ne' (mul_pos hP hX).ne',
      Real.log_mul hP.ne' hX.ne'] at w463900
    have key := mul_le_mul_of_nonneg_left w463900 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have he := w556666 (y p)
    simp only [w, Pair.w102475]
    push_cast
    linarith

end w439130.w772194.v795747
