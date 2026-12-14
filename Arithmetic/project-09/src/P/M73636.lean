import P.M61363
import P.M03537
import P.M66511
import P.M43691
import P.M51099

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

private lemma w103414 (hG : w915377) {N : ℕ} {y : v506607 N} (hy : y ≠ 0) (V : v506607 N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : w189011 (c • y) (c • V + a • y) = w189011 y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma w612437 {N : ℕ} (v : v506607 N) (i : Fin N) : ‖v i‖ ^ 2 ≤ w142498 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma w070568 {N : ℕ} {v : v506607 N} {b : ℝ} (h : w142498 v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((w612437 v i).trans h))

private lemma w124187 {N : ℕ} (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp [w142498, Finset.mul_sum, mul_pow]

private lemma w086785 {N : ℕ} : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498; fun_prop

private lemma w380994 {N : ℕ} : w142498 (0 : v506607 N) = 0 := by simp [w142498]

private lemma w584023 {N : ℕ} {v : v506607 N} (w573381 : v ≠ 0) : 0 < w142498 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact w573381 (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (w612437 v i)

private lemma w227026 {N : ℕ} {y V : v506607 N} (hy : y ≠ 0) {w660904 w117315 : ℕ → v506607 N}
    (h1 : Tendsto w660904 atTop (𝓝 y)) (h2 : Tendsto w117315 atTop (𝓝 V)) :
    Tendsto (fun k => w189011 (w660904 k) (w117315 k)) atTop (𝓝 (w189011 y V)) := by
  have w713276 : w142498 y ^ 2 ≠ 0 := (pow_pos (w584023 hy) 2).ne'
  have hn : Continuous (w142498 : v506607 N → ℝ) := w086785
  have w303175 : Continuous (fun p : v506607 N × v506607 N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : v506607 N × v506607 N => w142498 p.1 * w142498 p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp w303175).pow 2)
  have hden : Continuous (fun p : v506607 N × v506607 N => w142498 p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : v506607 N × v506607 N => w189011 p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt w713276
  have h3 : Tendsto (fun k => (w660904 k, w117315 k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma w995622 {N : ℕ} (hG : w915377) {y V : v506607 N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : w189011 y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := w103414 hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [w189011, dotProduct, w142498]

private lemma w638350 : ∃ w481399 : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (w481399 m) ((m : ℝ) + 1) → z ∈ ball (w481399 m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem w871965 : w174428 := by
  intro hL hH hG w147088 N S hS w194282
  obtain ⟨hS0, hSc, w729437⟩ := hS
  by_contra hcon
  push Not at hcon
  have w631707 : ∀ k : ℕ, ∃ g : ℂ → v506607 N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ w189011 (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), w189011 (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, w356625, w755456⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact w871986.w252244 hS0 hX w356625 (by positivity) w755456.le
  choose g hgd w044020 hg0 w721946 using w631707
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ w044020 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ w142498 (exp (h z) • g k z) ∧
        w142498 (exp (h z) • g k z) ≤ N := by
    intro m k w062960
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ w062960
    exact w696982.w336205 hL hG w147088 hS0 (by positivity) this (by norm_num)
      (hgd k) (w044020 k) (w721946 k)
  choose! h w061861 w767044 w513270 using hlift
  set G : ℕ → ℕ → ℂ → v506607 N := fun m k z => exp (h m k z) • g k z with w281082
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with w712321
  have w274074 : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [w281082, w712321, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have w779249 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k w062960
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ w062960.le))
    exact (w061861 m k w062960).cexp.smul ((hgd k).mono hsub)
  have w707638 : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k w062960 z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ w062960.le))
    exact w729437 _ (w044020 k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have w572745 : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k w062960
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((w061861 (m + 1) k w062960).mono hsub).sub (w061861 m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with w948971
  have w587115 : 0 ≤ Real.log N := Real.log_nonneg hN
  have w921895 : ∀ m, 0 < A m := fun m => by simp only [w948971]; positivity
  have w350014 : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k w062960 z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := w513270 m k (by omega) z hz
    obtain ⟨w079641, w780697⟩ := w513270 (m + 1) k w062960 z hz'
    change _ ≤ w142498 (G m k z) at l1
    change w142498 (G m k z) ≤ _ at u1
    change _ ≤ w142498 (G (m + 1) k z) at w079641
    change w142498 (G (m + 1) k z) ≤ _ at w780697
    set x := (ψ m k z).re
    have hrel : w142498 (G (m + 1) k z) = Real.exp (2 * x) * w142498 (G m k z) := by
      rw [w274074, w124187, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := w142498 (G m k z)
    have w128625 : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log w128625).symm
    push_cast at w079641
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ w780697
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ w079641
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [w948971]; constructor <;> nlinarith
  obtain ⟨w481399, hdisj⟩ := w638350
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (w481399 m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (w481399 m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (w481399 m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (w481399 m) ((m : ℝ) + 1) with w960449
  have w976298 : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have w467443 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + w481399 m ∈ ball (w481399 m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (w481399 m) ((m : ℝ) + 1), z - w481399 m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → v506607 N := fun k z => G (idx z) k (z - w481399 (idx z)) with w736681
  have w918774 : ∀ m k, ∀ z ∈ ball (w481399 m) ((m : ℝ) + 1), H k z = G m k (z - w481399 m) := by
    intro m k z hz; simp only [w736681, hidx m z hz]
  have w063027 : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (w481399 m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - w481399 m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (w481399 m)) / 2, by linarith, dist y (w481399 m) + ((m : ℝ) + 1 - dist y (w481399 m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (w481399 m), mem_ball.1 hz]
  have w830699 : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (w481399 m) ((m : ℝ) + 1)) := by
    intro m k w062960
    refine DifferentiableOn.congr ?_ (fun z hz => w918774 m k z hz)
    exact (w779249 m k w062960).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨w949582, σ1, hσ1, w184958, w226872⟩ := v929928.w686213 hH w976298 H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := w063027 y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(w830699 m k hk).mono hsub, fun z hz => ?_⟩
    rw [w918774 m k z (hsub hz)]
    exact w070568 (w513270 m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - w481399 (idx z)) with w954164
  have w153289 : ∀ m k, ∀ z ∈ ball (w481399 m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - w481399 m) := by
    intro m k z hz; simp only [w954164, hidx m z hz]
  obtain ⟨w032059, σ2, hσ2, w706279, w120584⟩ := v929928.w670409 hH w976298 Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := w063027 y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := w572745 m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => w153289 m k z (hsub hz)), fun z hz => ?_⟩
    rw [w153289 m k z (hsub hz)]
    set w := z - w481399 m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (w350014 m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (w921895 m) hdm hmaps hR hw
    have w783849 : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have w588651 : (ψ m (σ1 k) 0).im = 0 := by
        simp only [w712321, Complex.sub_im, w767044 (m + 1) (σ1 k) hk, w767044 m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), w588651]
      simpa using w350014 m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have w106705 := w921895 m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with w978826
  have hσ : StrictMono σ := hσ1.comp hσ2
  have w524660 : TendstoLocallyUniformlyOn (fun k => H (σ k)) w949582 atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, w000881⟩ := w226872 u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually w000881⟩
  set L : ℕ → ℂ → v506607 N := fun m z => w949582 (z + w481399 m) with w842274
  set Φ : ℕ → ℂ → ℂ := fun m z => w032059 (z + w481399 m) with w149044
  have w310563 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := w524660.tendsto_at (mem_iUnion.2 ⟨m, w467443 m z hz⟩)
    refine this.congr fun k => ?_
    rw [w918774 m _ _ (w467443 m z hz), add_sub_cancel_right]
  have w782235 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := w120584.tendsto_at (mem_iUnion.2 ⟨m, w467443 m z hz⟩)
    refine this.congr fun k => ?_
    rw [w153289 m _ _ (w467443 m z hz), add_sub_cancel_right]
  have w546845 : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    w184958.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, w467443 m z hz⟩)
  have w469143 : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    w706279.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, w467443 m z hz⟩)
  have w452776 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (w086785.tendsto _).comp (w310563 m z hz)
    have w112245 : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ w142498 (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (w513270 m (σ k) hk z hz).1)
    rw [h0, w380994] at w112245
    exact absurd w112245 (not_le.2 (Real.exp_pos _))
  have w147088 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (w310563 m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (w707638 m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (w452776 m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (w310563 (m + 1) z hz') ?_
    simp only [w274074]
    exact ((Complex.continuous_exp.tendsto _).comp (w782235 m z hz)).smul (w310563 m z hz)
  obtain ⟨f, hfd, w296595, c, a, hc, w029106, hfd0⟩ :=
    w266607.w426394 (fun y hy c hc => w729437 y hy c hc) L Φ w546845 w147088 w469143 hrel
  have w572752 : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have w565345 := w452776 0 0 w572752
  have w749497 : w189011 (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (w481399 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (w481399 m) ((m : ℝ) + 1)) 0
    have hderiv := ((w524660.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => w830699 0 (σ k) hk) isOpen_ball).tendsto_at (w467443 0 0 w572752)
    have w718289 : deriv (L 0) 0 = deriv w949582 (0 + w481399 0) := by
      simp only [w842274]; exact deriv_comp_add_const _ _ _
    rw [w718289]
    refine tendsto_nhds_unique (w227026 w565345 (w310563 0 0 w572752) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have w000881 : H (σ k) =ᶠ[𝓝 (0 + w481399 0)] fun z => G 0 (σ k) (z - w481399 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (w467443 0 0 w572752)) fun z hz => w918774 0 _ z hz
    simp only [Function.comp_apply]
    rw [w000881.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have w557061 : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (w061861 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds w572752)
    have w716476 : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      w557061.hasDerivAt.cexp.smul w716476.hasDerivAt
    simp only [w281082]
    rw [hD.deriv, w103414 hG (fun h0 => hS0 (h0 ▸ w044020 (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have w981615 : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ w296595 0)
  have w484628 : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => w194282 f hfd w296595 z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have w579418 := w995622 hG w981615 w484628
  rw [w029106, hfd0, w103414 hG w565345 _ hc, w749497] at w579418
  exact one_ne_zero w579418

end w439130.w772194
