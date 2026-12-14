import P.M61363
import P.M46793
import P.M97394
import P.M12396
import P.M04960
import P.M21324

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

variable {n : ℕ}

private lemma w217549 (hL : w566298) {f : v506607 n → ℝ} {z : v506607 n} (m : ℝ)
    (hf : ContDiffAt ℝ 2 f z) (u : v506607 n) : w292380 (fun x => m * f x) z u = m * w292380 f z u := by
  have h := hL.2.2.1 (v506607 n) (fun t => m * t) f z u hf (by fun_prop)
  have h1 : deriv (fun t : ℝ => m * t) = fun _ => m := by
    funext t; simp
  rw [h1] at h
  rw [show (fun x => m * f x) = (fun t => m * t) ∘ f from rfl, h]
  simp

private lemma w621936 {Ω Ω' : Set (v506607 n)} {w : v506607 n → ℝ} {m : ℝ} (hw : w735272 Ω w)
    (w976298 : Ω' ⊆ Ω) (hm : 0 ≤ m) : w735272 Ω' (fun z => m * w z) := by
  obtain ⟨⟨w344676, hlb⟩, w850081⟩ := hw
  refine ⟨⟨fun x hx => ?_, fun y hy => ?_⟩, fun y v w573381 => ?_⟩
  · exact (continuous_const_mul m).continuousAt.comp_upperSemicontinuousWithinAt
      ((w344676 x (w976298 hx)).mono w976298) (fun a b hab => mul_le_mul_of_nonneg_left hab hm)
  · obtain ⟨b, hb⟩ := hlb y (w976298 hy)
    exact ⟨m * b, hb.mono fun z hz => mul_le_mul_of_nonneg_left hz hm⟩
  · have h := w850081 y v (fun ζ hζ => w976298 (w573381 ζ hζ))
    have h2 : Real.circleAverage (fun ζ => m * w (y + ζ • v)) 0 1 =
        m * Real.circleAverage (fun ζ => w (y + ζ • v)) 0 1 :=
      Real.circleAverage_smul (a := m) (f := fun ζ => w (y + ζ • v))
    rw [h2]
    exact mul_le_mul_of_nonneg_left h hm

private lemma w034431 {N : ℕ} {f : v506607 n → ENNReal} {B : Set (v506607 n)}
    {p : Fin N → v506607 n} {t : ℝ} {M : ENNReal} (hp : B ⊆ ⋃ j, ball (p j) t)
    (hloc : ∀ j, (B ∩ ball (p j) t).Nonempty → ∫⁻ z in B ∩ ball (p j) t, f z ≤ M) :
    ∫⁻ z in B, f z ≤ N * M := by
  calc ∫⁻ z in B, f z ≤ ∫⁻ z in ⋃ j, B ∩ ball (p j) t, f z := lintegral_mono_set fun z hz => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hp hz)
          exact mem_iUnion.2 ⟨j, hz, hj⟩
    _ ≤ ∑' j, ∫⁻ z in B ∩ ball (p j) t, f z := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ z in B ∩ ball (p j) t, f z := tsum_fintype _
    _ ≤ ∑ _j : Fin N, M := Finset.sum_le_sum fun j _ => by
          by_cases w713276 : (B ∩ ball (p j) t).Nonempty
          · exact hloc j w713276
          · rw [not_nonempty_iff_eq_empty.1 w713276, Measure.restrict_empty, lintegral_zero_measure]
            exact zero_le
    _ = N * M := by simp

private lemma w382982 (hH : w316825) {χ : v506607 n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1) (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2))
    (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K) {U : Set (v506607 n)} {y : v506607 n} {H : v506607 n → ℂ}
    {W V : v506607 n → ℝ} {s R C : ℝ} (hs : 0 < s) (hR : 4 ≤ R) (w899938 : 1 ≤ δ * R) (hC : 0 ≤ C)
    (hU : closedBall y (R * s / 2) ⊆ U) (w830699 : DifferentiableOn ℂ H (ball y (R * s)))
    (w473348 : ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)))
    (w832961 : ∀ z ∈ ball y ((R - 1) * s), δ * R * s ≤ ‖z - y‖ → ‖H z‖ ^ 2 * Real.exp (-V z) ≤ C)
    (hWV : ∀ z ∈ ball y (R * s), W z ≤ V z) :
    ∃ g : v506607 n → ℂ, w553128 U g ∧ tsupport g ⊆ closedBall y (R * s / 2) ∧
      v296260 U (fun z => w142498 fun j => w117638 g z (w984732 j)) W ≤
        ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2) *
          ∫⁻ z in ball y (R * s), ENNReal.ofReal (Real.exp (V z - W z)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ v296260 U (fun z => ‖g z‖ ^ 2) W := by
  have w406622 : 0 < R * s := by positivity
  have w627908 : AnalyticOnNhd ℂ H (ball y (R * s)) := ((hH n _ isOpen_ball).1 H w830699).1
  obtain ⟨w783857, w235439, w448556, w566702, hgd⟩ := w617419.w036425 hχ h1 hsupp hK w406622 w627908
  refine ⟨fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z, ⟨w783857, w235439, w448556.trans hU⟩, w448556, ?_, ?_⟩
  · have w307765 : 0 ≤ n * K ^ 2 * C / (R * s) ^ 2 := by positivity
    have w167635 : ∀ z, ENNReal.ofReal ((w142498 fun j => w117638 (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z
        (w984732 j)) * Real.exp (-W z)) ≤ (ball y (R * s)).indicator
          (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z := by
      intro z
      have hnb := hgd z
      split_ifs at hnb with w629422
      · have hzb : z ∈ ball y (R * s) := by
          rw [mem_ball, dist_eq_norm]; linarith [w629422.2]
        rw [indicator_of_mem hzb]
        apply ENNReal.ofReal_le_ofReal
        have w216154 : z ∈ ball y ((R - 1) * s) := by
          rw [mem_ball, dist_eq_norm]
          linarith [w629422.2, mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]
        have w119855 := w832961 z w216154 (by rw [mul_assoc]; exact w629422.1)
        have hsplit : Real.exp (-W z) = Real.exp (-V z) * Real.exp (V z - W z) := by
          rw [← Real.exp_add]; ring_nf
        calc (w142498 fun j => w117638 (fun z => (χ ((R * s)⁻¹ • (z - y)) : ℂ) * H z) z (w984732 j)) *
              Real.exp (-W z) ≤ (n * K ^ 2 / (R * s) ^ 2 * ‖H z‖ ^ 2) * Real.exp (-W z) :=
              mul_le_mul_of_nonneg_right hnb (Real.exp_pos _).le
          _ = n * K ^ 2 / (R * s) ^ 2 * (‖H z‖ ^ 2 * Real.exp (-V z)) * Real.exp (V z - W z) := by
              rw [hsplit]; ring
          _ ≤ n * K ^ 2 / (R * s) ^ 2 * C * Real.exp (V z - W z) := by gcongr
          _ = n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z) := by ring
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hnb (Real.exp_pos _).le)]
        exact zero_le
    simp only [v296260]
    calc _ ≤ ∫⁻ z in U, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          lintegral_mono fun z => w167635 z
      _ ≤ ∫⁻ z, (ball y (R * s)).indicator
            (fun z => ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z))) z :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in ball y (R * s), ENNReal.ofReal (n * K ^ 2 * C / (R * s) ^ 2 * Real.exp (V z - W z)) :=
          lintegral_indicator measurableSet_ball _
      _ = _ := by
          simp_rw [ENNReal.ofReal_mul w307765]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · simp only [v296260]
    have hsub : ball y s ⊆ U := fun x hx => hU (ball_subset_closedBall
      (ball_subset_ball (by linarith [mul_pos (by linarith : (0 : ℝ) < R / 2 - 1) hs]) hx))
    refine w473348.trans ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (lintegral_mono_set hsub))
    apply ENNReal.ofReal_le_ofReal
    have hzs : dist z y < s := hz
    have w922698 : z ∈ ball y (δ * (R * s)) := by
      rw [mem_ball]
      calc dist z y < s := hzs
        _ ≤ δ * R * s := le_mul_of_one_le_left hs.le w899938
        _ = δ * (R * s) := by ring
    have w484762 : z ∈ ball y (R * s) := by
      rw [mem_ball]; linarith [mul_pos (by linarith : (0 : ℝ) < R - 1) hs]
    rw [w566702 z w922698]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hWV z w484762))) (sq_nonneg _)

private lemma w052587 {w189078 Q N C₂ τ R σ s m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hms : m * s ^ 2 = σ ^ 2) (w036682 : w189078 * Q * N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2) :
    w189078 * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) < τ * m * s ^ (2 * n) := by
  have e1 : w189078 * (Q / (R * s) ^ 2 * (N * ((2 * s) ^ (2 * n) * C₂))) =
      (w189078 * Q * N * 4 ^ n * C₂) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [mul_pow 2 s, pow_mul (2 : ℝ) 2 n]
    field_simp
    ring
  have e2 : τ * m * s ^ (2 * n) = (τ * R ^ 2 * σ ^ 2) * (s ^ (2 * n) / (R ^ 2 * s ^ 2)) := by
    rw [← hms]
    field_simp
  rw [e1, e2]
  exact mul_lt_mul_of_pos_right w036682 (by positivity)

private lemma w253431 (hn : 0 < n) {Y β σ c' D δ : ℝ} (hY : 0 ≤ Y) (hβ : 0 < β) (hσ : 0 < σ)
    (hc' : 0 < c') (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ R τ : ℝ, 4 ≤ R ∧ 1 ≤ δ * R ∧ 0 < τ ∧ τ ≤ 1 ∧ τ * (R * σ) ^ 2 ≤ 4 ∧
      D * τ * (R * σ) ^ (2 * n) ≤ c' ∧
      Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) < τ * R ^ 2 * σ ^ 2 := by
  obtain ⟨E, w730890⟩ : ∃ E : ℝ, E = min 1 (min (4 / σ ^ 2) (c' / (D * σ ^ (2 * n)))) := ⟨_, rfl⟩
  have w076856 : 0 < E := by
    rw [w730890]; exact lt_min one_pos (lt_min (by positivity) (by positivity))
  obtain ⟨A, w948971⟩ : ∃ A : ℝ, A = Y * 5 ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨R, hRA, w691849⟩ : ∃ R : ℝ, A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 ∧
      max 4 (1 / δ) ≤ R := by
    have hlim : Tendsto (fun R : ℝ => A * R ^ (4 * n) * Real.exp (-β * R ^ 2)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * n : ℕ) : ℝ) β hβ
      have h2 : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h3 := (h1.comp h2).const_mul A
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards with R
      show A * ((R ^ 2) ^ ((2 * n : ℕ) : ℝ) * Real.exp (-β * R ^ 2)) = _
      rw [Real.rpow_natCast]
      ring
    exact ((hlim.eventually (gt_mem_nhds (by positivity))).and (eventually_ge_atTop _)).exists
  have w840424 : 4 ≤ R := (le_max_left _ _).trans w691849
  have w221876 : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have w899938 : 1 ≤ δ * R := by
    have h : 1 / δ ≤ R := (le_max_right _ _).trans w691849
    rw [div_le_iff₀ hδ] at h
    linarith
  have w296263 : 0 < R * σ := mul_pos w221876 hσ
  refine ⟨R, min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))), w840424, w899938,
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ 4 / (R * σ) ^ 2)
      (sq_nonneg (R * σ))
    rwa [div_mul_cancel₀ _ (by positivity)] at h
  · have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) :
      min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) ≤ c' / (D * (R * σ) ^ (2 * n)))
      (by positivity : (0 : ℝ) ≤ D * (R * σ) ^ (2 * n))
    rw [mul_div_cancel₀ _ (by positivity)] at h
    linarith
  · set τ := min 1 (min (4 / (R * σ) ^ 2) (c' / (D * (R * σ) ^ (2 * n)))) with w357142
    have w272645 : 1 ≤ R ^ (2 * n) := one_le_pow₀ hR1
    have w043364 : R ^ 2 ≤ R ^ (2 * n) := pow_le_pow_right₀ hR1 (by omega)
    have w355395 : E ≤ τ * R ^ (2 * n) := by
      rw [w730890, w357142, min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
      refine min_le_min (by linarith) (min_le_min ?_ (le_of_eq ?_))
      · rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 4 / σ ^ 2 * (R ^ 2 * σ ^ 2) = 4 * R ^ 2 := by field_simp
        rw [this]
        linarith
      · rw [mul_pow]
        field_simp
    have he0 := (Real.exp_pos (-β * R ^ 2)).le
    have w443466 : (2 * (2 * R) + 3) ^ (2 * n) ≤ 5 ^ (2 * n) * R ^ (2 * n) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have w613879 : Y * (2 * (2 * R) + 3) ^ (2 * n) * Real.exp (-β * R ^ 2) ≤
        A * R ^ (2 * n) * Real.exp (-β * R ^ 2) := by
      rw [w948971]
      have := mul_le_mul_of_nonneg_left w443466 hY
      nlinarith
    have h4 : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) < τ * σ ^ 2 * R ^ (2 * n) := by
      have e : A * R ^ (2 * n) * Real.exp (-β * R ^ 2) * R ^ (2 * n) =
          A * R ^ (4 * n) * Real.exp (-β * R ^ 2) := by ring
      rw [e]
      calc A * R ^ (4 * n) * Real.exp (-β * R ^ 2) < E * σ ^ 2 := hRA
        _ ≤ τ * R ^ (2 * n) * σ ^ 2 := mul_le_mul_of_nonneg_right w355395 (sq_nonneg σ)
        _ = τ * σ ^ 2 * R ^ (2 * n) := by ring
    have h5 := lt_of_mul_lt_mul_right h4 (by positivity)
    have w551961 : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
    have w911673 : τ * σ ^ 2 ≤ τ * R ^ 2 * σ ^ 2 := by
      have : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ τ * σ ^ 2)
      nlinarith
    linarith

set_option maxHeartbeats 800000 in
theorem w347442 : w682554 := by
  intro hL hH hP w898539 w868476 w257914 w282145 w653040 w483739 w634891 n y₀ r b c w hn hr hc hw hb hd
  have w905566 : w735272 (ball y₀ r) w := w238970.w957922 hP isOpen_ball hw hc hd
  obtain ⟨⟨ρ, hρ⟩, w821918⟩ := w898539 n
  have w815926 := w821918 (ball y₀ r) w ρ isOpen_ball w905566 hρ
  obtain ⟨Λ₀, hG⟩ := w282145 n y₀ r b w ρ hr w905566 hb hρ
  generalize w281082 : {y ∈ ball y₀ (r / 2) | ∀ s ∈ Ioo 0 (r / 100), w314126 ρ s w y ≤ w y + Λ₀ * s ^ 2 ∧
    ∀ z ∈ ball y (10 * s), w665217 (w314126 ρ s w) z ≤ Λ₀} = G at hG
  have w723505 : ∀ a ∈ G, a ∈ ball y₀ (r / 2) ∧ ∀ s ∈ Ioo 0 (r / 100),
      w314126 ρ s w a ≤ w a + Λ₀ * s ^ 2 ∧ ∀ z ∈ ball a (10 * s), w665217 (w314126 ρ s w) z ≤ Λ₀ := by
    intro a ha
    rw [← w281082] at ha
    exact ha
  obtain ⟨Λ, w629838⟩ : ∃ Λ : ℝ, Λ = max Λ₀ 1 := ⟨_, rfl⟩
  have w453616 : 1 ≤ Λ := w629838 ▸ le_max_right _ _
  have w833291 : Λ₀ ≤ Λ := w629838 ▸ le_max_left _ _
  have w437587 : 0 < Λ := by linarith
  obtain ⟨l, w004168⟩ : ∃ l : ℝ, l = c / Λ ^ (n - 1) := ⟨_, rfl⟩
  have w308160 : 0 < l := by rw [w004168]; positivity
  have w828552 : ∀ s > (0 : ℝ), ∀ z, closedBall z s ⊆ ball y₀ r → w665217 (w314126 ρ s w) z ≤ Λ →
      ContDiffAt ℝ ∞ (w314126 ρ s w) z ∧ w z ≤ w314126 ρ s w z ∧
      ∀ u, l * w142498 u ≤ w292380 (w314126 ρ s w) z u ∧ w292380 (w314126 ρ s w) z u ≤ Λ * w142498 u := by
    intro s hs z hz w592256
    obtain ⟨hcd, hle, -⟩ := w815926.2 s hs z hz
    have w557112 := w868476 n (ball y₀ r) w ρ c isOpen_ball hw hd hρ s hs z hz
    obtain ⟨h1, h2⟩ := w257914 n _ z c hc (hcd.of_le (by simp)) w557112
    refine ⟨hcd, hle, fun u => ⟨w004168 ▸ h2 Λ w592256 u, (h1 u).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right w592256 (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨κ, hκ, C₂, hE⟩ := w653040 n
  obtain ⟨σ, w978826⟩ : ∃ σ : ℝ, σ = min 1 (κ / (Λ * (1 + 64 * n))) := ⟨_, rfl⟩
  have w732630 : 0 < σ := by rw [w978826]; exact lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := w978826 ▸ min_le_left _ _
  have w722074 : Λ * σ ^ 2 * (1 + 64 * n) ≤ κ := by
    have h1 : σ ^ 2 ≤ σ := by nlinarith
    have h3 : 0 < Λ * (1 + 64 * n) := by positivity
    have h2 : σ ≤ κ / (Λ * (1 + 64 * n)) := w978826 ▸ min_le_right _ _
    rw [le_div_iff₀ h3] at h2
    calc Λ * σ ^ 2 * (1 + 64 * n) = σ ^ 2 * (Λ * (1 + 64 * n)) := by ring
      _ ≤ σ * (Λ * (1 + 64 * n)) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ κ := h2
  obtain ⟨C₁, hC₁⟩ := w483739 n (σ ^ 2 * l) (σ ^ 2 * Λ) hn (by positivity)
  obtain ⟨χ, δ, hδ, w343199, hχ, -, h1, hsupp, hK⟩ := w617419.w358572 n
  obtain ⟨c', hc', w586251⟩ := w634891 n G hG
  intro w189078
  have hβ : 0 < σ ^ 2 * l * δ ^ 2 / 8 := by positivity
  obtain ⟨R, τ, w840424, w899938, w551961, hτ1, w682388, w242877, w036682⟩ := w253431 hn
    (Y := w189078 * (n * w343199 ^ 2 * max C₁ 0) * 4 ^ n * C₂) (D := w189078 + 1) (by positivity) hβ w732630 hc'
    (by have := w189078.2; linarith) hδ
  have w221876 : 0 < R := by linarith
  obtain ⟨N, hN, hcov⟩ := w899319.w575774 n (2 * R) (by linarith)
  refine ⟨τ, ⟨w551961, hτ1⟩, ?_⟩
  have w387345 : Tendsto (fun m : ℕ => σ / √(m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hRs : Tendsto (fun m : ℕ => R * (σ / √(m : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using w387345.const_mul R
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have h : (0 : ℝ) < m := by exact_mod_cast hm
      exact mul_pos w221876 (div_pos w732630 (Real.sqrt_pos.2 h))
  have hθ : 0 < min (r / 100) (r / (2 * (R + 11))) := lt_min (by positivity) (by positivity)
  filter_upwards [hRs.eventually (w586251 (1 / (2 * R)) (by positivity)), w387345.eventually (gt_mem_nhds hθ),
    eventually_ge_atTop 1] with m w022361 w743125 hm1
  generalize w039754 : σ / √(m : ℝ) = s at w022361 w743125
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs0 : 0 < s := w039754 ▸ div_pos w732630 (Real.sqrt_pos.2 hm0)
  have hms : (m : ℝ) * s ^ 2 = σ ^ 2 := by
    rw [← w039754, div_pow, Real.sq_sqrt hm0.le]
    field_simp
  have w245923 : s < r / 100 := w743125.trans_le (min_le_left _ _)
  have w048101 : (R + 11) * s < r / 2 := by
    have h : s < r / (2 * (R + 11)) := w743125.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have w406622 : 0 < R * s := mul_pos w221876 hs0
  have w516510 : 11 * s < r / 2 := by linarith
  obtain ⟨k, y, hk, w986095, hdisj, w692779⟩ := w022361
  have w117673 : 1 / (2 * R) * (R * s) = s / 2 := by field_simp
  have w005232 : ∀ z, dist z y₀ + s < r → closedBall z s ⊆ ball y₀ r := by
    intro z hz x hx
    rw [mem_ball]
    rw [mem_closedBall] at hx
    linarith [dist_triangle x z y₀]
  have w752278 : ∀ a ∈ G, ∀ z, dist z a < 10 * s → closedBall z s ⊆ ball y₀ r ∧
      w665217 (w314126 ρ s w) z ≤ Λ := by
    intro a ha z hz
    have ha0 : dist a y₀ < r / 2 := (w723505 a ha).1
    refine ⟨w005232 z (by linarith [dist_triangle z a y₀]), ?_⟩
    exact (((w723505 a ha).2 s ⟨hs0, w245923⟩).2 z hz).trans w833291
  have w054331 : ∀ a ∈ G, ∫⁻ z in ball a (2 * s),
      ENNReal.ofReal (Real.exp ((m : ℝ) * w314126 ρ s w z - (m : ℝ) * w z)) ≤
        ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂ := by
    intro a ha
    have ha0 : dist a y₀ < r / 2 := (w723505 a ha).1
    have hsub : ball a (8 * s) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x a y₀]
    refine w752200.w723284 hL hP hE (W := fun z => (m : ℝ) * w z)
      (S := fun z => (m : ℝ) * w314126 ρ s w z) (L := m * Λ) hs0 (by positivity)
      (w621936 w905566 hsub hm0.le) ?_ ?_ ?_
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, w592256⟩ := w752278 a ha z hz'
      obtain ⟨hcd, -, hlv⟩ := w828552 s hs0 z hcz w592256
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [w217549 hL _ (hcd.of_le (by simp)) u, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlv u).2 hm0.le
    · intro z hz
      have hz' : dist z a < 10 * s := by rw [mem_ball] at hz; linarith
      obtain ⟨hcz, -⟩ := w752278 a ha z hz'
      exact mul_le_mul_of_nonneg_left (w815926.2 s hs0 z hcz).2.1 hm0.le
    · have hg := ((w723505 a ha).2 s ⟨hs0, w245923⟩).1
      have h1 : (m : ℝ) * (w314126 ρ s w a - w a) ≤ m * (Λ * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) hm0.le
      calc (m : ℝ) * w314126 ρ s w a - m * w a + 64 * n * (m * Λ) * s ^ 2
          = m * (w314126 ρ s w a - w a) + 64 * n * Λ * (m * s ^ 2) := by ring
        _ ≤ m * (Λ * s ^ 2) + 64 * n * Λ * (m * s ^ 2) := by linarith
        _ = Λ * (m * s ^ 2) * (1 + 64 * n) := by ring
        _ = Λ * σ ^ 2 * (1 + 64 * n) := by rw [hms]
        _ ≤ κ := w722074
  have w217363 : ∀ i : Fin k, ∃ g : v506607 n → ℂ, w553128 (ball y₀ r) g ∧
      tsupport g ⊆ closedBall (y i) (R * s / 2) ∧
      (w189078 : ENNReal) * v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 g z (w984732 j)) (fun z => (m : ℝ) * w z) <
        ENNReal.ofReal (τ * m) * v296260 (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
    intro i
    have w358124 : dist (y i) y₀ < r / 2 := (w723505 _ (w986095 i)).1
    have hV : ∀ z ∈ ball (y i) (R * s), ContDiffAt ℝ ∞ (fun x => (m : ℝ) * w314126 ρ s w x) z ∧
        ∀ u, σ ^ 2 * l * w142498 u ≤ s ^ 2 * w292380 (fun x => (m : ℝ) * w314126 ρ s w x) z u ∧
          s ^ 2 * w292380 (fun x => (m : ℝ) * w314126 ρ s w x) z u ≤ σ ^ 2 * Λ * w142498 u := by
      intro z hz
      obtain ⟨a, ha, hza⟩ := w692779 i z hz
      rw [w117673] at hza
      obtain ⟨hcz, w592256⟩ := w752278 a ha z (by linarith)
      obtain ⟨hcd, -, hlv⟩ := w828552 s hs0 z hcz w592256
      refine ⟨contDiffAt_const.mul hcd, fun u => ?_⟩
      rw [w217549 hL _ (hcd.of_le (by simp)) u]
      have e : s ^ 2 * ((m : ℝ) * w292380 (w314126 ρ s w) z u) = σ ^ 2 * w292380 (w314126 ρ s w) z u := by
        rw [← hms]; ring
      rw [e, mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (hlv u).1 (sq_nonneg σ),
        mul_le_mul_of_nonneg_left (hlv u).2 (sq_nonneg σ)⟩
    obtain ⟨H, w830699, w473348, w832961⟩ := w199189.w171539 hL hC₁ hs0 (by linarith) hV
    have hcb : closedBall (y i) (R * s / 2) ⊆ ball y₀ r := by
      intro x hx
      rw [mem_closedBall] at hx
      rw [mem_ball]
      linarith [dist_triangle x (y i) y₀]
    have hWV : ∀ z ∈ ball (y i) (R * s), (m : ℝ) * w z ≤ (m : ℝ) * w314126 ρ s w z := by
      intro z hz
      have hz' : dist z (y i) < R * s := hz
      have hcz : closedBall z s ⊆ ball y₀ r := w005232 z (by linarith [dist_triangle z (y i) y₀])
      exact mul_le_mul_of_nonneg_left (w815926.2 s hs0 z hcz).2.1 hm0.le
    have w167635 : ∀ z ∈ ball (y i) ((R - 1) * s), δ * R * s ≤ ‖z - y i‖ →
        ‖H z‖ ^ 2 * Real.exp (-((fun x => (m : ℝ) * w314126 ρ s w x) z)) ≤
          max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
      intro z hz w775185
      have hq : δ * R ≤ ‖z - y i‖ / s := by rw [le_div_iff₀ hs0]; exact w775185
      have w354342 : Real.exp (-(σ ^ 2 * l / 8) * (‖z - y i‖ / s) ^ 2) ≤
          Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by
        apply Real.exp_le_exp.2
        have h0 : 0 ≤ σ ^ 2 * l / 8 := by positivity
        have hsq : (δ * R) ^ 2 ≤ (‖z - y i‖ / s) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
        have := mul_le_mul_of_nonneg_left hsq h0
        have e : -(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2 = -(σ ^ 2 * l / 8 * (δ * R) ^ 2) := by ring
        rw [e]
        linarith
      exact (w832961 z hz).trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left w354342 (le_max_right _ _)))
    obtain ⟨g, w060250, w448556, w476470, w408593⟩ := w382982 hH hχ h1 hsupp hK (U := ball y₀ r)
      (W := fun z => (m : ℝ) * w z) (V := fun x => (m : ℝ) * w314126 ρ s w x) hs0 w840424 w899938
      (by positivity) hcb w830699 w473348 w167635 hWV
    refine ⟨g, w060250, w448556, ?_⟩
    have hcover : ∫⁻ z in ball (y i) (R * s),
        ENNReal.ofReal (Real.exp ((m : ℝ) * w314126 ρ s w z - (m : ℝ) * w z)) ≤
          N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂) := by
      obtain ⟨p, hp⟩ := hcov (s / 2) (by positivity) (y i)
      rw [show 2 * R * (s / 2) = R * s by ring] at hp
      refine w034431 hp fun j w713276 => ?_
      obtain ⟨z, w922698, hz2⟩ := w713276
      obtain ⟨a, ha, hza⟩ := w692779 i z w922698
      rw [w117673] at hza
      have hsub : ball (y i) (R * s) ∩ ball (p j) (s / 2) ⊆ ball a (2 * s) := by
        intro x hx
        have h1 : dist x (p j) < s / 2 := hx.2
        have h2 : dist z (p j) < s / 2 := hz2
        rw [mem_ball]
        linarith [dist_triangle x (p j) a, dist_triangle (p j) z a, dist_comm z (p j)]
      exact (lintegral_mono_set hsub).trans (w054331 a ha)
    have w277633 : (w189078 : ℝ) * (n * w343199 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
        N * 4 ^ n * C₂ < τ * R ^ 2 * σ ^ 2 := by
      calc (w189078 : ℝ) * (n * w343199 ^ 2 * (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2))) *
            N * 4 ^ n * C₂
          = w189078 * (n * w343199 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * N *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by ring
        _ ≤ w189078 * (n * w343199 ^ 2 * max C₁ 0) * 4 ^ n * C₂ * (2 * (2 * R) + 3) ^ (2 * n) *
            Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2) := by gcongr
        _ < τ * R ^ 2 * σ ^ 2 := w036682
    calc (w189078 : ENNReal) * v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 g z (w984732 j))
          (fun z => (m : ℝ) * w z)
        ≤ (w189078 : ENNReal) * (ENNReal.ofReal (n * w343199 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2) *
            (N * (ENNReal.ofReal ((2 * s) ^ (2 * n)) * C₂))) := by
          gcongr
          exact w476470.trans (by gcongr)
      _ = ENNReal.ofReal ((w189078 : ℝ) * (n * w343199 ^ 2 *
            (max C₁ 0 * Real.exp (-(σ ^ 2 * l * δ ^ 2 / 8) * R ^ 2)) / (R * s) ^ 2 *
            (N * ((2 * s) ^ (2 * n) * C₂)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          simp
      _ < ENNReal.ofReal (τ * m * s ^ (2 * n)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (w052587 hs0 w221876 hms w277633)
      _ = ENNReal.ofReal (τ * m) * ENNReal.ofReal (s ^ (2 * n)) := ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (τ * m) * v296260 (ball y₀ r) (fun z => ‖g z‖ ^ 2) (fun z => (m : ℝ) * w z) := by
          gcongr
  choose g hg using w217363
  have hw0 : (m : ℝ) • (w + τ • (0 : v506607 n → ℝ)) = fun z => (m : ℝ) * w z := by
    funext z; simp
  refine ⟨k, g, ?_, fun i => ⟨(hg i).1, y i, ?_, fun z hz => ?_⟩, fun i j hij => ?_, fun i => ?_⟩
  · have hpos : 0 < (R * s) ^ (2 * n) := by positivity
    have w296263 : (R * s) ^ (2 * n) * (m : ℝ) ^ n = (R * σ) ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow, mul_pow R s 2, mul_pow R σ 2, ← hms]; ring
    have h2 : (w189078 : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) ≤ k * (R * s) ^ (2 * n) := by
      calc (w189078 : ℝ) * τ * (m : ℝ) ^ n * (R * s) ^ (2 * n) = w189078 * τ * (R * σ) ^ (2 * n) := by
            rw [← w296263]; ring
        _ ≤ (w189078 + 1) * τ * (R * σ) ^ (2 * n) := by gcongr; linarith
        _ ≤ c' := w242877
        _ ≤ k * (R * s) ^ (2 * n) := hk
    exact le_of_mul_le_mul_right h2 hpos
  · exact ball_subset_ball (half_le_self hr.le) (w723505 _ (w986095 i)).1
  · have hz' : ‖z - y i‖ ≤ R * s / 2 := by rw [← dist_eq_norm]; exact (hg i).2.1 hz
    calc τ * m * ‖z - y i‖ ^ 2 ≤ τ * m * (R * s / 2) ^ 2 := by gcongr
      _ = τ * (R * σ) ^ 2 / 4 := by rw [mul_pow R σ, ← hms]; ring
      _ ≤ 1 := by rw [div_le_one (by norm_num)]; exact w682388
  · have hsub : ∀ j, tsupport (g j) ⊆ ball (y j) (R * s) := fun j =>
      (hg j).2.1.trans (closedBall_subset_ball (by linarith))
    exact (hdisj hij).mono (hsub i) (hsub j)
  · rw [hw0]
    exact (hg i).2.2

end w439130.w772194
