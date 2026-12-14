module

public import P.M63463
public import P.M63710
public import P.M23278
public import P.M71923
public import P.M03918
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace w920300.w983485

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w763028 {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' w713276
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) w713276
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have w207706 : |γ - 0| = |γ| := by rw [sub_zero]
    have w816711 : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have w337210 : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have w182488 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl w713276
        | (simp only [f1, f2, w207706, w816711, w337210, w182488]; linarith)

theorem w684890 {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ w089582 u0 T := by
  unfold w089582
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem w199773 (D : v478720 sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.w874905 T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (w365541 (D.v384309 c) (fun τ => w857576 T (target γ ψ u0 T τ) c)).re +
          C * (w089582 u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.w172219 T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * w089582 u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose w785338 hrf Mf hMf using fun (k : D.idx) (c : ℝ) => w144968 D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / w785338 k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / w785338 k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have w966046 : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with w287924
  have hρ : 0 < ρ := by
    rw [w287924]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with w125413
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have w667763 : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have w894397 : ∀ k, ∀ c ∈ S, r ≤ w785338 k c := by
    intro k c hc
    have h1 : 1 / w785338 k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / w785338 k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / w785338 k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ w785338 k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with w727508
  have w646646 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have w958311 : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine w763028 hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [w287924, if_neg h]
    linarith
  obtain ⟨w873598, w953284, w039145⟩ := w970212 D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have w143865 : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.w502354 with hA
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have w821773 : 0 ≤ A * (72 * n * M + 24 * n * w873598 / r ^ 2) := by positivity
  have w221389 : 0 ≤ K * (60 * n * w873598) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * w873598 / r ^ 2) + 1 + K * (60 * n * w873598), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have w752010 : 0 < u0 := by linarith
  have w404670 : 0 ≤ T := by linarith
  set B : ℝ := w089582 u0 T with w575850
  have w222776 : Real.log 2 ≤ B := w684890 hu0 hT
  have w185482 : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with w408452
  have hFc : ∀ τ, Continuous (w857576 T (F τ)) := w971566 γ ψ w752010 w404670
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖w857576 T (F τ) t‖ ^ 2 with w204067
  have w291209 : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have w595136 : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with w697879
  have w762611 : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (w260599 hψ w752010 w404670 t).trans ?_
    have h1 := w651915 w752010 w404670 t
    have h2 := w651915 w752010 w404670 (t + γ)
    have h3 := w651915 w752010 w404670 (t - γ)
    have w492195 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖w357306 u0 T t‖ ^ 2 + ‖w357306 u0 T (t + γ)‖ ^ 2 +
          ‖w357306 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [w697879]; ring
  have w454725 : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (w260599 hψ w752010 w404670 t).trans ?_
    have e1 := w527677 w752010 w404670 hr0 hr1 h0.le
    have e2 := w527677 w752010 w404670 hr0 hr1 h1.le
    have w694113 := w527677 w752010 w404670 hr0 hr1 h2.le
    have w492195 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖w357306 u0 T t‖ ^ 2 + ‖w357306 u0 T (t + γ)‖ ^ 2 +
          ‖w357306 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [w697879]; ring
  have w367314 : Measurable fun t : ℝ => ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2) :=
    ((w648894 w752010 w404670).norm.pow 2).measurable.ennreal_ofReal
  have w697278 : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have w617292 : ∫⁻ t, ENNReal.ofReal (‖w357306 u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2)) γ
    have w082986 : ∫⁻ t, ENNReal.ofReal (‖w357306 u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2)) γ
    have w052579 := w948266 w752010 w404670
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2) + ENNReal.ofReal (‖w357306 u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖w357306 u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (w260599 hψ w752010 w404670 t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖w357306 u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖w357306 u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖w357306 u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖w357306 u0 T (t + γ)‖ ^ 2))
              (w367314.add (w367314.comp (measurable_id.add_const γ))),
            lintegral_add_left w367314]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [w617292, w082986]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have w183210 : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w697278
  have w556780 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * w873598) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.v668546 k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (w762611 t) (abs_nonneg (D.v668546 k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal w873598 := by
          gcongr
          exact w039145 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have w832956 : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.v668546 k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * w873598) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.v668546 k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.v668546 k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (w454725 t ht) (abs_nonneg (D.v668546 k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.v668546 k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal w873598 := by
          gcongr
          exact w039145 k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.v137121 T k F F t).re with w603913
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (w354417 D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with w206037
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with w298899
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (w181822 (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have w000881 := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at w000881
    obtain ⟨ε, hε, w366117⟩ := w000881
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ w522544 => ?_⟩
    have hδr : δ ≤ r := w522544.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have w456419 : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := w366117 w456419 hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * w873598 with w903910
    have hk : ∀ k, ∫ t, D.v668546 k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have w093010 : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (w409395 (S := S) (m := m k) hr0 hδ hδr w646646 w093010 hsep
        (w858434 D k hδ) (hqc k) w291209 w595136 (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (w556780 k δ hδ hδ1)) w183210).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (w101077 D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (w894397 k c hc)) (hs.trans (w894397 k c hc))).trans
          (w958311 k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) w697278
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (w832956 k δ hδ hδ1)
        gcongr
        rw [w903910]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (w365541 (D.v384309 c) (fun τ => w857576 T (F τ) c)).re := by
      rw [w298899, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← w406503 D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [w206037, w603913, add_zero]
      ring
    have hsum : D.w874905 T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.w874905 T δ F = ∑ k, ∫ t, D.v668546 k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * w873598 / r ^ 2) := by
      rw [w903910]
      ring
    have f1 : 0 ≤ A * (24 * n * w873598 / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have w207706 : 0 ≤ K * (60 * n * w873598) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have w503436 : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [w185482]
    have w591321 : D.w172219 T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * w873598) := by
      unfold v478720.w172219
      exact Finset.sum_le_sum fun k _ => w556780 k δ hδ hδ1
    have w725415 : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * w873598) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * w873598)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * w873598 / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [w821773]) (sq_nonneg B)
    have g2 : 0 ≤ n * w873598 := mul_nonneg w143865 w953284
    have w731638 : 3 * n * (2 * (B ^ 2 + 4)) * w873598 ≤ 60 * n * w873598 * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * w873598 = (n * w873598) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * w873598 * B ^ 2 = (n * w873598) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [w503436]) g2
    have w969539 := mul_le_mul_of_nonneg_left w731638 hK0
    have e : (A * (72 * n * M + 24 * n * w873598 / r ^ 2) + 1 + K * (60 * n * w873598)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * w873598 / r ^ 2) + 1) * B ^ 2 + K * (60 * n * w873598 * B ^ 2) := by
      ring
    have w120277 : K * (3 * n * (2 * (B ^ 2 + 4)) * w873598) ≤
        (A * (72 * n * M + 24 * n * w873598 / r ^ 2) + 1 + K * (60 * n * w873598)) * B ^ 2 := by
      rw [e]
      linarith only [g1, w969539]
    exact (w591321.trans_eq w725415).trans (ENNReal.ofReal_le_ofReal w120277)

end w920300.w983485
