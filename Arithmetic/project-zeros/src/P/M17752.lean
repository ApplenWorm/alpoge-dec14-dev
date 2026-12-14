module

public import P.M24973
public import P.M09522
public import P.M30363

@[expose] public section

namespace w920300.w637037

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

private theorem w767715 {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ}
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) : ∃ M : ℝ, ∀ u ∈ Set.Icc 0 T, |F u| ≤ M := by
  refine ⟨|F 0| + (eVariationOn F (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
  have h0 : (0:ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have h1 := eVariationOn.edist_le F hu h0
  have h2 : dist (F u) (F 0) ≤ (eVariationOn F (Set.Icc 0 T)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hbv h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (F u) (F 0)
  linarith

private theorem w543657 (t : ℝ) : Real.log (2 + |t|) ≤ 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have h1 := Real.log_le_rpow_div (x := 2 + |t|) (by positivity) (by norm_num : (0:ℝ) < 1 / 2)
  have h2 : (2 + |t|) ^ (1 / 2 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 : (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := by positivity
  have h5 : (2 + |t|) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (2 + |t|) ^ (1 / 2 : ℝ) := by ring
  rw [h5] at h1
  calc Real.log (2 + |t|) ≤ 2 * (2 + |t|) ^ (1 / 2 : ℝ) := h1
    _ ≤ 2 * ((2:ℝ) ^ (1 / 2 : ℝ) * (1 + |t|) ^ (1 / 2 : ℝ)) := by linarith
    _ ≤ 2 * (2 * (1 + |t|) ^ (1 / 2 : ℝ)) := by nlinarith [mul_le_mul_of_nonneg_right h3 h4]
    _ = 4 * (1 + |t|) ^ (1 / 2 : ℝ) := by ring

theorem w700807 (D : v478720 sh) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 4) {F : G → ℝ → ℝ} (hF : w553128 T F) (σ : G) (k : D.idx) {c : ℝ}
    (hc0 : 1 / 2 + δ ≤ c) (hc1 : c ≤ 2) :
    Integrable fun t : ℝ =>
      w996487 T F σ (c - (1 / 2 + δ) + t * I) * logDeriv (D.fn k) (c + t * I) := by
  set a : ℝ := c - (1 / 2 + δ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have w158765 : a ≤ 2 := by rw [ha]; linarith
  have hz : ∀ t : ℝ, (c : ℂ) - (1 / 2 + δ) + t * I = (a : ℂ) + t * I := by
    intro t; rw [ha]; push_cast; ring
  have w554030 := fun τ => w633114 hT (hF τ).1 (hF τ).2.1 (-2) 2
  choose w688233 w742565 using w554030
  obtain ⟨w473844, -, hL⟩ := D.w157998
  set S : ℝ := ∑ τ : G, w688233 (σ * τ) * w688233 τ with hS
  have hP : ∀ t : ℝ, ‖w996487 T F σ (c - (1 / 2 + δ) + t * I)‖ ≤ S / (1 + |t|) ^ 2 := by
    intro t
    rw [hz t]
    unfold w996487
    rw [hS, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    rw [norm_mul]
    have h1 := w742565 (σ * τ) a t (by linarith) w158765
    have h2 := w742565 τ (-a) (-t) (by linarith) (by linarith)
    have hneg : -((a : ℂ) + t * I) = ((-a : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [← hneg, abs_neg] at h2
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖w293982 T (F (σ * τ)) (a + t * I)‖ * ‖w293982 T (F τ) (-(a + t * I))‖
        ≤ w688233 (σ * τ) / (1 + |t|) * (w688233 τ / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = w688233 (σ * τ) * w688233 τ / (1 + |t|) ^ 2 := by field_simp
  have w862522 : ∀ t : ℝ, ‖logDeriv (D.fn k) (c + t * I)‖ ≤ w473844 * Real.log (2 + |t|) / δ := by
    intro t
    have w795422 : ((c : ℂ) + t * I).re = c := by simp
    have w588651 : ((c : ℂ) + t * I).im = t := by simp
    have := hL k δ (c + t * I) hδ (by linarith) (by rw [w795422]; exact hc0) (by rw [w795422]; linarith)
    rwa [w588651] at this
  have hLc : ∀ τ, Continuous (w293982 T (F τ)) := by
    intro τ
    obtain ⟨M, hM⟩ := w767715 hT.le (hF τ).2.1
    exact (w935433 hT.le (hF τ).1 hM).continuous
  have w100591 : Continuous (fun t : ℝ => (c : ℂ) - (1 / 2 + δ) + t * I) := by fun_prop
  have hPc : Continuous (fun t : ℝ => w996487 T F σ (c - (1 / 2 + δ) + t * I)) := by
    unfold w996487
    exact continuous_finsetSum _ fun τ _ => ((hLc _).comp w100591).mul ((hLc _).comp w100591.neg)
  have w169742 : Measurable (fun t : ℝ => logDeriv (D.fn k) (c + t * I)) := by
    have h1 : Measurable (logDeriv (D.fn k)) := by
      unfold logDeriv
      exact (measurable_deriv _).div (D.w112260 k).continuous.measurable
    exact h1.comp (by fun_prop : Continuous (fun t : ℝ => (c : ℂ) + t * I)).measurable
  have hg : Integrable (fun t : ℝ => 4 * |S| * |w473844| / δ * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  refine hg.mono' (hPc.aestronglyMeasurable.mul w169742.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  have hx : 0 < 1 + |t| := by positivity
  have w823810 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hxr : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub hx]
    norm_num
  have hS' : S / (1 + |t|) ^ 2 ≤ |S| / (1 + |t|) ^ 2 :=
    div_le_div_of_nonneg_right (le_abs_self S) (by positivity)
  have w159045 : w473844 * Real.log (2 + |t|) / δ ≤ |w473844| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ := by
    apply div_le_div_of_nonneg_right _ hδ.le
    calc w473844 * Real.log (2 + |t|) ≤ |w473844| * Real.log (2 + |t|) :=
          mul_le_mul_of_nonneg_right (le_abs_self w473844) w823810
      _ ≤ |w473844| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (w543657 t) (abs_nonneg w473844)
  rw [norm_mul, Real.norm_eq_abs t]
  calc ‖w996487 T F σ (c - (1 / 2 + δ) + t * I)‖ * ‖logDeriv (D.fn k) (c + t * I)‖
      ≤ S / (1 + |t|) ^ 2 * (w473844 * Real.log (2 + |t|) / δ) :=
        mul_le_mul (hP t) (w862522 t) (norm_nonneg _) ((norm_nonneg _).trans (hP t))
    _ ≤ |S| / (1 + |t|) ^ 2 * (|w473844| * (4 * (1 + |t|) ^ (1 / 2 : ℝ)) / δ) :=
        mul_le_mul hS' w159045 ((norm_nonneg _).trans (w862522 t)) (by positivity)
    _ = 4 * |S| * |w473844| / δ * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by ring
    _ = 4 * |S| * |w473844| / δ * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [hxr]

end w920300.w637037
