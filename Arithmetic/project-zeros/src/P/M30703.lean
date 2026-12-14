module

public import P.M48366
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w740293

open w883580 w357961 w357961.w080701 w903466

section Cone

variable {E : Type*} [MetricSpace E] [w903466 E] [v767560 E]

theorem w608911 (p : E) : w225675 p = dist p 0 := by
  rw [← w809199 (0 : E) p, w305512, dist_comm]

theorem w289568 (p r : E) : w225675 (p ⊞₂ r) ≤ w225675 p + w225675 r := by
  have h := w933315 p r (0 : E) 0
  rw [w360789] at h
  simpa only [← w608911] using h

theorem w565069 (p r : E) :
    |w225675 p ^ 2 - w225675 r ^ 2| ≤ dist p r * (w225675 p + w225675 r) := by
  have h : |w225675 p - w225675 r| ≤ dist p r := by
    rw [w608911 p, w608911 r]
    exact abs_dist_sub_le p r 0
  have e : w225675 p ^ 2 - w225675 r ^ 2 = (w225675 p - w225675 r) * (w225675 p + w225675 r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (w603083 _) (w603083 _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (w603083 _) (w603083 _))

theorem w271548 (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (w530770 (f ⊞₂ g) Θ - w530770 f Θ - w530770 g Θ) ∧
    |w530770 f (g ⊞₂ Θ) - w530770 f g - w530770 f Θ - (w530770 (f ⊞₂ g) Θ - w530770 f Θ - w530770 g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (w225675 ((f ⊞₂ g) ⊞₂ Θ) + w225675 (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := w909958 (f ⊞₂ g) Θ
  have w433137 := w909958 f g
  have w570428 := w909958 f (g ⊞₂ Θ)
  have w757667 := w909958 g Θ
  have w674330 := w828581 ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have w399631 := w828581 f (f ⊞₂ g) Θ
  have e2 := w539883.w319931 f g
  have w514551 := w828581 (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have w532452 := w828581 (g ⊞₂ Θ) f g
  have w033666 := w539883.w319931 g Θ
  have w574061 : w530770 Θ (g ⊞₂ Θ) = w225675 Θ ^ 2 + w530770 Θ g := by
    rw [w661912 g Θ]; exact w539883.w319931 Θ g
  have c1 := w044525 ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := w044525 ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have w915672 := w044525 (g ⊞₂ Θ) f
  have w905775 := w044525 (g ⊞₂ Θ) g
  have w383179 := w044525 (g ⊞₂ Θ) Θ
  have w550517 := w044525 Θ g
  have hd := v758105 ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : w530770 f (g ⊞₂ Θ) - w530770 f g - w530770 f Θ - (w530770 (f ⊞₂ g) Θ - w530770 f Θ - w530770 g Θ) =
      (w225675 (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - w225675 ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, w433137, w570428, w757667]; ring
  rw [hA, abs_div, abs_two]
  have h3 := w565069 (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem w512896 (f g Θ : E) {K δ : ℝ} (hf : w225675 f ≤ K) (hg : w225675 g ≤ K) (hΘ : w225675 Θ ≤ K)
    (hδ : w530770 (f ⊞₂ g) Θ - w530770 f Θ - w530770 g Θ ≤ δ) :
    |w530770 (f ⊞₂ Θ) (g ⊞₂ Θ) - w530770 f g - w530770 f Θ - w530770 g Θ - w225675 Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (w603083 f).trans hf
  obtain ⟨d1, a1⟩ := w271548 f g Θ
  obtain ⟨d2, a2⟩ := w271548 (g ⊞₂ Θ) f Θ
  have w522544 : 0 ≤ w530770 (f ⊞₂ g) Θ - w530770 f Θ - w530770 g Θ := by
    have := w828581 Θ f g
    rw [w044525 Θ f, w044525 Θ g, w044525 Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : w225675 ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := w289568 (f ⊞₂ g) Θ; have := w289568 f g; linarith
  have hP2 : w225675 (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := w289568 f (g ⊞₂ Θ); have := w289568 g Θ; linarith
  have w146387 : w225675 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := w289568 ((g ⊞₂ Θ) ⊞₂ f) Θ; have := w289568 (g ⊞₂ Θ) f
    have := w289568 g Θ; linarith
  have w376242 : w225675 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := w289568 (g ⊞₂ Θ) (f ⊞₂ Θ); have := w289568 g Θ
    have := w289568 f Θ; linarith
  have e1 : |w530770 f (g ⊞₂ Θ) - w530770 f g - w530770 f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (w225675 ((f ⊞₂ g) ⊞₂ Θ) + w225675 (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (w603083 _) (w603083 _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : w530770 ((g ⊞₂ Θ) ⊞₂ f) Θ - w530770 (g ⊞₂ Θ) Θ - w530770 f Θ ≤ δ + K * √(2 * δ) := by
    have w674330 := w000746 Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have w791086 : w530770 Θ ((f ⊞₂ g) ⊞₂ Θ) = w225675 Θ ^ 2 + w530770 Θ (f ⊞₂ g) := by
      rw [w661912 (f ⊞₂ g) Θ]; exact w539883.w319931 Θ (f ⊞₂ g)
    have w376330 : w530770 Θ (g ⊞₂ Θ) = w225675 Θ ^ 2 + w530770 Θ g := by
      rw [w661912 g Θ]; exact w539883.w319931 Θ g
    have w223204 : w225675 Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [w661912 (g ⊞₂ Θ) f, w044525 (f ⊞₂ (g ⊞₂ Θ)) Θ, w044525 (g ⊞₂ Θ) Θ, w376330, w044525 Θ g]
    rw [w044525 Θ (f ⊞₂ g)] at w791086
    linarith
  have w855776 : 0 ≤ w530770 ((g ⊞₂ Θ) ⊞₂ f) Θ - w530770 (g ⊞₂ Θ) Θ - w530770 f Θ := by
    have := w828581 Θ (g ⊞₂ Θ) f
    rw [w044525 Θ (g ⊞₂ Θ), w044525 Θ f, w044525 Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have w344415 := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have w750152 : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |w530770 (g ⊞₂ Θ) (f ⊞₂ Θ) - w530770 (g ⊞₂ Θ) f - w530770 (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (w225675 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + w225675 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul w750152 (by linarith) (add_nonneg (w603083 _) (w603083 _)) w344415
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := w044525 (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := w044525 (g ⊞₂ Θ) f
  have w915672 : w530770 (g ⊞₂ Θ) Θ = w225675 Θ ^ 2 + w530770 g Θ := by
    rw [w044525, w661912 g Θ, w539883.w319931, w044525 Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem w483147 (j c Θ : E) (hc : w530770 c Θ = 0) :
    |w530770 j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (w225675 (j ⊞₂ Θ) + w225675 (c ⊞₂ Θ)) + |w225675 j ^ 2 - w225675 c ^ 2|) / 2 := by
  have h := w565069 (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [w909958 j Θ, w909958 c Θ, hc] at h
  have e : w225675 j ^ 2 + w225675 Θ ^ 2 + 2 * w530770 j Θ - (w225675 c ^ 2 + w225675 Θ ^ 2 + 2 * 0) =
      2 * w530770 j Θ + (w225675 j ^ 2 - w225675 c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (w225675 j ^ 2 - w225675 c ^ 2), le_abs_self (w225675 j ^ 2 - w225675 c ^ 2)]

end Cone

section w178761

theorem w227369 {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (w110546 : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast w110546 m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem w446164 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : w081091 n a b = w081091 n b a := by
  unfold w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem w772882 {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (w754444 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (w142204 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    w081091 n c ((1 / 2 : ℝ≥0) • (a + b)) = (w081091 n c a + w081091 n c b) / 2 := by
  unfold w081091
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((w754444 m).const_mul _) ((w142204 m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem w741716 {w : w883580.w178017} {sc : w816080} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc Q c) {Z : w131897 → ZMod Q} (w512847 : w369767 Z) : w081091 sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, w572634, -⟩ := v052466.w953472.exists sc.ω (J.names Z w512847) sc.w061857
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.w899016 P w572634
  have w722820 : 1 ≤ sc.Y := by linarith [(sc.w694196 P w572634).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.w694196 P w572634).1, (sc.w694196 P w572634).2]⟩
  exact w957713 J.w321324.1 J.le_one w722820 hs

end w178761

end w920300.w648824.w740293
