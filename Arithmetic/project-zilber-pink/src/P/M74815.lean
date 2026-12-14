module
public import P.M70976
public import P.M09873

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w323032.w946532
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem w062736 (x y : ν) (hxy : x ≠ y) : w585325 x y hxy none = x := rfl

omit [Fintype ν] in
theorem w872363 (x y : ν) (hxy : x ≠ y) (u : Unit) : w585325 x y hxy (some (.inr u)) = y := rfl

theorem w973497 {g : w566519} (S : v088177 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i) (m : ℕ) :
    S.w321324 m μ = if m < S.f i then S.φ i else 0 := by
  unfold v088177.w321324
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.w158275 j := fun h => Set.disjoint_left.mp (w015655.w706957 g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem w783723 {g : w566519} (S : v088177 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) (m : ℕ) :
    S.w321324 m μ = 0 := by
  unfold v088177.w321324
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem w713330 {g : w566519} (S : v088177 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.w321324 m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [w973497 S hi hμ, h1]
  split_ifs <;> simp

theorem w085825 {g : w566519} (S : v088177 g) (m : ℕ) : Measurable fun μ => (S.w321324 m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.w158275 i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold w566519.w158275; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem w005227 {g : w566519} {A B : v088177 g} {lo hi : ℝ} (hD : w014325 A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.w158275 i) (w713276 : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 w713276
  have hμ' := hμ
  simp only [w566519.w158275, Set.mem_Ioc] at hμ'
  unfold w484201 at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem w504160 {g : w566519} {A B : v088177 g} {lo hi : ℝ} (hD : w014325 A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.w321324 m μ : ℝ) - B.w321324 m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.w158275 i ∧ A.f i ≠ B.f i ∧ (A.w321324 m μ : ℝ) - B.w321324 m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, w838541, hμ⟩ := h
    obtain ⟨w063781, h2, h3, -⟩ := hD i
    rw [w713330 A w838541 hμ (hφ i), w713330 B w838541 hμ (by rw [← w063781]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases w536209 : m < B.f i
      · left; simp [hA, w536209]
      · right; exact ⟨i, w838541, hμ, by omega, by simp [hA, w536209]⟩
    · have w536209 : ¬ m < B.f i := by omega
      left; simp [hA, w536209]
  · push Not at h
    left; simp [w783723 A h, w783723 B h]

theorem w735585 {g : w566519} {A B : v088177 g} {lo hi w056814 : ℝ} (hD : w014325 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (w106705 : 0 ≤ w056814) (m : ℕ) (μ : ℝ) :
    0 ≤ w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ) ∧
      w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => w056814) μ := by
  rcases w504160 hD hφ m μ with h0 | ⟨i, -, hμ, w713276, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => w106705) μ⟩
  · have hw := w005227 hD hμ w713276
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨w106705, le_rfl⟩

theorem w759144 {g : w566519} {A B : v088177 g} {lo hi w056814 : ℝ} (hD : w014325 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (w106705 : 0 ≤ w056814) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => w056814) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, w838541, w494011⟩ := hμ
    obtain ⟨w063781, h2, h3, -⟩ := hD i
    have hAv := w713330 A w838541 w494011 (hφ i)
    have w500740 := w713330 B w838541 w494011 (by rw [← w063781]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ) = 0 := fun m => by simp [hAv, w500740, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => w106705) μ
    · have hw := w005227 hD w494011 he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ)
          ≤ ∑ m ∈ Finset.range n, w056814 * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ w106705
            rw [hAv, w500740]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ w056814 := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [w106705]
  · push Not at hμ
    simp only [w783723 A hμ, w783723 B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => w106705) μ

theorem w893638 {g : w566519} {A B : v088177 g} {lo hi w056814 : ℝ} (hD : w014325 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (w106705 : 0 ≤ w056814) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ) ≤ w056814 * hi := by
  have w249795 : Integrable ((Set.Ioc lo hi).indicator fun _ => w056814) := by
    have hc : IntegrableOn (fun _ : ℝ => w056814) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' w249795.restrict
      (measurable_const.mul ((w085825 A m).sub (w085825 B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (w735585 hD hφ w106705 m μ).1]
        exact (w735585 hD hφ w106705 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, w056814 * ((A.w321324 m μ : ℝ) - B.w321324 m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => w056814) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) w249795.restrict
          (fun μ => w759144 hD hφ w106705 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => w056814) μ :=
        setIntegral_le_integral w249795 (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => w106705) μ)
    _ ≤ w056814 * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) w106705

variable {w : w178017 L} {sc : w816080} {g : w566519} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {w056814 : ℝ}
  {w696289 : w646399 w sc g c (w130799 x y) Unit (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y)}

variable {lo hi : ℝ}

theorem w150886 (h : w440013 (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (w106705 : g.β ≤ w056814)
    (w568160 : w056814 ≤ lo ∨ w056814 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ w056814 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ w713276
  rw [hA τ, hB τ] at w713276 ⊢
  rcases w504160 hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 w713276
  · rw [h1, mul_one]
    have hw := w005227 hD hμ hne'
    have w627762 : w056814 ≤ lo := w568160.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.w751549.le (one_le_pow₀ hT)).trans w106705, w627762.trans hw.1.le⟩

theorem w414789 (w886503 : w750388 x y hxy X a τ w056814 w696289) (h : w440013 (g := g) a x y τ lo hi) : w696289.w875043 lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := w886503
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ w713276
  simp only [ha, hτ, w062736, w872363, hA, hB] at w713276
  rcases w504160 hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 w713276
  · exact (w005227 hD hμ hne').imp le_of_lt id

theorem w696228 (w886503 : w750388 x y hxy X a τ w056814 w696289) (h : w440013 (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : w696289.D₁ ≤ w696289.w056814 * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := w886503
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have w847779 : 0 ≤ w696289.w056814 := g.w751549.le.trans w696289.w163821
  have hb : ∀ m μ, ((w696289.b (none, w696289.τ) m μ : ℝ) - w696289.b (some (.inr w696289.j), w696289.τ) m μ) =
      w696289.w056814 * (((A τ).w321324 m μ : ℝ) - (B τ).w321324 m μ) := by
    intro m μ
    simp only [w646399.b, ha, hτ, w062736, w872363, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ w847779]
    ring
  unfold w646399.D₁ w217650
  simp only [hb]
  exact w893638 hD hφ w847779 hlo.1 hlo.2 sc.n

end w883580.Field.v690086.w993584.w323032.w946532
