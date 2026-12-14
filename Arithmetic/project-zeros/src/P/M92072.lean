module
public import P.M63724
public import P.M96020

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.v307400.w498265
open w883580 w883580.Cone w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def w416474 (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => w398937 n fun _ => lo
  | 2 => w398937 n fun _ => hi

def w986697 (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def w825980 (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def w028165 (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (v376252 p n a a + v376252 p n c c)
  | 1 => lo * w883580.Cone.v296260 p n a
  | 2 => hi * w883580.Cone.v296260 p n c + ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p

theorem w196528 : MeasurableSet (v383305 p) := by
  unfold v383305
  exact measurableSet_Ioo

theorem v154376 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (w369937 : ∀ μ, f μ ≤ F) (w839725 : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (w099946 p) := by
  haveI := w357961.w560388.w478601.w059650 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast w369937 μ) (by exact_mod_cast w839725 μ) (by positivity) (by positivity)

theorem w350915 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (w369937 : ∀ μ, f μ ≤ F) (w839725 : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ) (w099946 p) :=
  v154376 (hf.indicator w196528) (hg.indicator w196528)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (w369937 μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (w839725 μ))

theorem w672295 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (w369937 : ∀ μ, f μ ≤ F)
    (w839725 : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    w025060 p f g ≤ K * Real.log (hi / lo) := by
  haveI := w357961.w560388.w478601.w059650 (p := p)
  unfold w025060
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (w099946 p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂w099946 p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂w099946 p :=
        integral_mono (v154376 hf hg w369937 w839725) hint fun μ => h μ
    _ = (w099946 p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (w883580.w720855.w127977 p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem w991361 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem w051989 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (w099946 p) := by
  haveI := w357961.w560388.w478601.w059650 (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem w922977 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p g) ≤ K := by
  have w971163 : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                    linarith
  have w477470 : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, w883580.v036057 p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, w883580.v036057 p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := w672295 (p := p) (hf.indicator w196528) (hg.indicator w196528) hcf hcg
    (K := K) K.2 w971163 w477470 (fun μ => by
      show (w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : w883580.v036057 p g μ = 0 := by
          unfold w883580.v036057
          by_cases hμ : μ ∈ v383305 p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (w883580.v036057 p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (w883580.v036057 p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (w883580.v036057 p f μ : ℝ) * w883580.v036057 p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := w991361 w971163 w477470 hhi
  calc w025060 p (w883580.v036057 p f) (w883580.v036057 p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : w849085 n a) (hc : w849085 n c) (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem w201480 (σ : ℝ≥0) (m : ℕ) :
    w025060 p (w883580.v036057 p ((σ • a + σ • c) m)) (w883580.v036057 p (c m)) +
            w025060 p (w883580.v036057 p ((σ • c) m + (σ • (a - c)) m)) (w883580.v036057 p (a m - c m)) =
      σ * (w025060 p (w883580.v036057 p (a m)) (w883580.v036057 p (a m)) + w025060 p (w883580.v036057 p (c m)) (w883580.v036057 p (c m))) := by
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  have w845128 := ha.1 m
  have w871141 := hc.1 m
  have w747348 : ∀ μ, (σ • a + σ • c) m μ ≤ σ * w672824 + σ * w708367 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (w674354 m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have w583709 : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * w708367 + σ * w672824 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (w674354 m μ)) zero_le)
  have w674330 : Integrable (fun μ => (w883580.v036057 p ((σ • a + σ • c) m) μ : ℝ) * w883580.v036057 p (c m) μ) (w099946 p) :=
    w350915 (p := p) ((w845128.const_smul σ).add (w871141.const_smul σ)) w871141 w747348 (hBc m)
  have w399631 : Integrable (fun μ => (w883580.v036057 p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * w883580.v036057 p (a m - c m) μ)
      (w099946 p) :=
    w350915 (p := p) ((w871141.const_smul σ).add ((w845128.sub w871141).const_smul σ)) (w845128.sub w871141) w583709
    (fun μ => tsub_le_self.trans (w674354 m μ))
  have w514551 := w350915 (p := p) w845128 w845128 (w674354 m) (w674354 m)
  have w532452 := w350915 (p := p) w871141 w871141 (hBc m) (hBc m)
  unfold w025060
  rw [← integral_add w674330 w399631, ← integral_add w514551 w532452, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · have hca := (hac m μ hμ).1
    simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem w373179 {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    w025060 p (w883580.v036057 p (fun _ => lo)) (w883580.v036057 p (c m)) +
            w025060 p (w883580.v036057 p (fun μ : ℝ => min lo μ.toNNReal)) (w883580.v036057 p (a m - c m)) =
      lo * w254600 p (w883580.v036057 p (a m)) := by
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  have w845128 := ha.1 m
  have w871141 := hc.1 m
  have w674330 := w350915 (p := p) (measurable_const (a := lo)) w871141 (fun _ => le_rfl) (hBc m)
  have w399631 := w350915 (p := p) (measurable_const.min measurable_real_toNNReal) (w845128.sub w871141)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (w674354 m μ))
  unfold w025060 w254600
  rw [← integral_add w674330 w399631, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · have hca := (hac m μ hμ).1
    simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have w159613 : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [w159613, NNReal.coe_sub hca]
      ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem w866968 {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    w025060 p (w883580.v036057 p (fun _ => hi)) (w883580.v036057 p (c m)) +
            w025060 p (w883580.v036057 p (fun μ : ℝ => min hi μ.toNNReal)) (w883580.v036057 p (a m - c m)) =
      hi * w254600 p (w883580.v036057 p (c m)) + ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p := by
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  have w845128 := ha.1 m
  have w871141 := hc.1 m
  have w674330 := w350915 (p := p) (measurable_const (a := hi)) w871141 (fun _ => le_rfl) (hBc m)
  have w399631 := w350915 (p := p) (measurable_const.min measurable_real_toNNReal) (w845128.sub w871141)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (w674354 m μ))
  have w514551 : Integrable (fun μ => (hi : ℝ) * w883580.v036057 p (c m) μ) (w099946 p) :=
    (w051989 (w871141.indicator w196528).coe_nnreal_real w708367 fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have w532452 : Integrable ((v383305 p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (w099946 p) := by
    refine w051989 ((((w845128.coe_nnreal_real).sub w871141.coe_nnreal_real).mul measurable_id).indicator
      w196528) ((w672824 + w708367) * p) fun μ => ?_
    by_cases hμ : μ ∈ v383305 p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold v383305 at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ w672824 + w708367 := by
        rw [abs_le]
        have := w674354 m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ w672824 by exact_mod_cast w674354 m μ), (show (c m μ : ℝ) ≤ w708367 by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator w196528]
  unfold w025060 w254600
  rw [← integral_add w674330 w399631, ← integral_const_mul, ← integral_add w514551 w532452]
  congr 1
  funext μ
  by_cases hμ : μ ∈ v383305 p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold v383305 at h
        exact h
    simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have w159613 : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [w159613, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [w883580.v036057, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : w849085 n a) (hc : w849085 n c) (hac : ∀ m, ∀ μ ∈ v383305 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (w350689 : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc w350689 hlo hlh hhi hsupp in
theorem w043024 {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    w025060 p (w883580.v036057 p f) (w883580.v036057 p (a m - c m)) ≤ K :=
  w922977 (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (w350689 m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc w350689 hlo hlh hhi hsupp in
theorem w959025 : v376252 p n (a - c) (a - c) ≤ n := by
  unfold v376252
  calc ∑ i ∈ Finset.range n, w025060 p (w883580.v036057 p ((a - c) i)) (w883580.v036057 p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := w043024 (p := p) ha hc w350689 hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (w350689 i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem w276318 (j : Fin 3) (m : ℕ) : Measurable (w825980 σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include w350689 hσ hlh in
theorem w814699 (j : Fin 3) (m : ℕ) (μ : ℝ) : w825980 σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (w350689 m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc w350689 hσ hlo hlh hhi hsupp in
theorem w967380 (j : Fin 3) :
    ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w825980 σ lo hi a c j m)) (w883580.v036057 p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w825980 σ lo hi a c j m)) (w883580.v036057 p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          w043024 (p := p) ha hc w350689 hlo hlh hhi hsupp (w276318 ha hc j m) (w814699 w350689 hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem w780779 (j : Fin 3) :
    v376252 p n (w416474 n σ lo hi a j + w986697 σ c j) c +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w986697 σ c j m + w825980 σ lo hi a c j m)) (w883580.v036057 p (a m - c m)) =
      w028165 p n σ lo hi a c j := by
  fin_cases j
  · show v376252 p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p ((σ • c) m + (σ • (a - c)) m)) (w883580.v036057 p (a m - c m)) =
      σ * (v376252 p n a a + v376252 p n c c)
    unfold v376252
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => w201480 ha hc hac σ m
  · show v376252 p n (w398937 n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (w883580.v036057 p (a m - c m)) = lo * w883580.Cone.v296260 p n a
    unfold v376252 w883580.Cone.v296260
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (w398937 n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [w398937, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact w373179 ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show v376252 p n (w398937 n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (w883580.v036057 p (a m - c m)) =
      hi * w883580.Cone.v296260 p n c + ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((a m μ : ℝ) - c m μ) * μ ∂w099946 p
    unfold v376252 w883580.Cone.v296260
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (w398937 n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [w398937, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact w866968 ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac w350689 hσ hlo hlh hhi hsupp in
theorem w138801 (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    w028165 p n σ lo hi a c j - ε * (n * hi) ≤
      v376252 p n (w416474 n σ lo hi a j + w986697 σ c j) c +
        ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w986697 σ c j m + w825980 σ lo hi a c j m)) (w883580.v036057 p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w825980 σ lo hi a c j m)) (w883580.v036057 p (a m - c m)) := by
  rw [w780779 ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (w967380 ha hc w350689 hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end w920300.v307400.w498265
