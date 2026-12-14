module
public import P.M37276
public import P.M45975
public import P.M05955
public import P.M95172

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w724165

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

def w518974 (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem w738041 {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    c₀ m μ + w518974 N.card a₀ c₀ m μ + w518974 N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (w518974 N.card a₀ c₀ m μ : ℝ) ≤ μ := by
  have w532320 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have w578897 : (1 : ℝ) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  unfold w518974
  split_ifs with he
  · simp only [add_zero, NNReal.coe_zero]; exact ⟨hcle, h0.le⟩
  · obtain ⟨w110546, -⟩ := hd.resolve_left he
    have w800729 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ h0.le]
      have : μ / N.card + μ / N.card = 2 * μ / N.card := by ring
      linarith
    · rw [w800729]; exact div_le_self h0.le w578897

theorem w897255 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : w849085 n (w418272 N a c) := by
  have w743437 : MeasurableSet (v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose w672824 w674354 using fun v => (ha v).2.1
  choose w708367 hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * w672824 v + w708367 v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).add
      (w251014 ha hc m)).div_const 2) w743437
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w418272, w883580.v036057, Set.indicator_of_mem hμ]
      have hg := w433824 (N := N) (a - c) m (w083076 hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ w672824 v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (w674354 v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have w344415 : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ w672824 v + w708367 v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (w674354 v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have w874173 := Finset.sum_le_sum w344415
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ w672824 v := fun v _ => NNReal.coe_nonneg _
      have w122819 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      have w694113 : ∑ v ∈ N, (2 * (w672824 v : ℝ) + w708367 v) = 2 * ∑ v ∈ N, (w672824 v : ℝ) + ∑ v ∈ N, (w708367 v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have w033666 : ∑ v ∈ N, ((w672824 v : ℝ) + w708367 v) = ∑ v ∈ N, (w672824 v : ℝ) + ∑ v ∈ N, (w708367 v : ℝ) :=
        Finset.sum_add_distrib
      have w696009 := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (w708367 v)
      linarith
    · simp [w418272, w883580.v036057, hμ]
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w418272, w883580.v036057, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have w551031 := w574773 (N := N) ha hc m μ
      have h1 := le_abs_self ((w441589 N (a - c) (m + 1) μ : ℝ) - w441589 N (a - c) m μ)
      have h2 := neg_abs_le ((w441589 N (a - c) (m + 1) μ : ℝ) - w441589 N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · simp [w418272, w883580.v036057, hμ]
  · funext μ
    by_cases hμ : μ ∈ v383305 p
    · obtain ⟨hg, hz⟩ := w530538 (N := N) ha hc hm hμ
      simp [w418272, w883580.v036057, hμ, hg, hz]
    · simp [w418272, w883580.v036057, hμ]

theorem w156049 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : w849085 n (w994188 N a c) := by
  have w743437 : MeasurableSet (v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose w672824 w674354 using fun v => (ha v).2.1
  choose w708367 hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * w672824 v + w708367 v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).sub
      (w251014 ha hc m)).div_const 2) w743437
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w994188, w883580.v036057, Set.indicator_of_mem hμ]
      have hg := w433824 (N := N) (a - c) m (w083076 hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ w672824 v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (w674354 v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have w344415 : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ w672824 v + w708367 v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (w674354 v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have w874173 := Finset.sum_le_sum w344415
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ w672824 v := fun v _ => NNReal.coe_nonneg _
      have w122819 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [NNReal.coe_sub_def]
      push_cast
      have w694113 : ∑ v ∈ N, (2 * (w672824 v : ℝ) + w708367 v) = 2 * ∑ v ∈ N, (w672824 v : ℝ) + ∑ v ∈ N, (w708367 v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have w033666 : ∑ v ∈ N, ((w672824 v : ℝ) + w708367 v) = ∑ v ∈ N, (w672824 v : ℝ) + ∑ v ∈ N, (w708367 v : ℝ) :=
        Finset.sum_add_distrib
      have w696009 := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (w708367 v)
      have hS := Finset.sum_nonneg fun v (_ : v ∈ N) => add_nonneg (NNReal.coe_nonneg (a v m μ)) (NNReal.coe_nonneg (c v m μ))
      have hmax : max (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) - w441589 N (a - c) m μ) 0 ≤
          ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) :=
        max_le (by linarith [NNReal.coe_nonneg (w441589 N (a - c) m μ)]) hS
      linarith
    · simp [w994188, w883580.v036057, hμ]
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w994188, w883580.v036057, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have w551031 := w574773 (N := N) ha hc m μ
      have h1 := le_abs_self ((w441589 N (a - c) (m + 1) μ : ℝ) - w441589 N (a - c) m μ)
      have h2 := neg_abs_le ((w441589 N (a - c) (m + 1) μ : ℝ) - w441589 N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
      push_cast
      exact max_le_max (by linarith) le_rfl
    · simp [w994188, w883580.v036057, hμ]
  · funext μ
    by_cases hμ : μ ∈ v383305 p
    · obtain ⟨hg, hz⟩ := w530538 (N := N) ha hc hm hμ
      simp [w994188, w883580.v036057, hμ, hg, hz]
    · simp [w994188, w883580.v036057, hμ]

theorem w649752 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ v383305 p, w994188 N a c m μ ≤ w418272 N a c m μ ∧ w418272 N a c (m + 1) μ ≤ w994188 N a c m μ := by
  intro m μ hμ
  have hμ0 := (w083076 hμ).le
  have key : ∀ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) + ((a - c) v (m + 1) μ : ℝ) +
      ((a - c) v m μ : ℝ) ≤ (a v m μ : ℝ) + c v m μ := by
    intro v _
    obtain ⟨h1, h2⟩ := hac v m μ hμ
    obtain ⟨h3, -⟩ := hac v (m + 1) μ hμ
    simp only [Pi.sub_apply, NNReal.coe_sub h1, NNReal.coe_sub h3]
    have : (a v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast h2
    linarith
  have g1 := w433824 (N := N) (a - c) m hμ0
  have g2 := w433824 (N := N) (a - c) (m + 1) hμ0
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  simp only [w418272, w994188, w883580.v036057, Set.indicator_of_mem hμ]
  constructor
  · exact div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    apply le_tsub_of_add_le_right
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [Finset.sum_add_distrib]
    linarith

theorem w311632 (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ v383305 p, w418272 N a c m μ + w994188 N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intro m μ hμ
  have hg := w544224 (N := N) (a := a) (c := c) m (w083076 hμ).le
  simp only [w418272, w994188, w883580.v036057, Set.indicator_of_mem hμ]
  rw [← add_div, add_assoc, add_tsub_cancel_of_le hg, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem w580019 (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ v383305 p, w418272 N a c m μ - w994188 N a c m μ = w441589 N (a - c) m μ := by
  intro m μ hμ
  have hg := w544224 (N := N) (a := a) (c := c) m (w083076 hμ).le
  simp only [w418272, w994188, w883580.v036057, Set.indicator_of_mem hμ]
  have hle : (∑ v ∈ N, (a v m μ + c v m μ) - w441589 N (a - c) m μ) / 2 ≤
      (∑ v ∈ N, (a v m μ + c v m μ) + w441589 N (a - c) m μ) / 2 :=
    div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hg]
  push_cast; ring

theorem w382369 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    w441589 N d m μ ≤ w975879 N d m μ := by
  have h0 := w083076 hμ
  rw [← NNReal.coe_le_coe, w409176 d m h0, w975879, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
  exact mul_le_mul_of_nonneg_left (w883580.v589840.w707304 N _) h0.le

theorem w283802 (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(w441589 N d m μ : ℝ) - w441589 N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| := by
  rw [w441589, w441589, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m μ : ℝ) μ - d' v m μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m μ : ℝ) μ - d' v m μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => w895984 _ _ _)

theorem w661693 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, w849085 n (a' v)) →
      (∀ v, w849085 n (c' v)) → (∀ v i, ∀ μ ∈ v383305 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ v383305 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |w401640 p n N a' c' - w401640 p n N a c| ≤ K * δ ∧
        w521941 p n (w418272 N a' c') (w418272 N a c) ≤ K * δ ∧ w521941 p n (w994188 N a' c') (w994188 N a c) ≤ K * δ := by
  exact w166123.w661693 hW ha hc hac

theorem w694056 (hW : w356041) (ha : ∀ v, w849085 n (a v)) (hc : ∀ v, w849085 n (c v))
    (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    v376252 p n (w418272 N a c) (w418272 N a c) + v376252 p n (w994188 N a c) (w994188 N a c) + w401640 p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (w975879 N (a - c) m μ : ℝ) ^ 2) ∂w099946 p := by
  exact w166123.w694056 hW ha hc hac

theorem w943350 (hW : w356041) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : w849085 n a₀) (hc : w849085 n c₀)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    w401640 p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ v383305 p, w418272 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - w518974 N.card a₀ c₀ m μ) ∧
        w994188 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + w518974 N.card a₀ c₀ m μ) := by
  have w532320 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  refine ⟨?_, fun m μ hμ => ?_⟩
  · rw [w401640]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => setIntegral_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
    obtain ⟨h1, h2⟩ := w560695 (N := N) hk m (w083076 hμ) (hac m μ hμ).1 (hd m μ hμ)
    rw [h1, h2, sub_self]
  · have h0 := w083076 hμ
    obtain ⟨h1, -⟩ := w560695 (N := N) hk m h0 (hac m μ hμ).1 (hd m μ hμ)
    have hcle : (c₀ m μ : ℝ) ≤ a₀ m μ := by exact_mod_cast (hac m μ hμ).1
    simp only [w418272, w994188, w883580.v036057, Set.indicator_of_mem hμ, w518974]
    split_ifs at h1 ⊢ with he
    · have hg : w441589 N ((fun _ => a₀) - fun _ => c₀) m μ = 0 := by exact_mod_cast h1
      rw [hg, he]
      simp only [Finset.sum_const, nsmul_eq_mul, add_zero, tsub_zero]
      constructor <;> (rw [← NNReal.coe_inj]; push_cast; ring)
    · obtain ⟨w110546, w469865⟩ := (hd m μ hμ).resolve_left he
      have w453312 : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
        have := (div_le_iff₀ w532320).mp w110546; linarith
      have w800729 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
      have hle : μ.toNNReal / N.card ≤ a₀ m μ := by
        rw [← NNReal.coe_le_coe, w800729, div_le_iff₀ w532320]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      have hg : w441589 N ((fun _ => a₀) - fun _ => c₀) m μ ≤ ∑ v ∈ N, (a₀ m μ + c₀ m μ) := by
        rw [← NNReal.coe_le_coe, h1]; push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      constructor
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_add, h1, NNReal.coe_mul, NNReal.coe_sub hle, w800729]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_sub hg, h1, NNReal.coe_mul, NNReal.coe_add, w800729]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

theorem w305275 (hW : w356041) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : w849085 n a₀) (hc : w849085 n c₀)
    (hac : ∀ i, ∀ μ ∈ v383305 p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ v383305 p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    w849085 n (fun m => w883580.v036057 p (a₀ m - w518974 N.card a₀ c₀ m)) ∧
      w849085 n (fun m => w883580.v036057 p (c₀ m + w518974 N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ v383305 p, w883580.v036057 p (c₀ m + w518974 N.card a₀ c₀ m) μ ≤ w883580.v036057 p (a₀ m - w518974 N.card a₀ c₀ m) μ ∧
        w883580.v036057 p (a₀ (m + 1) - w518974 N.card a₀ c₀ (m + 1)) μ ≤ w883580.v036057 p (c₀ m + w518974 N.card a₀ c₀ m) μ := by
  have w743437 : MeasurableSet (v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have w387345 : ∀ m, Measurable (w518974 N.card a₀ c₀ m) := by
    intro m
    have hE : MeasurableSet {x | a₀ m x = c₀ m x} := by
      have : {x | a₀ m x = c₀ m x} = {x | a₀ m x ≤ c₀ m x} ∩ {x | c₀ m x ≤ a₀ m x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le (ha.1 m) (hc.1 m)).inter (measurableSet_le (hc.1 m) (ha.1 m))
    exact Measurable.ite hE measurable_const (measurable_real_toNNReal.div_const _)
  have facts : ∀ m, ∀ μ ∈ v383305 p, c₀ m μ + w518974 N.card a₀ c₀ m μ + w518974 N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (w518974 N.card a₀ c₀ m μ : ℝ) ≤ μ := fun m μ hμ =>
    w738041 (N := N) hk m (w083076 hμ) (hac m μ hμ).1 (hd m μ hμ)
  have hsa : ∀ m, ∀ μ ∈ v383305 p, w518974 N.card a₀ c₀ m μ ≤ a₀ m μ := fun m μ hμ =>
    le_trans (by simp only [add_assoc]; exact le_add_self.trans (add_le_add_right le_add_self _)) (facts m μ hμ).1
  have w789555 : ∀ m μ, w518974 N.card a₀ c₀ (m + 1) μ = 0 ∨
      w518974 N.card a₀ c₀ (m + 1) μ = μ.toNNReal / N.card := by
    intro m μ; unfold w518974; split_ifs <;> simp
  have w297365 : ∀ m μ, w518974 N.card a₀ c₀ m μ = 0 ∨ w518974 N.card a₀ c₀ m μ = μ.toNNReal / N.card := by
    intro m μ; unfold w518974; split_ifs <;> simp
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  refine ⟨⟨fun m => ((ha.1 m).sub (w387345 m)).indicator w743437, ⟨w672824, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => ((hc.1 m).add (w387345 m)).indicator w743437, ⟨w708367 + p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun m μ hμ => ?_⟩
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]; exact tsub_le_self.trans (w674354 m μ)
    · simp [w883580.v036057, hμ]
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have h1 := hsa m μ hμ
      have h2 := hsa (m + 1) μ hμ
      have hf := (facts m μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := ha.2.2.1 m μ
      rw [← NNReal.coe_le_coe, NNReal.coe_sub h1, NNReal.coe_sub h2]
      rw [← NNReal.coe_le_coe] at hf hi hst
      push_cast at hf hi hst
      rcases w789555 m μ with hs | hs <;> rcases w297365 m μ with hs' | hs' <;> rw [hs] <;> rw [hs'] at hf ⊢ <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [w883580.v036057, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [w883580.v036057, w518974, h1, h2]
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hs := (facts m μ hμ).2
      have hp : μ < p := by have := hμ; rw [hW.1 p] at this; exact this.2
      rw [← NNReal.coe_le_coe]; push_cast
      have := NNReal.coe_le_coe.mpr (hBc m μ)
      linarith
    · simp [w883580.v036057, hμ]
  · by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hf := (facts (m + 1) μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := hc.2.2.1 m μ
      rw [← NNReal.coe_le_coe] at hf hi hst ⊢
      push_cast at hf hi hst ⊢
      rcases w789555 m μ with hs | hs <;> rcases w297365 m μ with hs' | hs' <;> rw [hs] at hf ⊢ <;> rw [hs'] <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [w883580.v036057, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [w883580.v036057, w518974, h1, h2]
  · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    have h1 := hsa m μ hμ
    have h2 := hsa (m + 1) μ hμ
    have hf := (facts m μ hμ).1
    have hi := (hac m μ hμ).2
    refine ⟨le_tsub_of_add_le_right hf, ?_⟩
    exact tsub_le_self.trans (hi.trans le_self_add)

end w883580.Cone
