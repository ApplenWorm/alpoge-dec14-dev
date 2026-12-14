module
public import P.M79343

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w835475
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w373634 (hW : w356041) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v))
    (hc : ∀ v, w849085 n (c v)) (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    w025060 p (w883580.v036057 p (w418272 N a c i)) (w868153 U) + w025060 p (w883580.v036057 p (w994188 N a c i)) (w868153 U) =
      ∑ v ∈ N, (w025060 p (w883580.v036057 p (a v i)) (w868153 U) + w025060 p (w883580.v036057 p (c v i)) (w868153 U)) := by
  have hA := w897255 hW ha hc hac (N := N)
  have hC := w156049 hW ha hc hac (N := N)
  have hγ := w943921 hU hUI
  have w990265 : w883580.v036057 p (w418272 N a c i) + w883580.v036057 p (w994188 N a c i) =
      ∑ v ∈ N, (w883580.v036057 p (a v i) + w883580.v036057 p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast w311632 ha hc hac i μ hμ
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  rw [w714753, w714753 (w883580.v036057 p (w994188 N a c i)), ← w298957 (w245290 (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (w245290 (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, w990265,
    w822238 hγ _ (fun v => (w245290 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (w245290 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w298957 (w245290 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (w245290 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, w714753, w714753 (w868153 U)]

theorem w281483 {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    w025060 p f (w868153 U) = w025060 p f' (w868153 U) := by
  unfold w025060
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : w868153 U μ = 0 := by
        simp only [w868153, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : w868153 U μ = 0 := by simp [w868153, hμ]
    simp [h0]

theorem w126410 {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : w485894 p f) (t : ℝ≥0) :
    w025060 p (f + t • w868153 U) (w868153 U) = w025060 p f (w868153 U) + t * w025060 p (w868153 U) (w868153 U) := by
  have hγ : w485894 p (w868153 U) := w485894.v011996.v371112 hU
  rw [w714753, w298957 hf (hγ.smul t) hγ, w714753 (w868153 U) f]
  congr 1
  unfold w025060
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem w821587 {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, w485894 p (f v)) (s : Finset ι) :
    w485894 p (∑ v ∈ s, f v) ∧ w025060 p (∑ v ∈ s, f v) (w868153 U) = ∑ v ∈ s, w025060 p (f v) (w868153 U) := by
  classical
  have hγ : w485894 p (w868153 U) := w485894.v011996.v371112 hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact w485894.const (p := p) 0, ?_⟩
    simp [w025060]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [w714753, w298957 (hf j) ih.1 hγ, w714753, w714753 (w868153 U), ih.2]

theorem w539625 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, w849085 n (a v))
    (hc : ∀ v, w849085 n (c v)) (hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < w441589 N (a - c) m μ) :
    w025060 p (w883580.v036057 p (w418272 N a c m)) (w868153 U) + ∑ v ∈ N, w025060 p (w883580.v036057 p (a v m)) (w868153 U) +
            2 * w025060 p (w868153 U) (w868153 U) =
      w025060 p (w883580.v036057 p (w994188 N a c m)) (w868153 U) + ∑ v ∈ N, w025060 p (w883580.v036057 p (c v m)) (w868153 U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * w025060 p (w868153 U) (w868153 U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with w976298
  have w743437 : MeasurableSet (v383305 p) := w003943
  have hcp : ∀ v, w485894 p (w883580.v036057 p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact w485894.v371112 ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ w743437
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : w868153 U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [w868153, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [w868153, hμ]
    simp [hz, w025060]
  obtain ⟨μ₀, w132734, hμ₀⟩ := h0
  have w437290 : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v w573381
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v w573381 μ hμ] at h
    rw [← h, add_comm]
  have w328243 : ∀ μ ∈ U, 0 < μ →
      ((w441589 N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have w573381 : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v w573381
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v w573381 μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl w573381, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, w976298, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold w441589 at hg' ⊢
    rw [hX] at hg' ⊢
    have w437185 : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ w437185.le, pos_of_mul_pos_right w437185 hpos.le⟩
  have hpos := (w328243 μ₀ w132734 hμ₀).2
  have w051968 : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have w514049 : (Θ : ℝ) ≤ Ω := by exact_mod_cast w051968
  have w650868 : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have w155282 : Θ ≤ Ω + 1 := w051968.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v w573381 => by rw [w437290 μ hμ hp v w573381]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, w976298,
      NNReal.coe_sum]
    ring
  have w190548 : ∀ μ ∈ U, 0 < μ → w883580.v036057 p (w418272 N a c m) μ =
      (∑ v ∈ N, w883580.v036057 p (c v m)) μ + ((Θ - 1) • w868153 U) μ := by
    intro μ hμ hp
    have w421663 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [w883580.v036057, w418272, Set.indicator_of_mem w421663, w868153, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (w328243 μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub w650868, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → w883580.v036057 p (w994188 N a c m) μ =
      (∑ v ∈ N, w883580.v036057 p (c v m)) μ + ((Ω + 1 - Θ) • w868153 U) μ := by
    intro μ hμ hp
    have w421663 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [w883580.v036057, w994188, Set.indicator_of_mem w421663, w868153, Set.indicator_of_mem hμ]
    have w044020 : w441589 N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (w328243 μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub w044020, hS μ hμ hp, (w328243 μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub w155282, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, w025060 p (w883580.v036057 p (a v m)) (w868153 U) = w025060 p (w883580.v036057 p (c v m)) (w868153 U) + ω v * w025060 p (w868153 U) (w868153 U) := by
    intro v w573381
    rw [← w126410 hU (hcp v) (ω v)]
    refine w281483 fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [w883580.v036057, Set.indicator_of_mem (hUI hμ), w868153, Set.indicator_of_mem hμ]
    exact w437290 μ hμ hp v w573381
  have hsum := w821587 (U := U) hU hcp N
  rw [w281483 (f' := (∑ v ∈ N, w883580.v036057 p (c v m)) + (Θ - 1) • w868153 U) w190548,
    w281483 (f' := (∑ v ∈ N, w883580.v036057 p (c v m)) + (Ω + 1 - Θ) • w868153 U) hCe, w126410 hU hsum.1, w126410 hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub w650868,
    NNReal.coe_sub w155282, NNReal.coe_add, hΘ, w976298, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end w883580.w835475
