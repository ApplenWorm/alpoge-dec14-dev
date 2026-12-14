module
public import P.M12837
public import P.M47051

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

omit [Fact p.Prime] in
private theorem w574661 : IsFiniteMeasure (w099946 p) := by
  constructor
  unfold w099946
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem w105558 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : w369767 (v908891 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)}
    (hF : w999350 E₁ E₂ v L L') :
    v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (a m ⊓ c m)) (w868153 U) ≤
      w530770 (w628217.w220534 _ (w255659 S n a L ⊞₂ w255659 S n c L')) (w045069 S n N' U m E₁ E₂) := by
  have hb : w849085 n (w398937 (m + 1) (w868153 U)) := w383446 hW hU hUI (by omega)
  have he : w849085 n (w398937 m (w868153 U)) := w383446 hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ v383305 p, w398937 m (w868153 U) j μ ≤ w398937 (m + 1) (w868153 U) j μ ∧
      w398937 (m + 1) (w868153 U) (j + 1) μ ≤ w398937 m (w868153 U) j μ := by
    intro j μ _
    simp only [w398937]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, w025060 p (w883580.v036057 p (a j ⊓ c j))
      (w883580.v036057 p (w398937 (m + 1) (w868153 U) j - w398937 m (w868153 U) j)) =
        w025060 p (w883580.v036057 p (a m ⊓ c m)) (w868153 U) := by
    rw [Finset.sum_eq_single m]
    · simp [w398937, w643795.w533796 hUI]
    · intro j _ hj
      have h0 : w398937 (m + 1) (w868153 U) j - w398937 m (w868153 U) j = 0 := by
        simp only [w398937]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [w025060, w883580.v036057]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := w478053 S hW hU hUI hm hN' hE (w255659 S n a L ⊞₂ w255659 S n c L')
  have hl : ∀ w ∈ N', v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (a m ⊓ c m)) (w868153 U) ≤
      w530770 (w255659 S n a L ⊞₂ w255659 S n c L') (w372404 S n (w398937 (m + 1) (w868153 U)) (w398937 m (w868153 U)) E₁ E₂ w) := by
    intro w _
    have h := w566930 S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (a m ⊓ c m)) (w868153 U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (v376252 p n (a + c) (w398937 m (w868153 U)) + w025060 p (w883580.v036057 p (a m ⊓ c m)) (w868153 U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem w482076 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : w369767 (v908891 E₁ E₂)) (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (w262958 : ∀ i, MeasurableSet (U i)) (w563258 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = v383305 p) (hUI : ∀ i, U i ⊆ v383305 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) {v : OnePoint (ZMod p)} {L L' : w131897 → ZMod (p ^ n)}
    (hF : w999350 E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (w781501 n U A C q.1 q.2 : ℝ) *
        (v376252 p n (a + c) (w398937 q.1 (w868153 (U q.2))) + w025060 p (w883580.v036057 p (a q.1 ⊓ c q.1)) (w868153 (U q.2))) +
      v376252 p n (a + c) (w514563 n U A C) ≤
    w530770 (w628217.w220534 _ (w255659 S n a L ⊞₂ w255659 S n c L')) (w867630 S n N' U A C E₁ E₂) := by
  have hφ := w191251 hC w262958 w563258 hpos hUc hAC
  unfold w867630 w813137
  refine le_trans ?_ (w828581 _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (w667358 _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [w659468]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (w105558 S hW hN' hE (w262958 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [w628217.w528445]
    have h := w566930 S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m))
        (w883580.v036057 p (w514563 n U A C m - w514563 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [w025060, w883580.v036057]
    linarith

omit [Fact p.Prime] in
private theorem w855591 : ∀ᵐ μ : ℝ ∂(w099946 p), μ < (p : ℝ) := by
  unfold w099946
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem w108815 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (w099946 p) := by
  have := w574661 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [w855591 (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem w636272 {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (w099946 p)) :
    w025060 p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * w025060 p F (g k) := by
  unfold w025060
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem w372459 (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (w099946 p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (w099946 p)) :
    w025060 p F (fun μ => g μ + h μ) = w025060 p F g + w025060 p F h := by
  unfold w025060
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem w231739 {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (w868153 U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → w868153 U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [w868153, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [w868153, Set.indicator_of_notMem h]

private theorem w832268 (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (w262958 : ∀ i, MeasurableSet (U i)) (w563258 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = v383305 p) (hUI : ∀ i, U i ⊆ v383305 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (w781501 n U A C q.1 q.2 : ℝ) *
        (v376252 p n (a + c) (w398937 q.1 (w868153 (U q.2))) + w025060 p (w883580.v036057 p (a q.1 ⊓ c q.1)) (w868153 (U q.2))) +
      v376252 p n (a + c) (w514563 n U A C) =
    v376252 p n (a + c) C + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w626881 U (w781501 n U A C) m) := by
  classical
  set γ := w781501 n U A C with w228540
  have w743437 : MeasurableSet (v383305 p) := hUc ▸ MeasurableSet.iUnion w262958
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w708367, hBc⟩ := hc.2.1
  have hφ := w191251 hC w262958 w563258 hpos hUc hAC
  obtain ⟨w362152, w053975⟩ := hφ.2.1
  have w924496 : ∀ (f : ℝ → ℝ≥0) μ, w883580.v036057 p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have w671291 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (w883580.v036057 p f) := fun hf => hf.indicator w743437
  have hF : ∀ j, Measurable (w883580.v036057 p ((a + c) j)) ∧ ∀ μ, w883580.v036057 p ((a + c) j) μ ≤ w672824 + w708367 := fun j =>
    ⟨w671291 ((ha.1 j).add (hc.1 j)), fun μ => (w924496 _ μ).trans (add_le_add (w674354 j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (w883580.v036057 p (a m ⊓ c m)) ∧ ∀ μ, w883580.v036057 p (a m ⊓ c m) μ ≤ w672824 := fun m =>
    ⟨w671291 ((ha.1 m).inf (hc.1 m)), fun μ => (w924496 _ μ).trans (inf_le_left.trans (w674354 m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (w883580.v036057 p (w398937 q.1 (w868153 (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → w883580.v036057 p (w398937 q.1 (w868153 (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := w231739 (p := p) (w262958 q.2)
    refine ⟨w671291 ?_, fun μ hμ => (w924496 _ μ).trans ?_⟩
    · simp only [w398937]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [w398937]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have w303194 : ∀ j, w883580.v036057 p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * w883580.v036057 p (w398937 q.1 (w868153 (U q.2)) j) μ +
        w883580.v036057 p (w514563 n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ]
      rw [← w631372 w563258 hpos hUc hAC j μ, w098111, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [w398937, hjm, w626881, w228540]
      · simp [w398937, hjm]
    · simp [w883580.v036057, Set.indicator_of_notMem hμ]
  have w400209 : ∀ j, w025060 p (w883580.v036057 p ((a + c) j)) (w883580.v036057 p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        w025060 p (w883580.v036057 p ((a + c) j)) (w883580.v036057 p (w398937 q.1 (w868153 (U q.2)) j)) +
        w025060 p (w883580.v036057 p ((a + c) j)) (w883580.v036057 p (w514563 n U A C j)) := fun j => by
    rw [w303194 j, w372459, w636272]
    · exact fun q _ => w108815 (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine w108815 (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact w108815 (hF j).1 (w671291 (hφ.1 j)) (hF j).2 (B' := w362152)
        fun μ _ => (w924496 _ μ).trans (w053975 j μ)
  have w238992 : ∀ m, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w626881 U γ m) =
      ∑ i, (γ m i : ℝ) * w025060 p (w883580.v036057 p (a m ⊓ c m)) (w868153 (U i)) := fun m =>
    w636272 (p := p) Finset.univ (w883580.v036057 p (a m ⊓ c m)) (γ m) (fun i => w868153 (U i))
      fun i _ => w108815 (hF' m).1 (w231739 (p := p) (w262958 i)).1 (hF' m).2 (w231739 (p := p) (w262958 i)).2
  simp only [mul_add, Finset.sum_add_distrib, v376252, w400209, w238992, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * w025060 p (w883580.v036057 p (a q.1 ⊓ c q.1)) (w868153 (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem w835851 {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (w472162 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : w584984 p δ' f U) : ∃ B : ℝ≥0, ∀ μ, w868153 (v383305 p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ v383305 p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [w868153, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [w868153, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem w141520 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : w584984 p δ' (w459643 p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - w626881 U (w781501 n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := w060847 (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have w100693 : ∀ μ' ∈ v383305 p, w459643 p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [w459643, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have w624315 : ∀ μ' ∈ U i, w459643 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      w459643 p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : w459643 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (w781501 n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (w459643 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ w781501 n U A C m i := by
      unfold w781501
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have w252474 := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ w252474.le, ← w100693 μ' (hUI i μ'.2)]
      exact w624315 μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [w935134 hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have w036629 : ((A m μ - C m μ : ℝ≥0) : ℝ) = w459643 p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [w100693 μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [w036629]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem w401922 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (w472162 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : w584984 p δ' (w459643 p n A C ρ) U) (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a)
    (hc : w849085 n c) :
    ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w626881 U (w781501 n U A C) m) +
        δ' * √(n * w025060 p (w868153 (v383305 p)) (w868153 (v383305 p))) * √(v376252 p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := w060847 (A := A) (C := C) (n := n) hU
  have w743437 : MeasurableSet (v383305 p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨w269095, hBg⟩ := w835851 w472162 hU
  obtain ⟨w672824, w674354⟩ := ha.2.1
  obtain ⟨w418024, hBA⟩ := hA.2.1
  have w986558 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (w883580.v036057 p f) := fun hf => hf.indicator w743437
  have w761118 : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, w883580.v036057 p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (w868153 (v383305 p)) := measurable_real_toNNReal.indicator w743437
  have w247869 : ∀ f g : ℝ → ℝ≥0, 0 ≤ w025060 p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have w872091 : ∀ μ ∈ v383305 p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have w430034 : ∀ m ∈ Finset.range n,
      w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (A m - C m)) ≤
        w025060 p (w883580.v036057 p (a m ⊓ c m)) (w626881 U (w781501 n U A C) m) +
          δ' * (√(w025060 p (w883580.v036057 p (a m)) (w883580.v036057 p (a m))) * √(w025060 p (w868153 (v383305 p)) (w868153 (v383305 p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have w115941 : Measurable (w883580.v036057 p (a m ⊓ c m)) := w986558 ((ha.1 m).inf (hc.1 m))
    have w172889 : ∀ μ, w883580.v036057 p (a m ⊓ c m) μ ≤ w672824 := w761118 fun μ => inf_le_left.trans (w674354 m μ)
    have w150412 : Measurable (w883580.v036057 p (A m - C m)) := w986558 ((hA.1 m).sub (hC.1 m))
    have w320672 : ∀ μ, w883580.v036057 p (A m - C m) μ ≤ w418024 := w761118 fun μ => tsub_le_self.trans (hBA m μ)
    have w393884 : Measurable (w626881 U (w781501 n U A C) m) := w549638 hU.1 _ m
    have w368589 : ∀ μ, w626881 U (w781501 n U A C) m μ ≤ w418024 := fun μ =>
      (w139874 hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (w883580.v036057 p (a m)) := w986558 (ha.1 m)
    have hab : ∀ μ, w883580.v036057 p (a m) μ ≤ w672824 := w761118 (w674354 m)
    have w674330 := w108815 (p := p) w115941 w150412 w172889 fun μ _ => w320672 μ
    have w399631 := w108815 (p := p) w115941 w393884 w172889 fun μ _ => w368589 μ
    have w514551 := w108815 (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((w883580.v036057 p (a m ⊓ c m) μ : ℝ) * w883580.v036057 p (A m - C m) μ -
        w883580.v036057 p (a m ⊓ c m) μ * w626881 U (w781501 n U A C) m μ) ∂w099946 p ≤
        ∫ μ, δ' * ((w883580.v036057 p (a m) μ : ℝ) * w868153 (v383305 p) μ) ∂w099946 p := by
      refine integral_mono (w674330.sub w399631) (w514551.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ v383305 p
      · have hg := w141520 hU hAC hm hμ
        have hμ0 := w872091 μ hμ
        simp only [w883580.v036057, w868153, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * w626881 U (w781501 n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - w626881 U (w781501 n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [w883580.v036057, w868153, Set.indicator_of_notMem hμ]
    rw [integral_sub w674330 w399631, integral_const_mul] at key
    have w536946 : ∫ μ, (w883580.v036057 p (a m) μ : ℝ) * w868153 (v383305 p) μ ∂w099946 p ≤
        √(w025060 p (w883580.v036057 p (a m)) (w883580.v036057 p (a m))) * √(w025060 p (w868153 (v383305 p)) (w868153 (v383305 p))) := by
      have := w574661 (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (w883580.v036057 p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (w868153 (v383305 p) μ))
        (MemLp.of_bound (μ := w099946 p) ham.coe_nnreal_real.aestronglyMeasurable w672824
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := w099946 p) hgm.coe_nnreal_real.aestronglyMeasurable w269095
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [w025060, _root_.sq] using h
    have w415429 : w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (A m - C m)) -
        w025060 p (w883580.v036057 p (a m ⊓ c m)) (w626881 U (w781501 n U A C) m) ≤
        δ' * ∫ μ, (w883580.v036057 p (a m) μ : ℝ) * w868153 (v383305 p) μ ∂w099946 p := key
    nlinarith [mul_le_mul_of_nonneg_left w536946 w472162]
  have hsum := Finset.sum_le_sum w430034
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => w025060 p (w883580.v036057 p (a m)) (w883580.v036057 p (a m)) with w281082
  have w736210 : ∀ m, 0 ≤ G m := fun m => w247869 _ _
  have w156420 : v376252 p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (w736210 _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(v376252 p n a a) := by
    rw [w156420, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(w025060 p (w868153 (v383305 p)) (w868153 (v383305 p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 w472162
  nlinarith

theorem w223704 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), w584984 p δ' (w459643 p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), w849085 n a → w849085 n c → ∀ (v : OnePoint (ZMod p)) (L L' : w131897 → ZMod (p ^ n)),
        w999350 E₁ E₂ v L L' →
        v376252 p n (a + c) C + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (A m - C m)) -
            δ * (√(v376252 p n a a) + √(v376252 p n c c)) ≤
          w530770 (w628217.w220534 _ (w255659 S n a L ⊞₂ w255659 S n c L')) (w867630 S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * w025060 p (w868153 (v383305 p)) (w868153 (v383305 p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' w604623 w714458 ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := w060847 (A := A) (C := C) (n := n) hU
  have h1 := w482076 S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := w832268 (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := w401922 w604623.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right w714458 hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (v376252 p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (v376252 p n c c))]

end w883580.Cone.w307353
