module
public import P.M68587
import P.M58306
import P.M85481

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w080701 w478601

def v383305 (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)
def w727035 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := w485894 p γ ∧ ∀ μ ∉ v383305 p, γ μ = 0
def w868153 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def w157580 (p : ℕ) : ℝ → ℝ≥0 := (v383305 p).indicator 1
def w025060 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂w099946 p
def w254600 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂w099946 p
def w629832 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂w099946 p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}

theorem w727035.v665726 : w727035 p 0 := ⟨w695525.w766684, fun _ _ => rfl⟩
theorem w727035.add (h : w727035 p γ) (h' : w727035 p γ') : w727035 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by rw [Pi.add_apply, h.2 μ hμ, h'.2 μ hμ, add_zero]⟩
theorem w727035.smul (h : w727035 p γ) (c : ℝ≥0) : w727035 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by rw [Pi.smul_apply, h.2 μ hμ, smul_zero]⟩
theorem w727035.v121055 (h : w727035 p γ) (h' : Measurable γ') : w727035 p (γ - γ') :=
  ⟨h.1.v121055 h', fun μ hμ => by rw [Pi.sub_apply, h.2 μ hμ, zero_tsub]⟩
theorem w727035.v078602 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, w727035 p (f i)) : w727035 p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => w727035.add) w727035.v665726 h
private theorem w644226 (h : w485894 p γ) (hU : MeasurableSet U) (hU' : U ⊆ v383305 p) : w727035 p (U.indicator γ) :=
  ⟨h.v371112 hU, fun _ hμ => Set.indicator_of_notMem (fun h => hμ (hU' h)) _⟩
theorem w925589 : w727035 p (w157580 p) := w644226 w695525.w735187 measurableSet_Ioo le_rfl
theorem w516697 (h : w247121 η l ⊆ v383305 p) : w727035 p (w609296 η l) := w644226 w695525.w735187 measurableSet_Ioo h
theorem w018765 (hU : MeasurableSet U) (h : U ⊆ v383305 p) : w727035 p (w868153 U) := w644226 w485894.v011996 hU h
theorem w978063 (h : w485894 p γ) (h' : w485894 p γ') : w629832 p γ γ' = w025060 p γ γ + w025060 p γ' γ' - 2 * w025060 p γ γ' :=
  h.w451501 w388431 h'
theorem w298957 (h : w485894 p γ) (h' : w485894 p γ') {δ : ℝ → ℝ≥0} (hδ : w485894 p δ) :
    w025060 p δ (γ + γ') = w025060 p δ γ + w025060 p δ γ' := by
  refine .trans ?_ (integral_add ((hδ.mul h).v425929 w388431) ((hδ.mul h').v425929 w388431))
  simp only [w025060, Pi.add_apply, NNReal.coe_add, mul_add]

omit [Fact p.Prime] in
private theorem w665314 (h : w485894 p γ) (h' : w485894 p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (w099946 p) :=
  ((h.v554432 w388431).sub (h'.v554432 w388431)).integrable_sq
private theorem w616327 (h : w485894 p γ) (h' : w485894 p γ') {δ : ℝ → ℝ≥0} (hδ : w485894 p δ) :
    w629832 p γ γ' ≤ 2 * w629832 p γ δ + 2 * w629832 p δ γ' := by
  have i₁ := (w665314 h hδ).const_mul 2
  have i₂ := (w665314 hδ h').const_mul 2
  rw [w629832, w629832, w629832, ← integral_const_mul, ← integral_const_mul, ← integral_add i₁ i₂]
  refine integral_mono (w665314 h h') (i₁.add i₂) fun μ => ?_
  simp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]

set_option linter.unusedSectionVars false in
theorem w219428 (hp : 7 ≤ p) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ p / 2) (short : 5 * b < 6 * a) :
    ∃ η l, w080701.w478944 p η l ∧ lo η l = a ∧ v579514 η l = b := by
  have pos : 0 < 2 * a + b := by linarith
  have w669983 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by
    rw [lo]
    field_simp
    ring
  have w535563 : v579514 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by
    rw [v579514]
    field_simp
    ring
  refine ⟨_, _, w811133 hp (div_pos (by linarith) pos) ?_ (by linarith) ⟨w669983.symm ▸ ha, w535563.symm ▸ hb⟩, w669983, w535563⟩
  rw [div_lt_iff₀ pos]
  linarith

private theorem w921749 (h : w727035 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ w485894 p g ∧ w629832 p γ ((v383305 p).indicator g) ≤ ε := by
  have two : ENNReal.ofReal 2 = 2 := by simp
  obtain ⟨f, close, mem⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le two_pos
    (two.symm ▸ h.1.v554432 (w388431 (p := p))) hε
  have cont : Continuous fun μ => (f μ).toNNReal := continuous_real_toNNReal.comp f.continuous
  have w740982 : w485894 p fun μ => (f μ).toNNReal := ⟨cont.measurable, ‖f‖.toNNReal, by
    rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal (f.apply_le_norm μ)⟩
  refine ⟨_, cont, w740982, le_trans ?_ close⟩
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine integral_mono (w665314 h.1 (w740982.v371112 measurableSet_Ioo))
    ((h.1.v554432 w388431).sub (two ▸ mem)).integrable_sq fun μ => ?_
  by_cases hμ : μ ∈ v383305 p
  · simp only [Set.indicator_of_mem hμ, Real.coe_toNNReal']
    rcases le_total (f μ) 0 with neg | pos
    · rw [max_eq_right neg]
      nlinarith [(γ μ).coe_nonneg]
    · rw [max_eq_left pos]
  · simp only [Set.indicator_of_notMem hμ, h.2 μ hμ, sub_self]
    simpa using sq_nonneg (f μ)

theorem w334356 (hp : 7 ≤ p) (h : w727035 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0), (∀ i, w080701.w478944 p (η i) (l i) ∧ w247121 (η i) (l i) ⊆ v383305 p) ∧
      w629832 p γ (∑ i, c i • w609296 (η i) (l i)) < ε := by
  obtain ⟨g, cont, w740982, close⟩ := w921749 h (ε := ε / 4) (by linarith)
  obtain ⟨η, Λ, -, w643579, sub, close'⟩ :=
    w957648 (U := v383305 p) hp isOpen_Ioo le_rfl cont w740982 (ε := ε / 4) (by linarith)
  refine ⟨Λ.card, fun _ => η, fun i => Λ.equivFin.symm i, fun i => g (lo η (Λ.equivFin.symm i)),
    fun i => ⟨w643579.par _ (Λ.equivFin.symm i).2, sub _ (Λ.equivFin.symm i).2⟩, ?_⟩
  rw [Λ.equivFin.symm.sum_comp fun l : Λ => g (lo η l) • w609296 η l,
    Finset.sum_coe_sort Λ fun l => g (lo η l) • w609296 η l]
  have := w616327 h.1 (w695525.w093637 (s := Λ) fun l _ => (w856684 η l).smul (g (lo η l)))
    (w740982.v371112 (I := v383305 p) measurableSet_Ioo)
  change w629832 p _ _ < _ at close'
  linarith

theorem w111322 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ v383305 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ w695525.w733118 p η Λ ∧ (∀ l ∈ Λ, w247121 η l ⊆ U) ∧
      w629832 p (w868153 U) (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) < ε :=
  w957648 hp hU h continuous_real_toNNReal w485894.v011996 hε

omit [Fact p.Prime] in
private theorem w425019 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ w247121 η l, f μ = F l μ) (off : ∀ μ, (∀ l ∈ Λ, μ ∉ w247121 η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * w609296 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ w247121 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    rw [on l hl μ hμ, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [w609296, Set.indicator_of_notMem fun hμ' => e (w695525.w258770 h.w821279 hl' hl hμ' hμ)]]
    simp [w609296, hμ]
  · rw [off μ fun l hl h => hμ ⟨l, hl, h⟩]
    exact (Finset.sum_eq_zero fun l hl => by simp [w609296, Set.indicator_of_notMem fun h => hμ ⟨l, hl, h⟩]).symm
private theorem w974417 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) (hl : l ∈ Λ) {μ : ℝ} (hμ : μ ∈ w247121 η l) :
    (w868153 (⋃ l ∈ Λ, w247121 η l) μ : ℝ) = μ := by
  rw [w868153, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩),
    Real.coe_toNNReal _ (zero_le_one.trans ((h.par l hl).w008915 hμ).1)]
private theorem w660117 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ w247121 η l) :
    w868153 (⋃ l ∈ Λ, w247121 η l) μ = 0 := Set.indicator_of_notMem (by simpa using hμ) _
omit [Fact p.Prime] in
private theorem w372446 (n : ℕ) : Integrable (fun μ => μ ^ n * (w609296 η l μ : ℝ)) (w099946 p) := by
  have : (fun μ => μ ^ n * (w609296 η l μ : ℝ)) = (w247121 η l).indicator fun μ => μ ^ n := by
    funext μ
    by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
  rw [this, w247121, integrable_indicator_iff measurableSet_Ioo]
  exact (continuous_pow n).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

theorem w311936 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) :
    w025060 p (w868153 (⋃ l ∈ Λ, w247121 η l)) (w868153 (⋃ l ∈ Λ, w247121 η l)) = ∑ l ∈ Λ, (v579514 η l ^ 2 - lo η l ^ 2) / 2 ∧
    w254600 p (w868153 (⋃ l ∈ Λ, w247121 η l)) = ∑ l ∈ Λ, (v579514 η l - lo η l) ∧
    w629832 p (w868153 (⋃ l ∈ Λ, w247121 η l)) (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) ≤ (η * lam) ^ 2 * (Λ.card * v489123 η) := by
  refine ⟨?_, ?_, ?_⟩
  · have parts := w425019 h (f := fun μ => w868153 (⋃ l ∈ Λ, w247121 η l) μ * w868153 (⋃ l ∈ Λ, w247121 η l) μ)
      (F := fun _ μ => μ ^ 2) (fun l hl μ hμ => by rw [w974417 h hl hμ, sq]) fun μ hμ => by
        simp [w660117 hμ]
    rw [w025060, funext parts, integral_finsetSum _ fun l _ => w372446 2]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).w172837.2.2
  · have parts := w425019 h (f := fun μ => w868153 (⋃ l ∈ Λ, w247121 η l) μ) (F := fun _ μ => μ)
      (fun l hl μ hμ => w974417 h hl hμ) fun μ hμ => by simp [w660117 hμ]
    rw [w254600, funext parts, integral_finsetSum _ fun l _ => by simpa using w372446 1]
    exact Finset.sum_congr rfl fun l hl => (h.par l hl).w172837.2.1
  · have int : ∀ l ∈ Λ, Integrable (fun μ => (η * lam) ^ 2 * (w609296 η l μ : ℝ)) (w099946 p) := fun l _ =>
      ((w856684 η l).v425929 w388431).const_mul _
    have total : ∫ μ, ∑ l ∈ Λ, (η * lam) ^ 2 * (w609296 η l μ : ℝ) ∂w099946 p = (η * lam) ^ 2 * (Λ.card * v489123 η) := by
      rw [integral_finsetSum _ int, Finset.sum_congr rfl fun l hl => by
        rw [integral_const_mul, (h.par l hl).w172837.1], Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    rw [← total]
    refine integral_mono_of_nonneg (.of_forall fun μ => sq_nonneg _) (integrable_finsetSum _ int)
      (.of_forall fun μ => ?_)
    have parts := w425019 h (F := fun l μ => (μ - (lo η l).toNNReal) ^ 2)
      (f := fun μ => (w868153 (⋃ l ∈ Λ, w247121 η l) μ - (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) μ) ^ 2)
      (fun l hl μ hμ => by rw [w974417 h hl hμ, w585685 h.w821279 (fun l => (lo η l).toNNReal) hl hμ])
      (fun μ hμ => by simp [w660117 hμ, w119406 (fun l => (lo η l).toNNReal) hμ]) μ
    refine parts.trans_le (Finset.sum_le_sum fun l mem => ?_)
    by_cases hμ : μ ∈ w247121 η l
    · obtain ⟨-, w512593, w173977, w079641, -⟩ := h.par l mem
      have top := hl l mem
      obtain ⟨low, high⟩ := hμ
      rw [Real.coe_toNNReal (lo η l) (mul_nonneg (by linarith) (by linarith))]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (NNReal.coe_nonneg _)
      all_goals
        rw [v579514] at top high
        rw [lo] at low ⊢
        have : η * l ≤ η * lam := mul_le_mul_of_nonneg_left (by nlinarith) w512593.le
        nlinarith
    · simp [w609296, hμ]

end w357961.w560388
