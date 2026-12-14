module
public import P.M14197
public import P.M40322
public import P.M70872

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580

namespace w825613

theorem w296819 {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ w742702 γ om i := by
  unfold w742702
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem w605602 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : w136937 e om i ≤ w321511 γ e om i := by
  have h := w296819 (γ := γ) hom i
  unfold w136937 w321511
  exact max_le_max (by linarith) le_rfl

theorem w769478 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : w321511 γ e om (i + 1) ≤ w321511 γ e om i := by
  have h1 : w742702 γ om (i + 1) = om i := by simp [w742702]
  have h := w296819 (γ := γ) hom i
  unfold w321511
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem w675206 {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : w136937 e om (i + 1) ≤ w136937 e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold w136937
  exact max_le_max (by linarith) le_rfl

theorem w337188 {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : w321511 γ e om i = 0 := by
  have h1 : w742702 γ om i = 0 := by
    have w802658 : i ≠ 0 := by omega
    simp only [w742702, w802658, ↓reduceIte]
    exact hz _ (by omega)
  unfold w321511
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem w465433 {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : w136937 e om i = 0 := by
  unfold w136937
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem w346709 {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (w819175 : 0 ≤ C) (i : ℕ) :
    w321511 γ e om i ≤ C + 1 := by
  have hp : w742702 γ om i ≤ C + 1 := by
    unfold w742702
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold w321511
  exact max_le (by linarith) (by linarith)

theorem w623146 {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (w819175 : 0 ≤ C) (i : ℕ) :
    w136937 e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold w136937
  exact max_le (by linarith) (by linarith)

theorem w011464 (γ e : ℝ) (N : ℕ) : v872073 γ e (N + 1) = v384309 γ e (v872073 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem w175865 {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → v872073 γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : v872073 γ e (r + 1) i = 0 := by
  rw [w011464]
  unfold v384309
  rw [w337188 he hz hi, w465433 he hz (by omega)]
  norm_num

end w825613

theorem w608685 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((v872073 γ e N i μ : ℝ≥0) : ℝ) = w825613.v872073 (γ μ) e N i :=
  Real.coe_toNNReal _ (w825613.w536109 _ _ _ _)

theorem w997396 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((v872073 γ e N j μ : ℝ≥0) : ℝ)) = w825613.v872073 (γ μ) e N := by
  funext j
  exact w608685 γ e N j μ

theorem w860415 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    w321511 γ e (v872073 γ e N) = fun i μ => (w825613.w321511 (γ μ) e (w825613.v872073 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (w825613.w321511 (γ μ) e (fun j => ((v872073 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [w997396]

theorem w546416 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    w136937 e (v872073 γ e N) = fun i μ => (w825613.w136937 e (w825613.v872073 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (w825613.w136937 e (fun j => ((v872073 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [w997396]

theorem w328801 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((w321511 γ e (v872073 γ e N) i μ : ℝ≥0) : ℝ) = w825613.w321511 (γ μ) e (w825613.v872073 (γ μ) e N) i := by
  rw [w860415]
  exact Real.coe_toNNReal _ (by unfold w825613.w321511; exact le_max_right _ _)

theorem w560265 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((w136937 e (v872073 γ e N) i μ : ℝ≥0) : ℝ) = w825613.w136937 e (w825613.v872073 (γ μ) e N) i := by
  rw [w546416]
  exact Real.coe_toNNReal _ (by unfold w825613.w136937; exact le_max_right _ _)

theorem w466351 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (w321511 γ e (v872073 γ e N) i μ + w136937 e (v872073 γ e N) i μ) / 2) = v872073 γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, w328801, w560265, w608685, w825613.w011464]
  simp [w825613.v384309]

theorem w659204 (γ : ℝ → ℝ) (e : ℝ) : v872073 γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem w880348 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    w136937 e (v872073 γ e N) ≤ w321511 γ e (v872073 γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, w328801, w560265]
  exact w825613.w605602 (w825613.w333601 he N) i

theorem w700006 {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    w849085 n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem w554430 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => w825613.w321511 (γ μ) e (w825613.v872073 (γ μ) e N) i := by
  have hr := fun j => w825613.w879959 hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [w825613.w321511, w825613.w742702, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [w825613.w321511, w825613.w742702, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem w919056 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => w825613.w136937 e (w825613.v872073 (γ μ) e N) i := by
  have hr := fun j => w825613.w879959 hγ e N j
  simp only [w825613.w136937]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem w319568 {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, v872073 γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → w825613.v872073 (γ μ) e r j = 0 := by
  intro j hj
  rw [← w608685, hz j hj μ, NNReal.coe_zero]

theorem w850905 {γ : ℝ → ℝ} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, v872073 γ e r i μ = 0) : w849085 n (w321511 γ e (v872073 γ e r)) := by
  rw [w860415]
  exact w700006 (C := r / 4 + 1) (fun i => w554430 w418518 e r i)
    (fun i μ => w825613.w346709 (fun j => w825613.w948347 (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => w825613.w769478 (w825613.w333601 he r) i)
    (fun μ i hi => w825613.w337188 he (w319568 hz μ) (by omega))

theorem w661527 {γ : ℝ → ℝ} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, v872073 γ e r i μ = 0) : w849085 n (w136937 e (v872073 γ e r)) := by
  rw [w546416]
  exact w700006 (C := r / 4 + 1) (fun i => w919056 w418518 e r i)
    (fun i μ => w825613.w623146 (fun j => w825613.w948347 (hγ μ) he r j) he (by positivity) i)
    (fun μ i => w825613.w675206 (w825613.w333601 he r) i)
    (fun μ i hi => w825613.w465433 he (w319568 hz μ) (by omega))

theorem w457645 {γ : ℝ → ℝ} (w418518 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → w825613.v872073 (γ μ) e N j = 0) : w849085 n (v872073 γ e N) :=
  w700006 (C := N / 4) (fun i => w825613.w879959 w418518 e N i)
    (fun i μ => w825613.w948347 (hγ μ) he N i)
    (fun μ i => w825613.w333601 he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem w952572 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, v872073 γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → w825613.v872073 (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact w825613.w175865 he (w319568 (hz r (by omega)) μ) hj

end w883580
