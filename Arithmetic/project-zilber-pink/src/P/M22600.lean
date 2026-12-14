module
public import P.M80103
import P.M52070
import P.M21017

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w080701 w478601

def v383305 (p : ℕ) : Set ℝ := Set.Ioo 1 p
def w727035 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : Prop := w485894 p γ ∧ ∀ μ ∉ v383305 p, γ μ = 0
def w868153 (U : Set ℝ) : ℝ → ℝ≥0 := U.indicator Real.toNNReal
def w157580 (p : ℕ) : ℝ → ℝ≥0 := (v383305 p).indicator 1
def w025060 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ * γ' μ : ℝ) ∂w099946 p
def w254600 (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) : ℝ := ∫ μ, (γ μ : ℝ) ∂w099946 p
def w629832 (p : ℕ) [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : ℝ := ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂w099946 p

variable {p : ℕ} [Fact p.Prime] {γ γ' : ℝ → ℝ≥0} {U : Set ℝ} {η l : ℝ}
theorem w727035.v665726 : w727035 p 0 := ⟨w695525.w766684, fun _ _ => rfl⟩
theorem w727035.add (h : w727035 p γ) (h' : w727035 p γ') : w727035 p (γ + γ') :=
  ⟨h.1.add h'.1, fun μ hμ => by simp [h.2 μ hμ, h'.2 μ hμ]⟩
theorem w727035.smul (h : w727035 p γ) (c : ℝ≥0) : w727035 p (c • γ) :=
  ⟨h.1.smul c, fun μ hμ => by simp [h.2 μ hμ]⟩
theorem w727035.v121055 (h : w727035 p γ) (h' : Measurable γ') : w727035 p (γ - γ') :=
  ⟨h.1.v121055 h', fun μ hμ => by simp [h.2 μ hμ]⟩
theorem w727035.v078602 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (h : ∀ i ∈ s, w727035 p (f i)) :
    w727035 p (∑ i ∈ s, f i) :=
  ⟨w695525.w093637 fun i hi => (h i hi).1, fun μ hμ => by
    rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => (h i hi).2 μ hμ⟩
private theorem w644226 (h : w485894 p γ) (hU : MeasurableSet U) (hU' : U ⊆ v383305 p) :
    w727035 p (U.indicator γ) :=
  ⟨h.v371112 hU, fun _ hμ => Set.indicator_of_notMem (fun h'' => hμ (hU' h'')) _⟩
theorem w925589 : w727035 p (w157580 p) :=
  w644226 (U := v383305 p) w695525.w735187 measurableSet_Ioo le_rfl
theorem w516697 (h : w247121 η l ⊆ v383305 p) : w727035 p (w609296 η l) :=
  w644226 (U := w247121 η l) w695525.w735187 measurableSet_Ioo h
theorem w018765 (hU : MeasurableSet U) (h : U ⊆ v383305 p) : w727035 p (w868153 U) := w644226 w485894.v011996 hU h
theorem w978063 (h : w485894 p γ) (h' : w485894 p γ') :
    w629832 p γ γ' = w025060 p γ γ + w025060 p γ' γ' - 2 * w025060 p γ γ' :=
  w485894.w451501 w478601.w388431 h h'
theorem w298957 (h : w485894 p γ) (h' : w485894 p γ') {δ : ℝ → ℝ≥0} (hδ : w485894 p δ) :
    w025060 p δ (γ + γ') = w025060 p δ γ + w025060 p δ γ' := by
  simp only [w025060, Pi.add_apply, NNReal.coe_add, mul_add]
  exact integral_add (by simpa using (hδ.mul h).v425929 w478601.w388431)
    (by simpa using (hδ.mul h').v425929 w478601.w388431)
omit [Fact p.Prime] in
private theorem w665314 (h : w485894 p γ) (h' : w485894 p γ') :
    Integrable (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) (w099946 p) :=
  ((h.v554432 w478601.w388431).sub (h'.v554432 w478601.w388431)).integrable_sq
private theorem w616327 (h : w485894 p γ) (h' : w485894 p γ') {δ : ℝ → ℝ≥0} (hδ : w485894 p δ) :
    w629832 p γ γ' ≤ 2 * w629832 p γ δ + 2 * w629832 p δ γ' := by
  have w674330 := (w665314 h hδ).const_mul 2
  have w399631 := (w665314 hδ h').const_mul 2
  rw [w629832, w629832, w629832, ← integral_const_mul, ← integral_const_mul, ← integral_add w674330 w399631]
  refine integral_mono (w665314 h h') (w674330.add w399631) fun μ => ?_
  dsimp only
  nlinarith [sq_nonneg ((γ μ : ℝ) - 2 * δ μ + γ' μ)]
theorem w219428 (hp : 7 ≤ p) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (short : 5 * b < 6 * a) :
    ∃ η l, w080701.w478944 p η l ∧ lo η l = a ∧ v579514 η l = b := by
  have hs : 0 < 2 * a + b := by linarith
  have e1 : lo (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = a := by rw [lo]; field_simp; ring
  have e2 : v579514 (4 * (b - a) / (2 * a + b)) ((2 * a + b) / 3) = b := by rw [v579514]; field_simp; ring
  exact ⟨_, _, w811133 hp (div_pos (by linarith) hs) ((div_lt_iff₀ hs).2 (by linarith))
    (by linarith) (by rw [e1, e2]; exact ⟨ha, hb⟩), e1, e2⟩
private theorem w921749 (h : w727035 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ≥0, Continuous g ∧ w485894 p g ∧ w629832 p γ ((v383305 p).indicator g) ≤ ε := by
  have hL := h.1.v554432 w478601.w388431
  have hL2 : MemLp (fun μ => (γ μ : ℝ)) (ENNReal.ofReal 2) (w099946 p) := by simpa using hL
  obtain ⟨f, hf, w524057⟩ := hL2.exists_boundedContinuous_integral_rpow_sub_le two_pos hε
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hf
  have hf2 : MemLp f 2 (w099946 p) := by simpa using w524057
  refine ⟨fun μ => (f μ).toNNReal, continuous_real_toNNReal.comp f.continuous,
    ⟨(continuous_real_toNNReal.comp f.continuous).measurable, ‖f‖.toNNReal, ?_⟩,
    le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hL.sub hf2).integrable_sq
      (ae_of_all _ fun μ => ?_)) hf⟩
  · rintro _ ⟨μ, -, rfl⟩
    exact Real.toNNReal_le_toNNReal ((Real.le_norm_self _).trans (f.norm_coe_le_norm μ))
  · have h0 : (0 : ℝ) ≤ γ μ := (γ μ).2
    show ((γ μ : ℝ) - ((v383305 p).indicator (fun μ => (f μ).toNNReal) μ : ℝ≥0)) ^ 2 ≤
      ((γ μ : ℝ) - f μ) ^ 2
    by_cases hμ : μ ∈ v383305 p
    · rw [Set.indicator_of_mem hμ]
      rcases le_total 0 (f μ) with w029106 | w029106
      · rw [Real.coe_toNNReal _ w029106]
      · rw [Real.toNNReal_of_nonpos w029106, NNReal.coe_zero]; nlinarith
    · rw [Set.indicator_of_notMem hμ, h.2 μ hμ, NNReal.coe_zero]; nlinarith [sq_nonneg (f μ)]
theorem w334356 (hp : 7 ≤ p) (h : w727035 p γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (η l : Fin k → ℝ) (c : Fin k → ℝ≥0),
      (∀ i, w080701.w478944 p (η i) (l i) ∧ w247121 (η i) (l i) ⊆ v383305 p) ∧
      w629832 p γ (∑ i, c i • w609296 (η i) (l i)) < ε := by
  obtain ⟨g, w783857, hg, w167722⟩ := w921749 h (ε := ε / 4) (by positivity)
  obtain ⟨η, Λ, -, hW, hsub, w005232⟩ :=
    w957648 hp isOpen_Ioo subset_rfl w783857 hg (ε := ε / 4) (by positivity)
  let e := Λ.equivFin.symm
  refine ⟨Λ.card, fun _ => η, fun i => e i, fun i => g (lo η (e i)),
    fun i => ⟨hW.par _ (e i).2, hsub _ (e i).2⟩, ?_⟩
  have hs : ∑ i, g (lo η (e i)) • w609296 η (e i) = ∑ l ∈ Λ, g (lo η l) • w609296 η l := by
    rw [← Finset.sum_coe_sort Λ]; exact Fintype.sum_equiv e _ _ fun _ => rfl
  have w754823 : w629832 p ((v383305 p).indicator g) (∑ l ∈ Λ, g (lo η l) • w609296 η l) < ε / 4 := w005232
  have hS := w695525.w093637 fun l (_ : l ∈ Λ) => (w856684 (p := p) η l).smul (g (lo η l))
  rw [hs]
  linarith [w616327 (δ := (v383305 p).indicator g) h.1 hS (hg.v371112 measurableSet_Ioo)]
theorem w111322 (hp : 7 ≤ p) (hU : IsOpen U) (h : U ⊆ v383305 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ w695525.w733118 p η Λ ∧ (∀ l ∈ Λ, w247121 η l ⊆ U) ∧
      w629832 p (w868153 U) (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) < ε :=
  w957648 hp hU h continuous_real_toNNReal w485894.v011996 hε
omit [Fact p.Prime] in
private theorem w425019 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (on : ∀ l ∈ Λ, ∀ μ ∈ w247121 η l, f μ = F l μ)
    (off : ∀ μ, (∀ l ∈ Λ, μ ∉ w247121 η l) → f μ = 0) (μ : ℝ) :
    f μ = ∑ l ∈ Λ, F l μ * w609296 η l μ := by
  by_cases hμ : ∃ l ∈ Λ, μ ∈ w247121 η l
  · obtain ⟨l, hl, w353163⟩ := hμ
    rw [Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
      simp [w609296, Set.indicator_of_notMem fun h' =>
         e (w695525.w258770 h.w821279 hl' hl h' w353163)]]
    simp [w609296, w353163, on l hl μ w353163]
  · simp only [not_exists, not_and] at hμ
    rw [off μ hμ]
    exact (Finset.sum_eq_zero fun l hl => by simp [w609296, hμ l hl]).symm
omit [Fact p.Prime] in
private theorem w974417 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) (hl : l ∈ Λ) {μ : ℝ}
    (hμ : μ ∈ w247121 η l) :
    (w868153 (⋃ l ∈ Λ, w247121 η l) μ : ℝ) = μ := by
  have hP := h.par l hl
  have : 0 < lo η l := mul_pos (by linarith [hP.v596482]) (by linarith [hP.w173977])
  rw [w868153, Set.indicator_of_mem (Set.mem_iUnion₂.2 ⟨l, hl, hμ⟩)]
  exact Real.coe_toNNReal _ (by linarith [hμ.1])
private theorem w660117 {Λ : Finset ℝ} {μ : ℝ} (hμ : ∀ l ∈ Λ, μ ∉ w247121 η l) :
    w868153 (⋃ l ∈ Λ, w247121 η l) μ = 0 := by
  rw [w868153, Set.indicator_of_notMem]; simpa using hμ
omit [Fact p.Prime] in
private theorem w372446 (n : ℕ) :
    Integrable (fun μ => μ ^ n * (w609296 η l μ : ℝ)) (w099946 p) := by
  have : (fun μ => μ ^ n * (w609296 η l μ : ℝ)) = (w247121 η l).indicator (fun μ => μ ^ n) := by
    ext μ; by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]
  rw [this]; exact (integrable_indicator_iff (s := w247121 η l) measurableSet_Ioo).2 <|
    ((continuous_pow n).continuousOn.integrableOn_compact isCompact_Icc).mono_set
       Set.Ioo_subset_Icc_self
theorem w311936 {Λ : Finset ℝ} (h : w695525.w733118 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) :
    w025060 p (w868153 (⋃ l ∈ Λ, w247121 η l)) (w868153 (⋃ l ∈ Λ, w247121 η l)) =
      ∑ l ∈ Λ, (v579514 η l ^ 2 - lo η l ^ 2) / 2 ∧
    w254600 p (w868153 (⋃ l ∈ Λ, w247121 η l)) = ∑ l ∈ Λ, (v579514 η l - lo η l) ∧
    w629832 p (w868153 (⋃ l ∈ Λ, w247121 η l)) (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) ≤
      (η * lam) ^ 2 * (Λ.card * v489123 η) := by
  have hA (l : ℝ) := (w856684 (p := p) η l).v425929 w478601.w388431
  have key (n : ℕ) (hn : n ≠ 0) (μ : ℝ) := w425019 (F := fun _ μ => μ ^ n) h
    (f := fun μ => (w868153 (⋃ l ∈ Λ, w247121 η l) μ : ℝ) ^ n) (fun l hl μ hμ => by rw [w974417 h hl hμ])
    (fun μ hμ => by simp [w660117 hμ, hn]) μ
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun l hl => (w478944.w172837 (h.par l hl)).2.2.symm,
      ← integral_finsetSum _ fun l _ => w372446 2]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa [sq] using key 2 two_ne_zero μ)
  · rw [Finset.sum_congr rfl fun l hl => (w478944.w172837 (h.par l hl)).2.1.symm,
      ← integral_finsetSum _ fun l _ => by simpa using w372446 (p := p) (η := η) 1]
    exact integral_congr_ae (ae_of_all _ fun μ => by simpa using key 1 one_ne_zero μ)
  rw [w629832]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (integrable_finsetSum Λ fun l _ => (hA l).const_mul ((η * lam) ^ 2))
      (ae_of_all _ fun μ => ?_)).trans_eq ?_
  · beta_reduce
    by_cases hμ : ∃ l ∈ Λ, μ ∈ w247121 η l
    · obtain ⟨l, hl', hμ⟩ := hμ
      have hP := h.par l hl'
      obtain ⟨h1, h2⟩ := id hμ
      have w605702 := hl l hl'
      simp only [lo, v579514] at h1 h2 w605702
      have w670165 := mul_pos hP.w512593 (by linarith [hP.v596482] : (0 : ℝ) < l)
      have hle : l ≤ lam := by nlinarith [hP.w512593, hP.v596482]
      have := mul_le_mul_of_nonneg_left hle hP.w512593.le
      refine le_trans ?_ (Finset.single_le_sum (fun l _ => by positivity) hl')
      rw [w974417 h hl' hμ, w585685 h.w821279 _ hl' hμ, Real.coe_toNNReal (lo η l)
        (mul_pos (by linarith [hP.v596482]) (by linarith [hP.w173977])).le]
      simp only [w609296, Set.indicator_of_mem hμ, Pi.one_apply, NNReal.coe_one, mul_one]
      exact pow_le_pow_left₀ (by rw [lo]; linarith) (by rw [lo]; nlinarith) 2
    · simp only [not_exists, not_and] at hμ
      rw [w660117 hμ, w119406 _ hμ, NNReal.coe_zero, sub_zero, sq, mul_zero]
      exact Finset.sum_nonneg fun l _ => by positivity
  rw [integral_finsetSum _ fun l _ => (hA l).const_mul _, Finset.sum_congr rfl fun l hl' => by
    rw [integral_const_mul, (w478944.w172837 (h.par l hl')).1], Finset.sum_const, nsmul_eq_mul]
  ring
end w357961.w534253.w357961.w560388
