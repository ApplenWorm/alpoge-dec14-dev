module
public import P.M51666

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

def w459643 (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (v383305 p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (v383305 p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def w867630 (S : w911996 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : w131897 → ZMod (p ^ n)) : w250134 p W.M :=
  w813137 S n N' U (w781501 n U A C) (w514563 n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem w383446 (hW : w356041) {V : Set ℝ} (hV : MeasurableSet V) (w922893 : V ⊆ v383305 p) {j : ℕ}
    (hj : j ≤ n) : w849085 n (w398937 j (w868153 V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [w398937]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [w398937]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := w922893 hμ
        rw [hW.1 p] at h
        simp only [w868153, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [w868153, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [w398937]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [w398937]
    rw [if_neg (by omega)]

theorem w060847 {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : w584984 p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ v383305 p) ∧ ∀ m, n ≤ m → w781501 n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, w971163, hsub⟩ := hlo i
    exact lt_of_lt_of_le w971163 (hsub hμ).1
  · funext i
    simp [w781501, not_lt.2 hm]

omit [Fintype J] in
theorem w288900 (hW : w356041) (hA : w849085 n A) (hC : w849085 n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (w459643 p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |w459643 p n A C ρ k μ| ≤ B := by
  have w743437 : MeasurableSet (v383305 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨w418024, hBA⟩ := hA.2.1
  obtain ⟨w748115, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [w459643, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) w743437,
      w418024 + w748115, fun μ => ?_⟩
    by_cases hμ : μ ∈ v383305 p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ w418024 := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ w748115 := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have w918091 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [w459643, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real w743437, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ v383305 p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem w256897 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : w584984 p δ' (w459643 p n A C ρ) U) : (w867630 S n N' U A C E₁ E₂).w106031 := by
  obtain ⟨hpos, hUI, hγ⟩ := w060847 (A := A) (C := C) (n := n) hU
  exact (w334891 S hW hN' hE hU.1 hU.2.1 hUI (w781501 n U A C) hγ
    (w191251 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem w274883 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : w584984 p δ' (w459643 p n A C ρ) U) :
    ∀ s : OnePoint (w702044 p), v050344 (v908891 E₁ E₂) ((w867630 S n N' U A C E₁ E₂).v892529 s) := by
  obtain ⟨hpos, hUI, hγ⟩ := w060847 (A := A) (C := C) (n := n) hU
  exact (w334891 S hW hN' hE hU.1 hU.2.1 hUI (w781501 n U A C) hγ
    (w191251 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem w506965 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : w584984 p δ' (w459643 p n A C ρ) U) :
    ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) (w867630 S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := w060847 (A := A) (C := C) (n := n) hU
  have hφ := w191251 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have w833458 : ∀ {b e : ℕ → ℝ → ℝ≥0}, w849085 n b → w849085 n e → ∀ w,
      0 ≤ w530770 u (w372404 S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (w418397 (p := p) hE w).1
    simp only [w372404, w501155]
    have h1 := w086207 S hb (w369767.v206528 hl) hu
    have h2 := w086207 S he (w369767.snd hl) hu
    rw [w044525] at h1 h2
    linarith [w828581 u (w255659 S n b (w339665 E₁ E₂ w)) (w255659 S n e (w734374 E₁ E₂ w))]
  unfold w867630 w813137
  refine le_trans ?_ (w828581 _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (w667358 _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [w659468]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := w478053 S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => w833458 ?_ ?_ w)) hg
    · exact w383446 hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact w383446 hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [w628217.w528445]
    exact w833458 hφ hφ _

theorem w751345 {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → w628217 Λ M) : (w381257 t ξ).v593690 ≤ ∑ i ∈ t, (ξ i).v593690 := by
  have h0 : (0 : w628217 Λ M).v593690 = 0 := by
    rw [← w903466.v720974 (0 : w628217 Λ M), w628217.w366098]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : w628217 Λ M).v593690 ≤ (l.map fun i => (ξ i).v593690).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (w628217.w590836 _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem w218551 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : w584984 p δ' (w459643 p n A C ρ) U) :
    (w867630 S n N' U A C E₁ E₂).v201174 ≤ ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := by
  classical
  haveI hfm : IsFiniteMeasure (w099946 p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold w099946
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := w060847 (A := A) (C := C) (n := n) hU
  have w743437 : MeasurableSet (v383305 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (w045069 S n N' (U q.2) q.1 E₁ E₂).w106031 :=
    fun q hq => w050858 S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have w105040 : (w867630 S n N' U A C E₁ E₂).v593690 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (w781501 n U A C q.1 q.2 : ENNReal) * (w045069 S n N' (U q.2) q.1 E₁ E₂).v593690 := by
    unfold w867630 w813137
    refine (w628217.w590836 _ _).trans ?_
    rw [w628217.w060490, add_zero]
    exact (w751345 _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => w628217.w366098 _ _))
  have w713276 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (w781501 n U A C q.1 q.2 : ENNReal) * (w045069 S n N' (U q.2) q.1 E₁ E₂).v593690 ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (w867630 S n N' U A C E₁ E₂).v201174 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (w781501 n U A C q.1 q.2 : ℝ) * (w045069 S n N' (U q.2) q.1 E₁ E₂).v201174 := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 w713276) w105040
    rw [ENNReal.toReal_sum w713276] at h
    simpa only [w628217.v201174, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (w781501 n U A C q.1 q.2 : ℝ) * (w045069 S n N' (U q.2) q.1 E₁ E₂).v201174 ≤
        (w781501 n U A C q.1 q.2 : ℝ) * w025060 p (w868153 (U q.2)) (w868153 (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := w154767 S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have w589142 : 0 ≤ w025060 p (w868153 (U q.2)) (w868153 (U q.2)) := by
      unfold w025060
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have w152636 : ∀ i μ, (w868153 (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [w868153, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [w868153, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (w781501 n U A C m i : ℝ) * w025060 p (w868153 (U i)) (w868153 (U i)) ≤
      ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (w868153 (U i) μ : ℝ) * w868153 (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (w781501 n U A C m i : ℝ) * ((w868153 (U i) μ : ℝ) * w868153 (U i) μ)) (w099946 p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (w152636 i μ) (w152636 i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have w167635 : ∀ μ, ∑ i, (w781501 n U A C m i : ℝ) * ((w868153 (U i) μ : ℝ) * w868153 (U i) μ) =
        (w626881 U (w781501 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold w626881
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [w868153, Set.indicator_of_mem hμ]
        ring
      · simp [w868153, Set.indicator_of_notMem hμ]
    have w579418 : ∀ μ, μ ∉ v383305 p → (w626881 U (w781501 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [w939184 _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨w418024, hBA⟩ := hA.2.1
    obtain ⟨w748115, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (w626881 U (w781501 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (w099946 p) := by
      refine Integrable.of_bound (((w549638 hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((w418024 : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ v383305 p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := w139874 (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (w626881 U (w781501 n U A C) m μ : ℝ) ≤ w418024 := by
          have : w626881 U (w781501 n U A C) m μ ≤ w418024 := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [w579418 μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (v383305 p) (w099946 p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((w099946 p).restrict (v383305 p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((w418024 : ℝ) + w748115) * p) ((ae_restrict_iff' w743437).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ w418024 := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ w748115 := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have w918091 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ w418024 + w748115 := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (w781501 n U A C m i : ℝ) * w025060 p (w868153 (U i)) (w868153 (U i))
        = ∫ μ, ∑ i, (w781501 n U A C m i : ℝ) * ((w868153 (U i) μ : ℝ) * w868153 (U i) μ) ∂w099946 p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (w626881 U (w781501 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂w099946 p :=
          integral_congr_ae (ae_of_all _ w167635)
      _ = ∫ μ in v383305 p, (w626881 U (w781501 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂w099946 p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero w579418).symm
      _ ≤ ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int w743437 fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := w139874 (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (w626881 U (w781501 n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (w867630 S n N' U A C E₁ E₂).v201174
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (w781501 n U A C q.1 q.2 : ℝ) * (w045069 S n N' (U q.2) q.1 E₁ E₂).v201174 := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (w781501 n U A C q.1 q.2 : ℝ) * w025060 p (w868153 (U q.2)) (w868153 (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (w781501 n U A C m i : ℝ) * w025060 p (w868153 (U i)) (w868153 (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p :=
          Finset.sum_le_sum fun m _ => h3 m

end w883580.Cone.w307353
