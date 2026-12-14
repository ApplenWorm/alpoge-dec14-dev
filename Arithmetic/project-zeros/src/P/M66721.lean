module
public import P.M46995
public import P.M00577
public import P.M32328

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w506615
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857 w920300.w047857.w082010

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def w642689 (f : ℝ → ℝ≥0) : Prop := Measurable f ∧ ∃ B : ℝ≥0, ∀ μ, f μ ≤ B

theorem w263348 (x d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x + d) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * d ^ 2 := by
  have h1 : ε⁻¹ * (ε * x - d) ^ 2 = ε * x ^ 2 - 2 * x * d + ε⁻¹ * d ^ 2 := by
    field_simp
    ring
  have h2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * x - d))
  nlinarith

def w480399 (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (i : Fin (r + 1))
    (μ : ℝ) : ℝ :=
  ((μ.toNNReal * w322081 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * w047857.w687699 r i +
    ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)

omit [Fact p.Prime] in
theorem w605744 [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 =
      ∫ μ in v383305 p, ∑ i, w480399 (r := r) N ω c i μ ^ 2 ∂w099946 p := by
  simp only [bound, w480399, w883580.Cone.w975879, w883580.Cone.w398937, Nat.zero_lt_one, ite_true]

theorem w784021 (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ → ℝ≥0) {μ : ℝ}
    (hμ : 0 < μ) :
    |((μ.toNNReal * w322081 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
        ((μ.toNNReal * w322081 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤
      ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
  have h1 := w780836 N (fun v => ω v μ / μ.toNNReal) (fun v => ω' v μ / μ.toNNReal)
  simp only [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ hμ.le] at h1 ⊢
  rw [← mul_sub, abs_mul, abs_of_pos hμ]
  calc _ ≤ μ * ∑ v ∈ N, |(ω v μ : ℝ) / μ - ω' v μ / μ| := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hμ]
      field_simp

theorem w680920 (i : Fin (r + 1)) : |w047857.w687699 r i| ≤ (r : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [w047857.w687699]
  rw [abs_le]
  constructor <;> linarith

theorem w185913 (hW : w883580.w356041) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} {w352373 w708367 : OnePoint (ZMod p) → ℝ≥0} (hω : ∀ v μ, ω v μ ≤ w352373 v)
    (hc : ∀ v μ, c v μ ≤ w708367 v) (i : Fin (r + 1)) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    |w480399 (r := r) N ω c i μ| ≤
      ((p : ℝ) * w322081 N (fun _ => 0) + ∑ v ∈ N, (w352373 v : ℝ)) * r + ∑ v ∈ N, ((w708367 v : ℝ) + r * w352373 v) := by
  rw [hW.1 p] at hμ
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hg := w784021 N ω (fun _ _ => 0) hμ0
  simp only [zero_div, NNReal.coe_zero, sub_zero, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le,
    NNReal.abs_eq] at hg
  have hg' : ((μ.toNNReal * w322081 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤
      (p : ℝ) * w322081 N (fun _ => 0) + ∑ v ∈ N, (w352373 v : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
    have h1 := (abs_le.1 hg).2
    have h2 : μ * (w322081 N (fun _ => 0) : ℝ) ≤ p * w322081 N (fun _ => 0) :=
      mul_le_mul_of_nonneg_right hμ.2.le (NNReal.coe_nonneg _)
    have h3 : ∑ v ∈ N, (ω v μ : ℝ) ≤ ∑ v ∈ N, (w352373 v : ℝ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hω v μ
    linarith
  have hS0 : 0 ≤ ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) := by positivity
  have hS : ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) ≤ ∑ v ∈ N, ((w708367 v : ℝ) + r * w352373 v) :=
    Finset.sum_le_sum fun v _ => by
      have h1 : (c v μ : ℝ) ≤ w708367 v := by exact_mod_cast hc v μ
      have h2 : (ω v μ : ℝ) ≤ w352373 v := by exact_mod_cast hω v μ
      have h3 : (0 : ℝ) ≤ ω v μ := NNReal.coe_nonneg _
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
  have w712491 := w680920 i
  have hr : (r : ℝ) / 2 ≤ r := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  unfold w480399
  calc _ ≤ |((μ.toNNReal * w322081 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * w047857.w687699 r i| +
        |∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg hS0]
      exact add_le_add (mul_le_mul hg' (w712491.trans hr) (abs_nonneg _) (by positivity)) hS

omit [Fact p.Prime] in
theorem w762583 [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hω : ∀ v, Measurable (ω v)) (hc : ∀ v, Measurable (c v)) (i : Fin (r + 1)) :
    Measurable (w480399 (r := r) N ω c i) := by
  have hd : Measurable fun μ : ℝ => (w322081 N (fun v => ω v μ / μ.toNNReal) : ℝ) :=
    (w883580.Cone.w551565.w364148 N).measurable.comp
      (measurable_pi_iff.mpr fun v => (hω v).div measurable_real_toNNReal)
  unfold w480399
  simp only [NNReal.coe_mul]
  exact ((measurable_real_toNNReal.coe_nnreal_real.mul hd).mul_const _).add
    (Finset.measurable_sum _ fun v _ =>
      (hc v).coe_nnreal_real.add ((measurable_const.mul (hω v).coe_nnreal_real).div_const _))

omit [Fact p.Prime] in
theorem w898303 (hW : w883580.w356041) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ v383305 p, |f μ| ≤ C) : IntegrableOn f (v383305 p) (w099946 p) := by
  have : IsFiniteMeasure (w099946 p) := w357961.w560388.w478601.w059650
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => by
    rw [Real.norm_eq_abs]
    exact hC μ hμ

omit [Fact p.Prime] in
theorem w807053 (hW : w883580.w356041) {X Y : ℝ → ℝ≥0} (hX : w642689 X) (hY : w642689 Y) :
    IntegrableOn (fun μ => ((X μ : ℝ) - Y μ) ^ 2) (v383305 p) (w099946 p) := by
  obtain ⟨hXm, w554734, hBX⟩ := hX
  obtain ⟨w556062, w227202, w166854⟩ := hY
  refine w898303 hW ((hXm.coe_nnreal_real.sub w556062.coe_nnreal_real).pow_const 2)
    (C := ((w554734 : ℝ) + w227202) ^ 2) fun μ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (X μ : ℝ) ≤ w554734 := by exact_mod_cast hBX μ
  have h2 : (Y μ : ℝ) ≤ w227202 := by exact_mod_cast w166854 μ
  have h3 : (0 : ℝ) ≤ X μ := NNReal.coe_nonneg _
  have h4 : (0 : ℝ) ≤ Y μ := NNReal.coe_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

theorem w038848 (hW : w883580.w356041) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, w642689 (ω v)) (hc : ∀ v, w642689 (c v)) :
    IntegrableOn (fun μ => ∑ i, w480399 (r := r) N ω c i μ ^ 2) (v383305 p) (w099946 p) := by
  choose w352373 w489826 using fun v => (hω v).2
  choose w708367 hBc using fun v => (hc v).2
  have h : ∀ i, IntegrableOn (fun μ => w480399 (r := r) N ω c i μ ^ 2) (v383305 p) (w099946 p) := fun i =>
    w898303 hW ((w762583 N (fun v => (hω v).1) (fun v => (hc v).1) i).pow_const 2)
      fun μ hμ => by
        have h1 := w185913 hW N w489826 hBc i hμ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact (integrable_finsetSum _ fun i _ => h i : Integrable _ ((w099946 p).restrict (v383305 p)))

omit [Fact p.Prime] in
theorem w467574 [Fact p.Prime] (hW : w883580.w356041) (X Y : ℝ → ℝ≥0) :
    ∫ μ in v383305 p, ((X μ : ℝ) - Y μ) ^ 2 ∂w099946 p =
      w883580.Cone.w521941 p 1 (w883580.Cone.w398937 1 X) (w883580.Cone.w398937 1 Y) := by
  have hs : MeasurableSet (v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  simp only [w883580.Cone.w521941, Finset.sum_range_one, w883580.Cone.w398937, Nat.zero_lt_one, ite_true, w629832]
  rw [← integral_indicator hs]
  congr 1
  funext μ
  simp only [w883580.v036057, Set.indicator]
  split_ifs <;> simp

theorem w369729 (N : Finset (OnePoint (ZMod p))) (ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (i : Fin (r + 1)) {μ : ℝ} (hμ : 0 < μ) :
    (w480399 (r := r) N ω' c' i μ - w480399 (r := r) N ω c i μ) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
        ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
  have hg := w784021 N ω' ω hμ
  have w712491 := w680920 i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  set A := ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ|
  set C := ∑ v ∈ N, |(c v μ : ℝ) - c' v μ|
  have w671926 : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w819175 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgA : |((μ.toNNReal * w322081 N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
      ((μ.toNNReal * w322081 N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤ A := by
    refine hg.trans (le_of_eq (Finset.sum_congr rfl fun v _ => abs_sub_comm _ _))
  have hS : |∑ v ∈ N, (((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2))| ≤
      C + r / 2 * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) =
        -((c v μ : ℝ) - c' v μ) + -(r / 2 * ((ω v μ : ℝ) - ω' v μ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hD : |w480399 (r := r) N ω' c' i μ - w480399 (r := r) N ω c i μ| ≤ ((r : ℝ) + 1) * (A + C) := by
    unfold w480399
    rw [show ∀ a b x y : ℝ, (a * w047857.w687699 r i + x) - (b * w047857.w687699 r i + y) = (a - b) * w047857.w687699 r i + (x - y) by
      intros; ring, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul hgA w712491 (abs_nonneg _) w671926
    nlinarith
  have hsq : (A + C) ^ 2 ≤ N.card * ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 := by
    rw [show A + C = ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) from
      (Finset.sum_add_distrib).symm]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 ≤
      2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := sq_nonneg (|(ω v μ : ℝ) - ω' v μ| - |(c v μ : ℝ) - c' v μ|)
    rw [← sq_abs ((ω v μ : ℝ) - ω' v μ), ← sq_abs ((c v μ : ℝ) - c' v μ)]
    nlinarith
  have w750152 : (w480399 (r := r) N ω' c' i μ - w480399 (r := r) N ω c i μ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hN : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  calc _ ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := w750152
    _ ≤ ((r : ℝ) + 1) ^ 2 * (N.card * (2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left h2 hN)) (by positivity)
    _ = _ := by ring

theorem w122830 (hW : w883580.w356041) (N : Finset (OnePoint (ZMod p)))
    {ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, w642689 (ω v)) (hc : ∀ v, w642689 (c v))
    (w399353 : ∀ v, w642689 (ω' v)) (hc' : ∀ v, w642689 (c' v)) {δ : ℝ}
    (hdω : ∀ v, w883580.Cone.w521941 p 1 (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (ω' v)) ≤ δ)
    (hdc : ∀ v, w883580.Cone.w521941 p 1 (w883580.Cone.w398937 1 (c v)) (w883580.Cone.w398937 1 (c' v)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    bound p r N (fun v => w883580.Cone.w398937 1 (ω' v)) (fun v => w883580.Cone.w398937 1 (c' v)) 0 ≤
      (1 + ε) * bound p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 +
        (1 + ε⁻¹) * (4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 * δ) := by
  have hs : MeasurableSet (v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  rw [w605744, w605744]
  set M : ℝ := ((r : ℝ) + 1) ^ 3 * (2 * N.card) with hM
  have w646646 : 0 ≤ M := by positivity
  have hQi : ∀ v ∈ N, IntegrableOn (fun μ => ((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)
      (v383305 p) (w099946 p) := fun v _ => (w807053 hW (hω v) (w399353 v)).add (w807053 hW (hc v) (hc' v))
  have hQ : IntegrableOn (fun μ => ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))
      (v383305 p) (w099946 p) := (integrable_finsetSum _ hQi : Integrable _ ((w099946 p).restrict (v383305 p)))
  have hH := w038848 (r := r) hW N hω hc
  have w167635 : ∀ μ ∈ v383305 p, ∑ i, w480399 (r := r) N ω' c' i μ ^ 2 ≤
      (1 + ε) * ∑ i, w480399 (r := r) N ω c i μ ^ 2 +
        (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)) := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := by rw [hW.1 p] at hμ; linarith [hμ.1]
    have w513758 : 0 ≤ 1 + ε⁻¹ := by positivity
    calc ∑ i, w480399 (r := r) N ω' c' i μ ^ 2
        = ∑ i, (w480399 (r := r) N ω c i μ + (w480399 (r := r) N ω' c' i μ - w480399 (r := r) N ω c i μ)) ^ 2 := by
          simp only [add_sub_cancel]
      _ ≤ ∑ i, ((1 + ε) * w480399 (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * (w480399 (r := r) N ω' c' i μ - w480399 (r := r) N ω c i μ) ^ 2) :=
          Finset.sum_le_sum fun i _ => w263348 _ _ hε
      _ = (1 + ε) * ∑ i, w480399 (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * ∑ i, (w480399 (r := r) N ω' c' i μ - w480399 (r := r) N ω c i μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ w513758)
          calc _ ≤ ∑ _i : Fin (r + 1), ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
                ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) :=
                Finset.sum_le_sum fun i _ => w369729 N ω c ω' c' i hμ0
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
                push_cast
                ring
  have w837062 := w038848 (r := r) hW N w399353 hc'
  have hA : IntegrableOn (fun μ => (1 + ε) * ∑ i, w480399 (r := r) N ω c i μ ^ 2) (v383305 p) (w099946 p) :=
    Integrable.const_mul hH (1 + ε)
  have hB : IntegrableOn (fun μ => (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 +
      ((c v μ : ℝ) - c' v μ) ^ 2))) (v383305 p) (w099946 p) :=
    Integrable.const_mul (Integrable.const_mul hQ M) (1 + ε⁻¹)
  have hint := setIntegral_mono_on w837062 (Integrable.add hA hB) hs w167635
  simp only [Pi.add_apply] at hint
  rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hIQ : ∫ μ in v383305 p, ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) ∂w099946 p ≤
      N.card * (2 * δ) := by
    rw [integral_finsetSum _ hQi]
    calc _ ≤ ∑ _v ∈ N, 2 * δ := Finset.sum_le_sum fun v _ => by
          rw [integral_add (w807053 hW (hω v) (w399353 v)) (w807053 hW (hc v) (hc' v)),
            w467574 hW, w467574 hW]
          linarith [hdω v, hdc v]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have w513758 : 0 ≤ 1 + ε⁻¹ := by positivity
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIQ w646646) w513758)).trans (le_of_eq ?_))
  rw [hM]
  ring

end w920300.w506615
