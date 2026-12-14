module
public import P.M96760

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w883580
namespace w742362

theorem w705560 {S : Set ℝ} (hS : MeasurableSet S) {A : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ α, Measurable (f α)) {P₁ Q₁ P₂ Q₂ : ℝ} (u U v V : ℕ → ℝ) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (w740920 : P₁ ≤ Q₁) (w501043 : P₂ ≤ Q₂) (hu : ∀ α < A, 0 < u α ∧ u α ≤ U α)
    (w573381 : ∀ α < A, 0 < v α ∧ v α ≤ V α)
    (hnn : ∀ α < A, ∀ μ ∈ S, 0 ≤ f α μ)
    (h1 : ∀ α < A, ∀ μ ∈ S, f α μ ≤ (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)
    (h2 : ∀ μ ∈ S, ∑ α ∈ Finset.range A, f α μ ≤ (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
        (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :
    ∑ α ∈ Finset.range A, ∫ μ in S, f α μ ≤ (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) +
      ∑ α ∈ Finset.range A, ((Real.log (U α) - Real.log (u α)) + (Real.log (V α) - Real.log (v α))) := by
  have hi : ∀ α ∈ Finset.range A, Integrable (fun μ => (Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := fun α hα =>
    (w567834 (hu α (Finset.mem_range.1 hα)).1).add (w567834 (w573381 α (Finset.mem_range.1 hα)).1)
  have hG : Integrable (fun μ => (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
        (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :=
    ((w567834 hP₁).add (w567834 hP₂)).add (integrable_finset_sum _ hi)
  have hfi : ∀ α ∈ Finset.range A, Integrable (f α) (volume.restrict S) := by
    intro α hα
    have hα' := Finset.mem_range.1 hα
    refine Integrable.mono' ((((w567834 (Q := Q₁) hP₁).add (w567834 (Q := Q₂) hP₂)).add
      (w567834 (Q := U α) (hu α hα').1)).add (w567834 (Q := V α) (w573381 α hα').1)).integrableOn
      (hf α).aestronglyMeasurable ?_
    refine (ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn α hα' μ hμ)]
    exact h1 α hα' μ hμ
  have w310810 : ∀ μ, 0 ≤ (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
      ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
        (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := by
    intro μ
    refine add_nonneg (add_nonneg (w642369 hP₁ μ) (w642369 hP₂ μ)) (Finset.sum_nonneg ?_)
    intro α hα
    exact add_nonneg (w642369 (hu α (Finset.mem_range.1 hα)).1 μ)
      (w642369 (w573381 α (Finset.mem_range.1 hα)).1 μ)
  calc ∑ α ∈ Finset.range A, ∫ μ in S, f α μ = ∫ μ in S, ∑ α ∈ Finset.range A, f α μ :=
        (integral_finset_sum _ hfi).symm
    _ ≤ ∫ μ in S, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
          (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
          ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
            (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :=
        setIntegral_mono_on (integrable_finset_sum _ hfi) hG.integrableOn hS h2
    _ ≤ ∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
          (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
          ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
            (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) :=
        setIntegral_le_integral hG (Filter.Eventually.of_forall w310810)
    _ = _ := by
        have e1 : ∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
            (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ +
            ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ)) =
            (∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ)) +
            ∫ μ, ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) :=
          integral_add ((w567834 (Q := Q₁) hP₁).add (w567834 (Q := Q₂) hP₂))
            (integrable_finset_sum _ hi)
        have e2 : ∫ μ, ((Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ) =
            (∫ μ, (Set.Icc P₁ Q₁).indicator (fun μ : ℝ => 1 / μ) μ) +
              ∫ μ, (Set.Icc P₂ Q₂).indicator (fun μ : ℝ => 1 / μ) μ :=
          integral_add (w567834 (Q := Q₁) hP₁) (w567834 (Q := Q₂) hP₂)
        have w694113 : ∫ μ, ∑ α ∈ Finset.range A, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) =
            ∑ α ∈ Finset.range A, ∫ μ, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) := integral_finset_sum _ hi
        rw [e1, e2, w728144 hP₁ w740920, w728144 hP₂ w501043, w694113]
        congr 1
        refine Finset.sum_congr rfl fun α hα => ?_
        have hα' := Finset.mem_range.1 hα
        have w033666 : ∫ μ, ((Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ +
              (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ) =
            (∫ μ, (Set.Icc (u α) (U α)).indicator (fun μ : ℝ => 1 / μ) μ) +
              ∫ μ, (Set.Icc (v α) (V α)).indicator (fun μ : ℝ => 1 / μ) μ :=
          integral_add (w567834 (hu α hα').1) (w567834 (w573381 α hα').1)
        rw [w033666, w728144 (hu α hα').1 (hu α hα').2, w728144 (w573381 α hα').1 (w573381 α hα').2]

theorem w601288 {A : ℕ} (φ : ℝ → ℝ) (hφ : ∀ μ, 0 ≤ φ μ) (V : ℕ → ℝ) {W : ℝ}
    (hV : ∀ α < A, 0 ≤ V α) (hW : 0 ≤ W)
    (h : ∀ μ, A * φ μ ≤ ∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
      (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, V α + W := by
  have hi : ∀ α ∈ Finset.range A, Integrable ((Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    fun α _ => w217876 _
  have hD : Integrable (fun μ => ∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
      (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :=
    (integrable_finset_sum _ hi).add (w217876 W)
  calc (A : ℝ) * ∫ μ in Set.Ioi (0 : ℝ), φ μ = ∫ μ in Set.Ioi (0 : ℝ), (A : ℝ) * φ μ :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ μ in Set.Ioi (0 : ℝ), (∑ α ∈ Finset.range A,
          (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
          (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => mul_nonneg (Nat.cast_nonneg _) (hφ μ))
          hD.integrableOn (Filter.Eventually.of_forall h)
    _ ≤ ∫ μ, (∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
          (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) :=
        setIntegral_le_integral hD (Filter.Eventually.of_forall fun μ =>
          add_nonneg (Finset.sum_nonneg fun α _ => w361441 _ μ) (w361441 _ μ))
    _ = ∑ α ∈ Finset.range A, V α + W := by
        have e1 : ∫ μ, (∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ +
            (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ) =
            (∫ μ, ∑ α ∈ Finset.range A, (Set.Icc 0 (V α)).indicator (fun _ : ℝ => (1 : ℝ)) μ) +
              ∫ μ, (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
          integral_add (integrable_finset_sum _ hi) (w217876 W)
        rw [e1, integral_finset_sum _ hi, w398916 hW]
        congr 1
        exact Finset.sum_congr rfl fun α hα => w398916 (hV α (Finset.mem_range.1 hα))

theorem w451281 {β' L s X : ℝ} (hβ' : 0 < β') (hX : β' * Real.exp L = X) (h1 : L - 1 / 10 ≤ s)
    (h2 : s ≤ L + 1 / 10) : 9 / 10 * X ≤ β' * Real.exp s ∧ β' * Real.exp s ≤ 10 / 9 * X := by
  have e : β' * Real.exp s = X * Real.exp (s - L) := by
    rw [← hX, mul_assoc, ← Real.exp_add]; ring_nf
  have w966046 : 0 < X := by rw [← hX]; positivity
  rw [e]
  constructor
  · have := w622904 (show -(1 / 10) ≤ s - L by linarith)
    nlinarith
  · have := w338944 (show s - L ≤ 1 / 10 by linarith)
    nlinarith

theorem w226119 {β' : ℝ} (hβ' : 0 < β') (s : ℝ) : Real.log (β' * Real.exp s) = Real.log β' + s := by
  rw [Real.log_mul hβ'.ne' (Real.exp_pos s).ne', Real.log_exp]

theorem w607482 {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y < x * Real.exp η) :
    Real.log y - Real.log x ≤ η := by
  have := Real.log_lt_log hy h
  rw [Real.log_mul hx.ne' (Real.exp_pos η).ne', Real.log_exp] at this
  linarith

end w742362
end w883580
