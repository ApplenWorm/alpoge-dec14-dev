module
public import P.M24022
public import P.M94669
public import P.M38376
public import P.M70872

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w994280
open w883580

theorem w741152 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) (μ : ℝ) :
    w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∈
      Set.Icc 0 1 := by
  unfold w725566
  split_ifs
  · exact w593828 (w120115 (by norm_num) (by norm_num) hℓ) (by norm_num)
      (by norm_num) hh hh' j₁ j₂ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem w685754 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hβ : 0 < β)
    {j₁ j₂ : ℤ} {μ : ℝ} (hμ : β * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) h₀) * h₀) ≤ μ) :
    w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ = 0 := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold w725566
  simp only [hμ0, ↓reduceIte]
  apply w712387 (w120115 (by norm_num) (by norm_num) hℓ) (by norm_num) (by norm_num) hh
  intro hmem
  have h1 : ((j₂ : ℝ) + w108474 (1 / 20) h₀) * h₀ ≤ Real.log (μ / β) := by
    rw [Real.le_log_iff_exp_le (div_pos hμ0 hβ), le_div_iff₀ hβ, mul_comm]
    exact hμ
  have h2 : (j₂ : ℝ) + w108474 (1 / 20) h₀ ≤ Real.log (μ / β) / h₀ := by
    rw [le_div_iff₀ hh]; exact h1
  have h3 : j₂ + (w108474 (1 / 20) h₀ : ℤ) ≤ ⌊Real.log (μ / β) / h₀⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact h2
  exact absurd hmem.2 (not_lt.mpr h3)

theorem w253163 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀)
    (hh' : h₀ ≤ (1 / 20) ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) :
    0 ≤ ∫ μ, w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ∧
      ∫ μ, w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂ μ ≤
        β * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) h₀) * h₀) := by
  set t := β * Real.exp (((j₂ : ℝ) + w108474 (1 / 20) h₀) * h₀) with ht
  have w846707 : 0 ≤ t := by positivity
  set φ := w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j₁ j₂
    with hφ
  have hmem := w741152 (β := β) hℓ hh hh' j₁ j₂
  refine ⟨integral_nonneg fun μ => (hmem μ).1, ?_⟩
  have hle : ∀ μ, φ μ ≤ (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hμ]; exact (hmem μ).2
    · rw [Set.indicator_of_notMem hμ]
      rcases le_or_gt μ 0 with h0 | h0
      · simp only [φ, w725566, not_lt.mpr h0, ↓reduceIte, le_refl]
      · have : t ≤ μ := by
          by_contra hc
          exact hμ ⟨h0, (not_le.mp hc).le⟩
        exact (w685754 hℓ hh hβ this).le
  have hint : Integrable ((Set.Ioc 0 t).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  calc ∫ μ, φ μ ≤ ∫ μ, (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => (hmem μ).1) hint
          (Filter.Eventually.of_forall hle)
    _ = t := by
        rw [integral_indicator_const _ measurableSet_Ioc]
        simp [w846707]

theorem w934750 (ℓ h₀ β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β
      j₁ j₂) := by
  unfold w725566
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (measurable_of_countable
    (w879150 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ j₁ j₂)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const _)).div_const _))

theorem w107348 {ℓ h₀ β : ℝ} (hℓ : 1 ≤ 200 * ℓ) (hh : 0 < h₀) (hh' : h₀ ≤ (1 / 20) ^ 2 / 100)
    (j₁ j₂ : ℤ) :
    w849085 1 (w710744 fun μ => (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) ∧
      ∀ n μ, ((w710744 (fun μ => (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ))
        (1 / 20) h₀ β j₁ j₂ μ).toNNReal) n μ : ℝ≥0) : ℝ) ≤ 1 := by
  have hmem := w741152 (β := β) hℓ hh hh' j₁ j₂
  refine ⟨⟨?_, ⟨1, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro n
    simp only [w710744]
    split_ifs
    · exact (w934750 ℓ h₀ β j₁ j₂).real_toNNReal
    · exact measurable_const
  · intro n μ
    simp only [w710744]
    split_ifs
    · exact Real.toNNReal_le_one.mpr (hmem μ).2
    · simp
  · intro n μ
    cases n <;> simp [w710744]
  · intro n hn
    simp [w710744, show n ≠ 0 by omega]
  · intro n μ
    cases n
    · simp only [w710744, ↓reduceIte, Real.coe_toNNReal', max_le_iff]
      exact ⟨(hmem μ).2, zero_le_one⟩
    · simp [w710744]

theorem w825618 (ℓ h₀ β : ℝ) (j : ℤ) (μ : ℝ) :
    w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20) h₀ β j j μ = 0 := by
  unfold w725566 w879150
  simp

theorem w868642 (w : w178017) (ω : v052466) {S : ℝ} (hS : 0 ≤ S) (h : ℕ) {q : ℕ} [NeZero q]
    (ℓ h₀ β : ℝ) (j : ℤ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
      (v117186 (2 ^ h) α (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) (fun _ => q) B e := by
  have w990265 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ =>
      (v117186 (2 ^ h) α (w725566 (fun x => (w913031 (200 * ℓ) (w002557 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ β j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [w825618, v117186, w710744, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [w990265]
  intro X _
  exact (w.w194635 ω hS 1 _).mono hB he

theorem w354956 {h : ℕ} {φ : ℝ → ℝ} (h0 : ∀ μ, 0 ≤ φ μ) :
    (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) (n : ℕ) (μ : ℝ) =>
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * ((w710744 (fun μ => (φ μ).toNNReal) n μ : ℝ≥0) : ℝ) / 1 - α))) =
      fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => w710744 fun μ => (v117186 (2 ^ h) α (φ μ)).toNNReal := by
  funext P α n μ
  have hα : (0 : ℝ) ≤ ((α : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases n with _ | n
  · simp only [w710744, ↓reduceIte]
    apply NNReal.coe_injective
    simp only [NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal', v117186, div_one, max_eq_left (h0 μ)]
    push_cast
    rw [max_eq_left (le_min zero_le_one (le_max_right _ _))]
  · simp only [w710744, Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_div,
      zero_sub]
    rw [Real.toNNReal_of_nonpos (by linarith)]
    simp

end w883580.w994280
