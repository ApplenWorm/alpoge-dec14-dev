module
public import P.M24022
public import P.M38100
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

variable {e : ℝ → ℝ} {h₀ β' : ℝ}

theorem w323789 (hh : 0 < h₀) : (w108474 (1 / 20) h₀ : ℝ) * h₀ ≤ 1 / 20 + h₀ := by
  have h1 := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) hh.le)
  have h2 := mul_lt_mul_of_pos_right h1 hh
  rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at h2
  unfold w108474
  linarith

theorem w568212 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (j₁ j₂ : ℤ)
    (μ : ℝ) : w725566 e (1 / 20) h₀ β' j₁ j₂ μ ∈ Set.Icc 0 1 := by
  unfold w725566
  split_ifs
  · exact w593828 he (by norm_num) (by norm_num) hh (by linarith) _ _ _
  · exact ⟨le_rfl, zero_le_one⟩

theorem w881975 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (w328243 : j₂ + w108474 (1 / 20) h₀ < j₃ - w108474 (1 / 20) h₀) {A α : ℕ}
    (hα : α < A) :
    ∃ p q : ℤ, j₂ - w108474 (1 / 20) h₀ ≤ p ∧ p ≤ j₂ + w108474 (1 / 20) h₀ ∧
      j₃ - w108474 (1 / 20) h₀ ≤ q ∧ q ≤ j₃ + w108474 (1 / 20) h₀ ∧
      ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * w725566 e (1 / 20) h₀ β' j₂ j₃ μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀)) := by
  have hA : (0 : ℝ) < A := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hα)
  have w004599 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := w748084 (F := w879150 e (1 / 20) h₀ j₂ j₃)
    (lo := j₂ - w108474 (1 / 20) h₀) (b := j₂ + w108474 (1 / 20) h₀)
    (c := j₃ - w108474 (1 / 20) h₀) (hi := j₃ + w108474 (1 / 20) h₀) w328243 (by omega)
    (fun t ht => w712387 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t ht => w712387 he (by norm_num) (by norm_num) hh
      (fun hm => by rw [Set.mem_Ico] at hm; omega))
    (fun t w038255 w342257 => w309866 he (by norm_num) (by norm_num) hh w004599 (Set.mem_Ico.2 ⟨w038255, w342257⟩))
    (w048610 he (by norm_num) (by norm_num) hh j₂ j₃)
    (w935034 he (by norm_num) (by norm_num) hh j₂ j₃)
    (y := ((α : ℝ) + 1) / A) (by positivity)
    (by rw [div_le_one hA]; exact_mod_cast hα)
  refine ⟨p, q, h1, h2, h3, h4, fun μ hμ => ?_⟩
  rw [w725566, if_pos hμ, ← v319441 hβ' hh hμ p, ← w710668 hβ' hh hμ q, ← h5,
    div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

theorem v735209 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    (j₂ j₃ : ℤ) {μ : ℝ} (hμ : 0 < μ) (h0 : 0 < w725566 e (1 / 20) h₀ β' j₂ j₃ μ)
    (h1 : w725566 e (1 / 20) h₀ β' j₂ j₃ μ < 1) :
    (β' * Real.exp (((j₂ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₂ + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ < β' * Real.exp (((j₃ + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
  have w004599 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [w725566, if_pos hμ] at h0 h1
  rw [← v319441 hβ' hh hμ, ← w710668 hβ' hh hμ, ← v319441 hβ' hh hμ,
    ← w710668 hβ' hh hμ]
  set t := ⌊Real.log (μ / β') / h₀⌋
  by_cases ha : t < j₂ - w108474 (1 / 20) h₀ ∨ j₃ + w108474 (1 / 20) h₀ ≤ t
  · exfalso
    have := w712387 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃) (t := t)
      (fun hm => by rw [Set.mem_Ico] at hm; omega)
    linarith
  · by_cases hb : j₂ + w108474 (1 / 20) h₀ ≤ t ∧ t < j₃ - w108474 (1 / 20) h₀
    · exfalso
      have := w309866 he (by norm_num) (by norm_num) hh w004599 (Set.mem_Ico.2 hb)
      linarith
    · omega

theorem w729181 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ j₃ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (h0 : 0 < w725566 e (1 / 20) h₀ β' j₂ j₃ μ) :
    μ < β' * Real.exp (((j₃ + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by
  rw [w725566, if_pos hμ] at h0
  rw [← w710668 hβ' hh hμ]
  by_contra hc
  push Not at hc
  have := w712387 he (by norm_num) (by norm_num) hh (j₁ := j₂) (j₂ := j₃)
    (t := ⌊Real.log (μ / β') / h₀⌋) (fun hm => by rw [Set.mem_Ico] at hm; omega)
  linarith

theorem w180533 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hh' : h₀ ≤ 1 / 40000) (hβ' : 0 < β')
    {j₂ j₃ : ℤ} (hj₂ : 0 ≤ j₂) (hj₂₃ : j₂ ≤ j₃) {μ : ℝ} (hμ : 0 < μ)
    (hlo : β' * Real.exp (((w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ)
    (hhi : μ < β' * Real.exp (((j₃ - w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀)) :
    w725566 e (1 / 20) h₀ β' 0 j₂ μ = 1 - w725566 e (1 / 20) h₀ β' j₂ j₃ μ := by
  have w004599 : h₀ ≤ (1 / 20 : ℝ) ^ 2 / 100 := by norm_num; linarith
  rw [← v319441 hβ' hh hμ] at hlo
  rw [← w710668 hβ' hh hμ] at hhi
  rw [w725566, w725566, if_pos hμ, if_pos hμ]
  have w081924 := w693262 (e := e) (η := 1 / 20) (h := h₀) hj₂ hj₂₃ ⌊Real.log (μ / β') / h₀⌋
  rw [w309866 he (by norm_num) (by norm_num) hh w004599 (j₁ := 0) (j₂ := j₃)
    (Set.mem_Ico.2 ⟨by omega, by omega⟩)] at w081924
  linarith

theorem w597717 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hμ : 0 < μ) (hhi : β' * Real.exp (((j₂ + w108474 (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ) :
    w725566 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  rw [← v319441 hβ' hh hμ] at hhi
  rw [w725566, if_pos hμ]
  exact w712387 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)

theorem w996893 (he : w163219 (1 / 20) e) (hh : 0 < h₀) (hβ' : 0 < β') (j₂ : ℤ) {μ : ℝ}
    (hlo : μ < β' * Real.exp (((-(w108474 (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀)) :
    w725566 e (1 / 20) h₀ β' 0 j₂ μ = 0 := by
  unfold w725566
  split_ifs with hμ
  · rw [← w710668 hβ' hh hμ] at hlo
    exact w712387 he (by norm_num) (by norm_num) hh (fun hm => by rw [Set.mem_Ico] at hm; omega)
  · rfl

end w742362
end w883580
