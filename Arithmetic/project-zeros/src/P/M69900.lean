module

public import P.M67794
public import P.M72443

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w925054
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w101470

theorem w852382 {n : ℕ} {σ : Type} (s : Finset σ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, w849085 n (a i)) :
    w849085 n (∑ i ∈ s, a i) := by
  have w000881 : ∀ m μ, (∑ i ∈ s, a i) m μ = ∑ i ∈ s, a i m μ := fun m μ => by
    simp only [Finset.sum_apply]
  refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
  · have e : (∑ i ∈ s, a i) m = fun μ => ∑ i ∈ s, a i m μ := funext (w000881 m)
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (ha i).1 m
  · choose B hB using fun i => (ha i).2.1
    exact ⟨∑ i ∈ s, B i, fun m μ => by
      rw [w000881]
      exact Finset.sum_le_sum fun i _ => hB i m μ⟩
  · rw [w000881, w000881]
    exact Finset.sum_le_sum fun i _ => (ha i).2.2.1 m μ
  · funext μ
    rw [w000881, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(ha i).2.2.2 m hm, Pi.zero_apply]

theorem w789229 {g : ℤ → ℕ} {n : ℕ} {β₀ η : ℝ} (hη : 0 < η) (hle : ∀ τ, g τ ≤ n)
    (hsupp : ∀ τ, g τ ≠ 0 → 0 ≤ τ ∧ (τ + 1) * η ≤ β₀) : (w189047.w225257 g).v364617 n 0 ⌈β₀ / η⌉ := by
  refine ⟨fun τ a b hab => ?_, fun j τ => ?_, fun j τ hj => ?_, fun j τ w713276 => ?_⟩
  · simp only [w189047.w225257]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [w189047.w225257]
    split_ifs <;> first | exact le_rfl | exact zero_le_one
  · simp only [w189047.w225257]
    exact if_neg (by have := hle τ; omega)
  · have hg : g τ ≠ 0 := by
      intro h0
      apply w713276
      simp only [w189047.w225257, h0]
      exact if_neg (Nat.not_lt_zero _)
    obtain ⟨h0, h1⟩ := hsupp τ hg
    have h2 : ((τ : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hη).2 h1
    have h3 : (((τ + 1 : ℤ)) : ℝ) ≤ ((⌈β₀ / η⌉ : ℤ) : ℝ) := by
      push_cast
      exact h2.trans (Int.le_ceil _)
    have h4 : τ + 1 ≤ ⌈β₀ / η⌉ := by exact_mod_cast h3
    exact ⟨h0, by omega⟩

end w101470

open w101470

theorem w328910 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    w826752 f h η β j μ = 0 ∨ w826752 f h η β j μ = 1 := by
  unfold w826752 w189047.w321324 w189047.w225257
  split_ifs <;> simp

theorem w771419 (hW : w883580.w356041) {ω : v052466} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : w875043 ω n k f β₀ h η)
    {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) (w713276 : w826752 f h η β j μ ≠ 0) :
    μ ∈ w357961.w560388.v383305 (P : ℕ) ∧ h ≤ μ ∧ μ ≤ 1.4 * h := by
  obtain ⟨hh, hη, -, -, w054873, hβ₀, h1, w322482⟩ := hw
  obtain ⟨-, hS⟩ := w054873 β.1
  have hμ : 0 < μ := by
    by_contra hμ
    apply w713276
    simp [w826752, w189047.w321324, hμ]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (μ / h) / η := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have hj : j < f β.1 τ - (β.2.1 : ℕ) := by
    by_contra hj
    apply w713276
    simp only [w826752, w189047.w321324, w189047.w225257, if_pos hμ, ← hx, ← hτ]
    exact if_neg hj
  obtain ⟨h0, hle⟩ := hS τ (by omega)
  have hc : ((⌈x⌉ : ℤ) : ℝ) = (τ : ℝ) + 1 := by
    rw [hτ]
    push_cast
    ring
  have hxpos : 0 < x := Int.ceil_pos.1 (by omega)
  have w347252 : x * η ≤ β₀ :=
    calc x * η ≤ ((⌈x⌉ : ℤ) : ℝ) * η := mul_le_mul_of_nonneg_right (Int.le_ceil x) hη.le
      _ = ((τ : ℝ) + 1) * η := by rw [hc]
      _ ≤ β₀ := hle
  have w463900 : x * η = Real.log (μ / h) := by
    rw [hx]
    exact div_mul_cancel₀ _ hη.ne'
  have hq : 0 < μ / h := div_pos hμ hh
  have w377836 : 0 < Real.log (μ / h) := w463900 ▸ mul_pos hxpos hη
  have hgt : 1 < μ / h := by
    have e := Real.exp_lt_exp.2 w377836
    rwa [Real.exp_zero, Real.exp_log hq] at e
  have w491374 : h < μ := (one_lt_div hh).1 hgt
  have w428469 : Real.log (μ / h) ≤ Real.log 1.4 := by
    have e := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    have e2 : (1 : ℝ) / 100 ≤ 1 - (1.4 : ℝ)⁻¹ := by norm_num
    linarith
  have w974735 : μ / h ≤ 1.4 := (Real.log_le_log_iff hq (by norm_num)).1 w428469
  have w821551 : μ ≤ 1.4 * h := (div_le_iff₀ hh).1 w974735
  have w627885 := w322482 P hP
  rw [hW.1]
  exact ⟨⟨by linarith, by linarith⟩, w491374.le, w821551⟩

theorem w680516 {ω : v052466} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : w875043 ω n k f β₀ h η) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    w826752 f h η β j μ + w183593 (n := k) f h η β.1 (j + 1) μ ≤ w183593 (n := k) f h η β.1 j μ := by
  obtain ⟨-, -, -, -, w054873, -⟩ := hw
  obtain ⟨hF, -⟩ := w054873 β.1
  have hβ := β.2.1.isLt
  by_cases hμ : 0 < μ
  · simp only [w826752, w183593, Finset.sum_apply, w189047.w321324, w189047.w225257, hμ, ↓reduceIte]
    generalize ⌈Real.log (μ / h) / η⌉ - 1 = τ
    have w074585 := hF τ
    have split : ∀ x : Fin k, (if j < f β.1 τ - (x : ℕ) then (1 : ℝ≥0) else 0) =
        (if j + 1 < f β.1 τ - (x : ℕ) then 1 else 0) + (if f β.1 τ - (x : ℕ) = j + 1 then 1 else 0) := by
      intro x
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, add_comm]
    refine add_le_add le_rfl ?_
    split_ifs with hj
    · have hk : f β.1 τ - j - 1 < k := by omega
      have key : (1 : ℝ≥0) = (fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
          ⟨f β.1 τ - j - 1, hk⟩ := by
        show (1 : ℝ≥0) = if f β.1 τ - (f β.1 τ - j - 1) = j + 1 then 1 else 0
        rw [if_pos (by omega)]
      exact le_trans (le_of_eq key) (Finset.single_le_sum
        (f := fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    · exact zero_le
  · simp [w826752, w183593, Finset.sum_apply, w189047.w321324, hμ]

theorem w493063 {ω : v052466} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : w875043 ω n k f β₀ h η)
    (β : Fin N × Fin k × Fin M) : w849085 n (w826752 f h η β) := by
  obtain ⟨-, hη, -, w999132, w054873, -⟩ := hw
  obtain ⟨hF, hS⟩ := w054873 β.1
  exact w189047.w984150 (w789229 hη (fun τ => by have := hF τ; omega)
    (fun τ w713276 => hS τ (by omega))) h η

theorem w399970 {ω : v052466} {n k N : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : w875043 ω n k f β₀ h η)
    (t : Fin N) : w849085 n (w183593 (n := k) f h η t) := by
  obtain ⟨-, hη, -, w999132, w054873, -⟩ := hw
  obtain ⟨hF, hS⟩ := w054873 t
  exact w852382 _ _ fun k' => w189047.w984150 (w789229 hη (fun τ => by have := hF τ; omega)
    (fun τ w713276 => hS τ (by omega))) h η

end w920300.v493898.w925054
