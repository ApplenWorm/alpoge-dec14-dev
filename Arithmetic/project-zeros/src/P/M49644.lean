module
public import P.M00699
public import P.M67811
public import P.M93831
public import P.M71805
public import P.M96627
public import P.M80650
public import P.M43255

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w111914 : ∀ c' : ℕ, ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50), 1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η M →
    100 ≤ z → z ≤ w743383 → sc.n * Real.log sc.Y ≤ z → w920300.w698470 c' sc (w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η)) Θ z :=
  w698158.w355885

theorem w938527 : ∀ c' : ℕ, ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → w189047} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50), 1 ≤ x → w456370 ce c c' B x w743383 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, w920300.Frame c' sc (w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η)) Θ z N (w858600 h η P) (fun α => 2 ^ e α) Ω :=
  w698158.v761929

theorem w355900 (hH : w416668) : ∀ c' : ℕ, ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ}
    {w : w883580.w178017} {sc : w816080} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → w189047} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) → z ≤ w743383 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.w514595 sc Q (w858600 h η P α)) :=
  w698158.w641148 hH

theorem w196293 {h η : ℝ} {P : w189047} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.v364617 m 0 (w771498.w355499 η)) : w920300.w942090 n (P.w321324 h η) = h * P.wt η m 0 (w771498.w355499 η) := by
  classical
  obtain ⟨-, -, w579418, hsupp⟩ := hP
  have w730263 : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have w491374 : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt w491374, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp w491374, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have w167635 : ∀ j, Set.EqOn (fun μ => ((P.w321324 h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (w771498.w355499 η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, w730263 μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [w189047.w321324, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra w713276
        exact hk (Finset.mem_Ico.mpr (hsupp j _ w713276))
      simp [h0]
  have w430034 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.w321324 h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (w771498.w355499 η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (w167635 j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold w920300.w942090 w189047.wt
  simp_rw [w430034]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have w242643 : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => w579418 j k w242643
  simp [hz]

end w920300.v468098.w167928
