module

public import P.M03152

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w394665

open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

open Classical in
theorem w077205 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (w054873 : ∀ t, w699599 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (w282593 : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (w999132 : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ w740294 k r D (64 * k) → A x τ = w826752 f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ w740294 k r D (64 * k) → τ' ≠ τ →
      A x τ' = w189047.w321324 (w189047.w225257 fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ w740294 k r D (64 * k) →
      A x τ' = w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k)
        (w599257 (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, w883580.Cone.w521941 p n
        (slice D (64 * k) (w599257 (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : w538708 (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [w538708]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ w264725
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := w264725 _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ w883580.Cone.w521941 p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have w547274 : ∀ a : ℕ → ℝ → ℝ≥0, w883580.Cone.w521941 p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [w357961.w560388.w629832]
  have w220495 : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      w883580.Cone.w521941 p n (slice D (64 * k) (w599257 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        w883580.Cone.w521941 p n (slice D (64 * k) (w599257 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ w740294 k r D (64 * k)
    · have hx' := hx
      simp only [w740294, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          w289633 f w054873 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', w547274]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          w517730 f w054873 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, w883580.Cone.w521941 p n
          (slice D (64 * k) (w599257 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => w220495 x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, w883580.Cone.w521941 p n
          (slice D (64 * k) (w599257 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ w259468 : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => w883580.Cone.w521941 p n
          (slice D (64 * k) (w599257 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (w189047.w321324 (w189047.w225257 (w538708 (slice D (64 * k) (w599257 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (w488640 f w054873 hβ₀ hh hη hr hk y.1 _ hD w282593 p n w999132).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end w920300.v493898.w394665
