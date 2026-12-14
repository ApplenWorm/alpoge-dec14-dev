import P.M42399
import P.M27591

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w887204
open w772194 (v506607 w142498)

variable {X : Type} {C : w166840 X 1} {φ ψ : X → ℝ} {δ δ' : ℝ}

theorem w036486 (hΔ : C.Δ ≠ 0) : C.w580764 φ δ ↔ ∃ (a : ℂ →₀ ℝ) (c : ℝ) (T : Set ℂ), T.Finite ∧ ∀ z ∉ T,
    |∑ᶠ x ∈ C.v288850 (fun _ => z), φ x - (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) -
      δ * Real.log (1 + ‖z‖ ^ 2)| ≤ c := by
  constructor
  · rintro ⟨a, c, h⟩
    refine ⟨a, c, _, (v728938.w067503 hΔ).union a.support.finite_toSet, fun z hz => ?_⟩
    have h' := h (fun _ => z) (fun h₀ => hz (Or.inl h₀)) fun h₀ => hz (Or.inr h₀)
    rwa [v728938.w273930] at h'
  · rintro ⟨a, c, T, hT, h⟩
    obtain ⟨c', hc'⟩ := (hT.image fun z => |∑ᶠ x ∈ C.v288850 (fun _ => z), φ x -
      (a.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) - δ * Real.log (1 + ‖z‖ ^ 2)|).bddAbove
    refine ⟨a, max c c', fun s _ _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, s = fun _ => z := ⟨s 0, (v728938.w640075 s).symm⟩
    rw [v728938.w273930]
    by_cases hz : z ∈ T
    · exact le_max_of_le_right (hc' (mem_image_of_mem _ hz))
    · exact le_max_of_le_left (h z hz)

theorem w188001 (hΔ : C.Δ ≠ 0) (hφ : C.w580764 φ δ) (hψ : C.w580764 ψ δ') {T : Set ℂ} (hT : T.Finite)
    {c : ℝ} (h : ∀ z ∉ T, ∑ᶠ x ∈ C.v288850 (fun _ => z), φ x ≤ ∑ᶠ x ∈ C.v288850 (fun _ => z), ψ x + c) : δ ≤ δ' := by
  obtain ⟨a, c₁, T₁, hT₁, h₁⟩ := (w036486 hΔ).1 hφ
  obtain ⟨a', c₂, T₂, hT₂, h₂⟩ := (w036486 hΔ).1 hψ
  refine sub_nonpos.1 (w224988 (a - a') (δ - δ') (c₁ + c₂ + c) ((hT.union hT₁).union hT₂) fun z hz => ?_)
  simp only [mem_union, not_or] at hz
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _]
  linarith [h z hz.1.1, (abs_le.1 (h₁ z hz.1.2)).1, (abs_le.1 (h₂ z hz.2)).2]

theorem w377979 (hΔ : C.Δ ≠ 0) (h : C.w580764 φ δ) : C.v838020 φ = δ := by
  have w181343 : {δ' | C.w580764 φ δ'} = {δ} := eq_singleton_iff_unique_mem.2 ⟨h, fun δ' h' => le_antisymm
    (w188001 hΔ h' h finite_empty (c := 0) fun _ _ => (add_zero _).ge)
    (w188001 hΔ h h' finite_empty (c := 0) fun _ _ => (add_zero _).ge)⟩
  rw [w166840.v838020, w181343, csSup_singleton]

end w439130.w705092.v776857.w887204
