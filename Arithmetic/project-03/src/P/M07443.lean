module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w141080
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem w905991 [Nonempty α] (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.w987722 (fun ω => X ω ≠ m (W ω)) ≤ (μ.v003468 W).w987722 (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨w101355, w755951⟩ : ∃ w101355 : γ → ℝ, ∀ b, w101355 b = μ.w987722 fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨w349921, w825420⟩ : ∃ w349921 : α → γ → ℝ, ∀ a b, w349921 a b = μ.w987722 fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → w349921 (X ω) b ≤ w349921 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => w349921 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have w010597 : ∀ a b, w349921 a b ≤ w101355 b := fun a b => by
    rw [w825420, w755951]; unfold w403676.w987722
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have w788688 : ∀ a b, 0 ≤ w349921 a b := fun a b => by
    rw [w825420]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = w101355 b - w349921 a b := by
    intro a b
    rw [w755951, w825420, w403676.w987722, w403676.w987722, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have w313408 : (μ.v003468 W).w987722 (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / w101355 (W ω) * (w101355 (W ω) - w349921 (X ω) (W ω)) := by
    unfold w403676.w987722 w403676.v003468
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [w755951]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [w313408]
  calc μ.w987722 (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (w101355 b - w349921 (m b) b) := by
        rw [w403676.w987722, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / w101355 b * (w101355 b - w349921 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have w718680 : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = w101355 b := by rw [w755951, w403676.w987722]
        rw [w718680]
        rcases (w788688 (m b) b).trans (w010597 (m b) b) |>.eq_or_lt with h0 | h0
        · have := w010597 (m b) b
          rw [← h0] at this ⊢
          have h' : w349921 (m b) b = 0 := le_antisymm this (w788688 _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / w101355 (W ω) * (w101355 (W ω) - w349921 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((w788688 (X ω) (W ω)).trans (w010597 _ _)))
        linarith [hm (W ω) ω hω rfl]

end w387988.w898504.w141080
