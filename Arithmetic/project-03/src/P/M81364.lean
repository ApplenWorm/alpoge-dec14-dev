module
public import P.M16015

@[expose] public section

noncomputable section
namespace w387988.w898504.w403676.w826894
open Finset Real
open scoped Classical
variable {Ω α G : Type}

def w460492 (μ : w403676 Ω) (x : Ω → G) (al : Ω → α) (g : G) (a : α) : ℝ :=
  μ.w987722 (fun ω => x ω = g ∧ al ω = a) / μ.w987722 (fun ω => al ω = a)

def w850790 [Nonempty G] (μ : w403676 Ω) (x : Ω → G) (al : Ω → α) (a : α) : G :=
  if h : (μ.supp.image x).Nonempty then
    Classical.choose (Finset.exists_max_image _ (fun g => w460492 μ x al g a) h)
  else Classical.arbitrary G

def w782589 [Nonempty G] (μ : w403676 Ω) (x : Ω → G) (al : Ω → α) (a : α) : ℝ :=
  1 - w460492 μ x al (w850790 μ x al a) a


theorem w864791 {μ : w403676 Ω} (hw : ∀ ω, 0 ≤ μ.w ω) (x : Ω → G) (al : Ω → α) (T : Finset G) (a : α) :
    ∑ g ∈ T, μ.w987722 (fun ω => x ω = g ∧ al ω = a) ≤ μ.w987722 (fun ω => al ω = a) := by
  have w428092 : ∀ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), x ω ∈ T := by
    intro ω h; simp only [mem_filter] at h; exact h.2.2
  calc ∑ g ∈ T, μ.w987722 (fun ω => x ω = g ∧ al ω = a)
      = ∑ g ∈ T, ∑ ω ∈ (μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T)).filter (fun ω => x ω = g), μ.w ω := by
        refine Finset.sum_congr rfl fun g hg => ?_
        unfold w987722
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3, h2 ▸ hg⟩, h2⟩
        · rintro ⟨⟨h1, h3, _⟩, h2⟩; exact ⟨h1, h2, h3⟩
    _ = ∑ ω ∈ μ.supp.filter (fun ω => al ω = a ∧ x ω ∈ T), μ.w ω := Finset.sum_fiberwise_of_maps_to w428092 _
    _ ≤ μ.w987722 (fun ω => al ω = a) := by
        unfold w987722
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
        intro ω h; simp only [mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩

theorem w833372 (μ : w403676 Ω) (al : Ω → α) (E : Ω → Prop) :
    μ.w987722 E = ∑ a ∈ μ.supp.image al, μ.w987722 (fun ω => E ω ∧ al ω = a) := by
  have w428092 : ∀ ω ∈ μ.supp.filter E, al ω ∈ μ.supp.image al := by
    intro ω h; simp only [mem_filter] at h; exact mem_image_of_mem al h.1
  unfold w987722
  rw [← Finset.sum_fiberwise_of_maps_to w428092 μ.w]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext ω; simp only [mem_filter]; tauto

variable [Nonempty G] (μ : w403676 Ω) (hμ : μ.w249543) (x : Ω → G) (al : Ω → α)
include hμ

omit [Nonempty G] in
theorem w460270 (g : G) (a : α) : 0 ≤ w460492 μ x al g a ∧ w460492 μ x al g a ≤ 1 := by
  refine ⟨div_nonneg (w965567.w931818 μ hμ.1 _) (w965567.w931818 μ hμ.1 _), ?_⟩
  have := w864791 hμ.1 x al {g} a
  rw [Finset.sum_singleton] at this
  exact div_le_one_of_le₀ this (w965567.w931818 μ hμ.1 _)

omit [Nonempty G] in
theorem w259573 (T : Finset G) (a : α) : ∑ g ∈ T, w460492 μ x al g a ≤ 1 := by
  unfold w460492
  rw [← Finset.sum_div]
  exact div_le_one_of_le₀ (w864791 hμ.1 x al T a) (w965567.w931818 μ hμ.1 _)

omit [Nonempty G] in
theorem w667061 {ω : Ω} (h : ω ∈ μ.supp) (hw : 0 < μ.w ω) : 0 < w460492 μ x al (x ω) (al ω) := by
  exact div_pos (lt_of_lt_of_le hw (w965567.w007673 μ hμ.1 h (E := fun ω' => x ω' = x ω ∧ al ω' = al ω) ⟨rfl, rfl⟩))
    (lt_of_lt_of_le hw (w965567.w007673 μ hμ.1 h (E := fun ω' => al ω' = al ω) rfl))

omit hμ in
theorem w709224 {ω : Ω} (h : ω ∈ μ.supp) :
    w460492 μ x al (x ω) (al ω) ≤ 1 - w782589 μ x al (al ω) := by
  have w713276 : (μ.supp.image x).Nonempty := ⟨x ω, mem_image_of_mem x h⟩
  unfold w782589 w850790
  simp only [w713276, ↓reduceDIte, sub_sub_cancel]
  exact (Classical.choose_spec (Finset.exists_max_image _ (fun g => w460492 μ x al g (al ω)) w713276)).2 (x ω)
    (mem_image_of_mem x h)

theorem w624350 {ω : Ω} (hx : x ω ≠ w850790 μ x al (al ω)) :
    w460492 μ x al (x ω) (al ω) ≤ w782589 μ x al (al ω) := by
  have := w259573 μ hμ x al {x ω, w850790 μ x al (al ω)} (al ω)
  rw [Finset.sum_pair hx] at this
  unfold w782589
  linarith

theorem w901730 (S : α → Prop) :
    ∑ ω ∈ μ.supp, μ.w ω * (if S (al ω) then w782589 μ x al (al ω) else 0) =
      μ.w987722 (fun ω => S (al ω) ∧ x ω ≠ w850790 μ x al (al ω)) := by
  rw [w965567.w967179 μ al (fun a => if S a then w782589 μ x al a else 0),
    w833372 μ al]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hS : S a
  · simp only [hS, ↓reduceIte]
    have hsplit : μ.w987722 (fun ω => al ω = a) = μ.w987722 (fun ω => x ω = w850790 μ x al a ∧ al ω = a) +
        μ.w987722 (fun ω => (S (al ω) ∧ x ω ≠ w850790 μ x al (al ω)) ∧ al ω = a) := by
      unfold w987722
      rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter fun ω => al ω = a)
        (fun ω => x ω = w850790 μ x al a)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω; simp only [mem_filter]
        constructor
        · rintro ⟨⟨h1, rfl⟩, h2⟩; exact ⟨h1, ⟨hS, h2⟩, rfl⟩
        · rintro ⟨h1, ⟨_, h2⟩, rfl⟩; exact ⟨⟨h1, rfl⟩, h2⟩
    have hm := w965567.w931818 μ hμ.1 (fun ω => x ω = w850790 μ x al a ∧ al ω = a)
    have hr := w965567.w931818 μ hμ.1 (fun ω => (S (al ω) ∧ x ω ≠ w850790 μ x al (al ω)) ∧ al ω = a)
    unfold w782589 w460492
    rcases eq_or_ne (μ.w987722 fun ω => al ω = a) 0 with h0 | h0
    · rw [h0, zero_mul]; linarith
    · have : μ.w987722 (fun ω => al ω = a) * (1 - μ.w987722 (fun ω => x ω = w850790 μ x al a ∧ al ω = a) /
          μ.w987722 (fun ω => al ω = a)) =
          μ.w987722 (fun ω => al ω = a) - μ.w987722 (fun ω => x ω = w850790 μ x al a ∧ al ω = a) := by
        field_simp
      linarith
  · simp only [hS, ↓reduceIte, mul_zero]
    unfold w987722
    refine (Finset.sum_eq_zero fun ω h => ?_).symm
    simp only [mem_filter] at h
    exact absurd (h.2.2 ▸ h.2.1.1) hS
