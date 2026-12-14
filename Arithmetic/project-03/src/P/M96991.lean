module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w696229
open Finset Real
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

theorem w991277 (s : Finset Ω) (w : Ω → ℝ) (X : Ω → α) (g : α → ℝ) :
    ∑ a ∈ s.image X, g a * ∑ ω ∈ s with X ω = a, w ω = ∑ ω ∈ s, w ω * g (X ω) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := s.image X) (fun ω hω => Finset.mem_image_of_mem X hω)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.mp hω).2, mul_comm]

theorem w069917 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.w987722 fun ω' => X ω' = X ω) := by
  rw [w403676.w536605, ← w991277 μ.supp μ.w X (fun a => -Real.log (μ.w987722 fun ω' => X ω' = a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog, w403676.w987722]
  ring

theorem w037818 (μ : w403676 Ω) (X : Ω → α) (Y : Ω → β) :
    μ.w974530 X Y = ∑ ω ∈ μ.supp, μ.w ω *
      (Real.log (μ.w987722 fun ω' => Y ω' = Y ω) - Real.log (μ.w987722 fun ω' => X ω' = X ω ∧ Y ω' = Y ω)) := by
  rw [w403676.w974530, w069917, w069917, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  ring

theorem w980674 (μ : w403676 Ω) (X : Ω → α) (Y : Ω → β) (Q : α → Ω → ℝ) (hμ : μ.w249543)
    (hQ : ∀ ω ∈ μ.supp, ∀ ω' ∈ μ.supp, Y ω = Y ω' → ∀ a, Q a ω = Q a ω')
    (w201631 : ∀ ω ∈ μ.supp, ∀ a, 0 ≤ Q a ω)
    (hsum : ∀ ω ∈ μ.supp, ∑ a ∈ (μ.supp.filter fun ω' => Y ω' = Y ω).image X, Q a ω ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) ω) :
    μ.w974530 X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) := by
  have hw := hμ.1
  set w864074 : Ω → ℝ := fun ω => μ.w987722 fun ω' => Y ω' = Y ω with w395747
  set w503704 : Ω → ℝ := fun ω => μ.w987722 fun ω' => X ω' = X ω ∧ Y ω' = Y ω with w382085
  have w167635 : ∀ ω ∈ μ.supp, μ.w ω * (Real.log (w864074 ω) - Real.log (w503704 ω)) ≤
      μ.w ω * -Real.log (Q (X ω) ω) + (μ.w ω * (Q (X ω) ω * w864074 ω / w503704 ω) - μ.w ω) := by
    intro ω hω
    rcases (hw ω).eq_or_lt with h0 | hwp
    · rw [← h0]; simp
    have h1 : 0 < w503704 ω := lt_of_lt_of_le hwp
      (Finset.single_le_sum (f := μ.w) (fun i _ => hw i) (by simp [hω]))
    have h2 : w503704 ω ≤ w864074 ω := Finset.sum_le_sum_of_subset_of_nonneg
      (fun ω' h => by simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) (fun i _ _ => hw i)
    have h3 := hpos ω hω hwp
    have ht : 0 < Q (X ω) ω * w864074 ω / w503704 ω := div_pos (mul_pos h3 (h1.trans_le h2)) h1
    have hl := Real.log_le_sub_one_of_pos ht
    rw [Real.log_div (mul_pos h3 (h1.trans_le h2)).ne' h1.ne', Real.log_mul h3.ne' (h1.trans_le h2).ne'] at hl
    nlinarith
  have w423081 : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * w864074 ω / w503704 ω) ≤ 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := μ.supp.image Y)
      (fun ω hω => Finset.mem_image_of_mem Y hω)]
    calc _ ≤ ∑ b ∈ μ.supp.image Y, ∑ ω ∈ μ.supp with Y ω = b, μ.w ω := by
          refine Finset.sum_le_sum fun b hb => ?_
          obtain ⟨w644953, w829183, rfl⟩ := Finset.mem_image.mp hb
          set s := μ.supp.filter fun ω => Y ω = Y w644953 with hs
          set c : α → ℝ := fun a => ∑ ω ∈ s with X ω = a, μ.w ω with hc
          have w220495 : ∀ ω ∈ s, μ.w ω * (Q (X ω) ω * w864074 ω / w503704 ω) =
              (∑ ω ∈ s, μ.w ω) * (μ.w ω * (Q (X ω) w644953 / c (X ω))) := by
            intro ω w405068
            obtain ⟨hω, hY⟩ := Finset.mem_filter.mp w405068
            have e1 : w864074 ω = ∑ ω ∈ s, μ.w ω := by
              simp only [w395747, w403676.w987722, hs, hY]
            have e2 : w503704 ω = c (X ω) := by
              simp only [w382085, w403676.w987722, hc, hs, Finset.filter_filter, hY]
              congr 1
              ext ω'
              simp only [Finset.mem_filter]
              tauto
            rw [e1, e2, hQ ω hω w644953 w829183 hY]
            ring
          rw [Finset.sum_congr rfl w220495, ← Finset.mul_sum]
          have hP : 0 ≤ ∑ ω ∈ s, μ.w ω := Finset.sum_nonneg fun i _ => hw i
          refine mul_le_of_le_one_right hP ?_
          rw [← w991277 s μ.w X (fun a => Q a w644953 / c a)]
          refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hsum w644953 w829183)
          rcases eq_or_ne (c a) 0 with h | h
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, h, mul_zero]
            exact w201631 w644953 w829183 a
          · rw [show (∑ ω ∈ s with X ω = a, μ.w ω) = c a from rfl, div_mul_cancel₀ _ h]
      _ = 1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem Y hω)]
          exact hμ.2
  rw [w037818]
  calc _ ≤ ∑ ω ∈ μ.supp, (μ.w ω * -Real.log (Q (X ω) ω) +
        (μ.w ω * (Q (X ω) ω * w864074 ω / w503704 ω) - μ.w ω)) := Finset.sum_le_sum w167635
    _ = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) ω) +
        (∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) ω * w864074 ω / w503704 ω) - ∑ ω ∈ μ.supp, μ.w ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ _ := by rw [hμ.2]; linarith

theorem w611844 {μ₁ : w403676 Ω₁} {μ₂ : w403676 Ω₂} (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) : (μ₁.v227210 μ₂).w249543 := by
  refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
  show ∑ p ∈ μ₁.supp ×ˢ μ₂.supp, μ₁.w p.1 * μ₂.w p.2 = 1
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

theorem w149257 (μ : w403676 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (T : Finset α) (E : Ω → Prop) :
    ∑ a ∈ T, μ.w987722 (fun ω => X ω = a ∧ E ω) ≤ μ.w987722 E := by
  set s := μ.supp.filter fun ω => E ω ∧ X ω ∈ T
  have e : ∀ a ∈ T, μ.w987722 (fun ω => X ω = a ∧ E ω) = ∑ ω ∈ s with X ω = a, μ.w ω := by
    intro a ha
    unfold w403676.w987722
    congr 1
    ext ω
    simp only [s, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl, hE⟩; exact ⟨⟨h, hE, ha⟩, rfl⟩
    · rintro ⟨⟨h, hE, _⟩, rfl⟩; exact ⟨h, rfl, hE⟩
  rw [Finset.sum_congr rfl e]
  calc _ = ∑ ω ∈ s, μ.w ω := by
        convert Finset.sum_fiberwise_of_maps_to (g := X) (s := s) (t := T)
          (fun ω hω => by simp only [s, Finset.mem_filter] at hω; exact hω.2.2) μ.w
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun ω h => by simp only [s, Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.1⟩) (fun i _ _ => hμ i)

theorem w339881 (μ : w403676 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hw : 0 < μ.w ω) (hE : E ω) : 0 < μ.w987722 E :=
  lt_of_lt_of_le hw (Finset.single_le_sum (f := μ.w) (fun i _ => hμ i)
    (by simp only [Finset.mem_filter]; exact ⟨hω, hE⟩))

theorem w749940 (μ : w403676 Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.w987722 E ≤ μ.w987722 F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun i _ _ => hμ i)

end w387988.w898504.w696229
