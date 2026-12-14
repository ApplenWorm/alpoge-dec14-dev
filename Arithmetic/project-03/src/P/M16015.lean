module
public import P.M46938

@[expose] public section

noncomputable section
namespace w387988.w898504.w403676.w965567
open Finset Real
open scoped Classical
variable {Ω α β γ : Type}

theorem w967179 [DecidableEq γ] (μ : w403676 Ω) (U : Ω → γ) (F : γ → ℝ) :
    ∑ ω ∈ μ.supp, μ.w ω * F (U ω) = ∑ u ∈ μ.supp.image U, μ.w987722 (fun ω => U ω = u) * F u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := μ.supp.image U) (fun ω h => mem_image_of_mem U h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [w987722, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun ω h => ?_
  · ext; simp
  · simp only [Finset.mem_filter] at h; rw [h.2]

theorem w995869 [DecidableEq γ] (μ : w403676 Ω) (U : Ω → γ) :
    ∑ u ∈ μ.supp.image U, μ.w987722 (fun ω => U ω = u) = ∑ ω ∈ μ.supp, μ.w ω := by
  simpa using (w967179 μ U (fun _ => (1 : ℝ))).symm

theorem w931818 (μ : w403676 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hw ω

theorem w007673 (μ : w403676 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (h : ω ∈ μ.supp) (hE : E ω) :
    μ.w ω ≤ μ.w987722 E :=
  Finset.single_le_sum (f := μ.w) (fun ω _ => hw ω) (mem_filter.2 ⟨h, hE⟩)

theorem w915344 (μ : w403676 Ω) (X : Ω → α) :
    μ.w536605 X = ∑ ω ∈ μ.supp, μ.w ω * -Real.log (μ.w987722 fun ω' => X ω' = X ω) := by
  rw [w967179 μ X (fun x => -Real.log (μ.w987722 fun ω' => X ω' = x)), w536605]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [negMulLog]; ring

theorem w009734 (μ : w403676 Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (X : Ω → α) (Y : Ω → β) :
    μ.w974530 X Y = ∑ ω ∈ μ.supp, μ.w ω *
      -Real.log (μ.w987722 (fun ω' => X ω' = X ω ∧ Y ω' = Y ω) / μ.w987722 (fun ω' => Y ω' = Y ω)) := by
  rw [w974530, w915344, w915344, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω h => ?_
  rcases (hw ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 := w007673 μ hw h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩
  have h2 := w007673 μ hw h (E := fun ω' => Y ω' = Y ω) rfl
  rw [Real.log_div (by linarith) (by linarith)]
  simp only [Prod.mk.injEq]
  ring

theorem w922613 (μ : w403676 Ω) (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β) (Q : α → β → ℝ)
    (w307765 : ∀ a b, 0 ≤ Q a b) (w146387 : ∀ b, ∑ a ∈ μ.supp.image X, Q a b ≤ 1)
    (hpos : ∀ ω ∈ μ.supp, 0 < μ.w ω → 0 < Q (X ω) (Y ω)) :
    μ.w974530 X Y ≤ ∑ ω ∈ μ.supp, μ.w ω * -Real.log (Q (X ω) (Y ω)) := by
  set w260135 : α → β → ℝ := fun a b => μ.w987722 (fun ω' => X ω' = a ∧ Y ω' = b) with hP2
  set w047994 : β → ℝ := fun b => μ.w987722 (fun ω' => Y ω' = b) with hP1
  have key : ∀ ω ∈ μ.supp, μ.w ω * -Real.log (w260135 (X ω) (Y ω) / w047994 (Y ω)) -
      μ.w ω * -Real.log (Q (X ω) (Y ω)) ≤
      μ.w ω * (Q (X ω) (Y ω) * w047994 (Y ω) / w260135 (X ω) (Y ω)) - μ.w ω := by
    intro ω h
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    have h1 : 0 < w260135 (X ω) (Y ω) := lt_of_lt_of_le h0 (w007673 μ hμ.1 h (E := fun ω' => X ω' = X ω ∧ Y ω' = Y ω) ⟨rfl, rfl⟩)
    have h2 : 0 < w047994 (Y ω) := lt_of_lt_of_le h0 (w007673 μ hμ.1 h (E := fun ω' => Y ω' = Y ω) rfl)
    have hq := hpos ω h h0
    have hl := Real.log_le_sub_one_of_pos
      (show 0 < Q (X ω) (Y ω) * w047994 (Y ω) / w260135 (X ω) (Y ω) by positivity)
    rw [Real.log_div (by positivity) h1.ne', Real.log_mul hq.ne' h2.ne'] at hl
    rw [Real.log_div h1.ne' h2.ne']
    nlinarith
  rw [w009734 μ hμ.1]
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ.2] at hsum
  have hb : ∑ ω ∈ μ.supp, μ.w ω * (Q (X ω) (Y ω) * w047994 (Y ω) / w260135 (X ω) (Y ω)) ≤ 1 := by
    rw [w967179 μ (fun ω => (X ω, Y ω)) (fun p => Q p.1 p.2 * w047994 p.2 / w260135 p.1 p.2)]
    refine le_trans (Finset.sum_le_sum fun p _ => (?_ : _ ≤ Q p.1 p.2 * w047994 p.2)) ?_
    · have he : μ.w987722 (fun ω => (X ω, Y ω) = p) = w260135 p.1 p.2 := by
        simp only [hP2, Prod.ext_iff]
      rw [he]
      rcases eq_or_ne (w260135 p.1 p.2) 0 with h0 | h0
      · simp only [h0, zero_mul]
        exact mul_nonneg (w307765 _ _) (w931818 μ hμ.1 _)
      · rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self h0, mul_one]
    calc _ ≤ ∑ p ∈ (μ.supp.image X) ×ˢ (μ.supp.image Y), Q p.1 p.2 * w047994 p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (w307765 _ _) (w931818 μ hμ.1 _)
          intro p hp
          obtain ⟨ω, hω, rfl⟩ := mem_image.1 hp
          exact mem_product.2 ⟨mem_image_of_mem X hω, mem_image_of_mem Y hω⟩
      _ = ∑ b ∈ μ.supp.image Y, (∑ a ∈ μ.supp.image X, Q a b) * w047994 b := by
          rw [Finset.sum_product_right]
          simp only [Finset.sum_mul]
      _ ≤ ∑ b ∈ μ.supp.image Y, w047994 b := by
          refine Finset.sum_le_sum fun b _ => ?_
          have := w146387 b
          have := w931818 μ hμ.1 (fun ω' => Y ω' = b)
          nlinarith
      _ = 1 := by rw [w995869, hμ.2]
  linarith
