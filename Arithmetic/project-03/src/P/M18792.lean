module
public import P.M63878

@[expose] public section

noncomputable section
namespace w387988.w898504.w451164
open Finset Real
open scoped Classical

private lemma w144088 {Ω : Type} (μ : w403676 Ω) (hμ : μ.w249543) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.w987722 E ≤ μ.w987722 F := by
  unfold w403676.w987722
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma w931818 {Ω : Type} (μ : w403676 Ω) (hμ : μ.w249543) (E : Ω → Prop) : 0 ≤ μ.w987722 E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

theorem w896841 (w727006 : w003576) {Ω δ γ : Type} (μ : w403676 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ)
    (hμ : μ.w249543) (w557112 : μ.w321621 W (fun ω => (c ω, Z ω + V ω))) (ρ : ℝ) (t q : δ → ℝ)
    (w846707 : ∀ l, 0 < t l) (w038255 : ∀ l, t l < 1) (w190203 : ∀ l, 0 < q l) (w094685 : ∀ l, q l < 1) :
    μ.w974530 (fun ω => ρ < (Z ω : ℝ)) W ≤ ∑ l ∈ μ.supp.image c,
      ((μ.w987722 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (t l) +
        (μ.w987722 fun ω => c ω = l) * -Real.log (1 - t l) +
        (μ.w987722 fun ω => c ω = l ∧ ρ < (Z ω : ℝ)) * -Real.log (q l) +
        (μ.w987722 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ)) * -Real.log (1 - q l)) := by
  let x : Ω → Prop := fun ω => ρ < (Z ω : ℝ)
  let Y : Ω → Prop × δ := fun ω => (ρ < ((Z ω + V ω : ℤ) : ℝ), c ω)
  let Q : Prop × δ → ℝ := fun y => if y.1 then q y.2 else t y.2
  have hQ : ∀ y, 0 < Q y ∧ Q y < 1 := by
    intro y; by_cases h : y.1 <;> simp [Q, h, w846707, w038255, w190203, w094685]
  have hdet' : μ.w321621 W Y := by
    intro ω hω ω' w399353 h
    have := w557112 ω hω ω' w399353 h
    simp only [Prod.mk.injEq] at this
    simp only [Y, this.1, this.2]
  have w586911 : μ.w974530 x W ≤ μ.w974530 x Y := (w727006 μ x Y W hμ).2.2.2.1 hdet'
  have w651658 := w611635.w554370 μ hμ x Y Q hQ
  have hnl : ∀ y, 0 ≤ -Real.log (Q y) ∧ 0 ≤ -Real.log (1 - Q y) := by
    intro y
    have h1 := hQ y
    exact ⟨by linarith [Real.log_nonpos h1.1.le h1.2.le],
      by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - Q y) (by linarith : 1 - Q y ≤ 1)]⟩
  have step3 : ∑ y ∈ μ.supp.image Y, ((μ.w987722 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.w987722 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) ≤
      ∑ y ∈ (Finset.univ : Finset Prop) ×ˢ μ.supp.image c, ((μ.w987722 fun ω => x ω ∧ Y ω = y) * -Real.log (Q y) +
      (μ.w987722 fun ω => ¬ x ω ∧ Y ω = y) * -Real.log (1 - Q y)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => ?_
    · intro y hy
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem c hω⟩
    · exact add_nonneg (mul_nonneg (w931818 μ hμ _) (hnl y).1) (mul_nonneg (w931818 μ hμ _) (hnl y).2)
  rw [Finset.sum_product_right] at step3
  calc μ.w974530 x W ≤ _ := w586911.trans w651658
    _ ≤ _ := by convert step3 using 3
    _ ≤ _ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Fintype.sum_Prop]
      have w869645 : Q (True, l) = q l := by simp [Q]
      have hQF : Q (False, l) = t l := by simp [Q]
      rw [w869645, hQF]
      have n1 := hnl (True, l)
      have w570428 := hnl (False, l)
      rw [w869645] at n1
      rw [hQF] at w570428
      have e1 : (μ.w987722 fun ω => x ω ∧ Y ω = (True, l)) ≤ μ.w987722 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) :=
        w144088 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1⟩
      have e2 : (μ.w987722 fun ω => ¬ x ω ∧ Y ω = (True, l)) ≤
          μ.w987722 fun ω => c ω = l ∧ ¬ ρ < (Z ω : ℝ) ∧ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        w144088 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_true] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have w694113 : (μ.w987722 fun ω => x ω ∧ Y ω = (False, l)) ≤
          μ.w987722 fun ω => c ω = l ∧ ρ < (Z ω : ℝ) ∧ ¬ ρ < ((Z ω + V ω : ℤ) : ℝ) :=
        w144088 μ hμ fun ω h => by
          simp only [x, Y, Prod.mk.injEq, eq_iff_iff, iff_false] at h
          exact ⟨h.2.2, h.1, h.2.1⟩
      have w033666 : (μ.w987722 fun ω => ¬ x ω ∧ Y ω = (False, l)) ≤ μ.w987722 fun ω => c ω = l :=
        w144088 μ hμ fun ω h => by
          simp only [Y, Prod.mk.injEq] at h
          exact h.2.2
      have f1 := mul_le_mul_of_nonneg_right e1 n1.1
      have f2 := mul_le_mul_of_nonneg_right e2 n1.2
      have w207706 := mul_le_mul_of_nonneg_right w694113 w570428.1
      have w816711 := mul_le_mul_of_nonneg_right w033666 w570428.2
      linarith

end w387988.w898504.w451164
