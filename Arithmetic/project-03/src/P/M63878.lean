module
public import P.M56912
public import P.M76293

@[expose] public section

noncomputable section
namespace w387988.w898504.w611635
open Finset Real
open scoped Classical

variable {Ω β : Type}

theorem w554370 (μ : w403676 Ω) (hμ : μ.w249543) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.w974530 B Y ≤ ∑ y ∈ μ.supp.image Y, ((μ.w987722 fun ω => B ω ∧ Y ω = y) * -Real.log (q y) +
      (μ.w987722 fun ω => ¬ B ω ∧ Y ω = y) * -Real.log (1 - q y)) := by
  unfold w403676.w974530
  rw [w520756.w786188]
  unfold w403676.w536605
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsplit := w520756.w485708 μ B (fun ω => Y ω = y)
  have ha : 0 ≤ μ.w987722 fun ω => B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  have hb : 0 ≤ μ.w987722 fun ω => ¬ B ω ∧ Y ω = y := Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [← hsplit]
  exact w136416.w743922 ha hb (hq y).1 (hq y).2

theorem w535426 (μ : w403676 Ω) (E : Ω → Prop) (Y : Ω → β) (f : β → ℝ) :
    ∑ y ∈ μ.supp.image Y, (μ.w987722 fun ω => E ω ∧ Y ω = y) * f y = ∑ ω ∈ μ.supp with E ω, μ.w ω * f (Y ω) := by
  unfold w403676.w987722
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter] at hω
  rw [hω.2.2]

theorem w140180 (μ : w403676 Ω) (hμ : μ.w249543) (B : Ω → Prop) (Y : Ω → β) (q : β → ℝ)
    (hq : ∀ y, 0 < q y ∧ q y < 1) :
    μ.w974530 B Y ≤ μ.v359787 fun ω => if B ω then -Real.log (q (Y ω)) else -Real.log (1 - q (Y ω)) := by
  refine (w554370 μ hμ B Y q hq).trans_eq ?_
  rw [Finset.sum_add_distrib, w535426 μ B Y (fun y => -Real.log (q y)),
    w535426 μ (fun ω => ¬ B ω) Y (fun y => -Real.log (1 - q y))]
  unfold w403676.v359787
  rw [← Finset.sum_filter_add_sum_filter_not μ.supp B]
  congr 1 <;> refine Finset.sum_congr (by ext; simp) fun ω hω => ?_ <;> simp only [Finset.mem_filter] at hω <;> simp [hω.2]

end w387988.w898504.w611635
