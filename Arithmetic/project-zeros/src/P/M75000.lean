module

public import P.M52716
public import P.M60454

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w123363

theorem w646480 {y : h.W.M.F} (hy : h.w152852 y) (A : ℝ≥0) : h.w152852 (y.v311397 A) := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [w560912.w664324]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · rw [w560912.w664324]
    split_ifs
    · exact v747052.v968609.top _
    · exact hy.2 a
    · exact v747052.v968609.bot _

theorem w545799 : h.w152852 (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [w560912.w767154]
    split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [w560912.w767154]
    split_ifs
    · exact v747052.v968609.top _
    · exact v747052.v968609.bot _

theorem w135179 {k : ℕ} (z : Fin k → h.W.M.F) (hf : ∀ v, h.w152852 (z v)) (b : ℕ) : h.W.v968609 (v515891 h z b) :=
  w222217.w158285 h.toExt _ fun p => (hf p.1).2 _

theorem w009076 : 0 ≤ h.W.M.v296260 := by
  have h1 : w322504.w553964 (⊥ : h.W.M.Sub Unit) ≤ w322504.w553964 (⊤ : h.W.M.Sub Unit) := w322504.w367611.monotone bot_le
  rw [w322504.w629957] at h1
  exact h1

theorem w450767 {ι : Type} [Fintype ι] (S T : h.W.M.Sub ι) :
    w322504.w553964 S - w322504.w553964 (S ⊓ T) ≤ Fintype.card ι * h.W.M.v296260 := by
  have h0 : w322504.w553964 (⊥ : h.W.M.Sub ι) ≤ w322504.w553964 (S ⊓ T) := w322504.w367611.monotone bot_le
  have h1 : w322504.w553964 S ≤ w322504.w553964 (⊤ : h.W.M.Sub ι) := w322504.w367611.monotone le_top
  rw [w322504.w629957] at h0
  rw [w322504.w038050] at h1
  linarith

end w123363

open w123363 in
theorem w754964 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.w555175 k), E.H ≤ H → E.w932892 (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.w152852 (z v)) → -C ≤ v231836 h E (w278077 h z 1) 1 := by
  obtain ⟨C₁, hC₁, w424931⟩ := w271932 h k H
  set K : ℝ := (Fintype.card (Fin k × Fin (2 * 1)) : ℝ) * h.W.M.v296260 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (w009076 h)
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C₁ * (2 * K) + C₁ * Real.log 2, add_nonneg (mul_nonneg hC₁ (by linarith)) (mul_nonneg hC₁ w667311), ?_⟩
  intro E hE h₀ z hz
  have w100591 : ∀ v, h.w152852 (w278077 h z 1 v) := fun v => w646480 h (hz v) _
  have h3 := w424931 E hE h₀ 1 le_rfl (w278077 h z 1) (fun _ => (0 : h.W.M.F)) (w135179 h _ w100591 1)
    (w135179 h _ (fun _ => w545799 h) 1)
  rw [w291986.w271979 h E h₀] at h3
  have hA := w450767 h (v515891 h (w278077 h z 1) 1) (v515891 h (fun _ => (0 : h.W.M.F)) 1)
  have hB := w450767 h (v515891 h (fun _ => (0 : h.W.M.F)) 1) (v515891 h (w278077 h z 1) 1)
  rw [inf_comm] at hB
  simp only [Nat.cast_one, mul_one] at h3
  have hsum : C₁ * ((w322504.w553964 (v515891 h (w278077 h z 1) 1) - w322504.w553964 (v515891 h (w278077 h z 1) 1 ⊓ v515891 h (fun _ => (0 : h.W.M.F)) 1)) +
      (w322504.w553964 (v515891 h (fun _ => (0 : h.W.M.F)) 1) -
        w322504.w553964 (v515891 h (w278077 h z 1) 1 ⊓ v515891 h (fun _ => (0 : h.W.M.F)) 1))) ≤ C₁ * (2 * K) :=
    mul_le_mul_of_nonneg_left (by rw [hK]; linarith) hC₁
  linarith

end w920300.v493898.w704916
