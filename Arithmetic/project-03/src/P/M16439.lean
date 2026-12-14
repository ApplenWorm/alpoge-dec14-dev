module
public import P.M77800
public import P.M90108

@[expose] public section

noncomputable section
namespace w387988.w898504.w386341
open Finset Real
open scoped Classical

variable {Ω α : Type}

theorem w209161 (s t : Finset Ω) (w082701 : t ⊆ s) (Z : Ω → α) (z : α) :
    (w403676.v656763 s).w987722 (fun ω => Z ω = z ∧ ω ∈ t) =
      (#t / #s : ℝ) * (w403676.v656763 t).w987722 fun ω => Z ω = z := by
  rw [w099631.w693795, w099631.w693795]
  have key : (#(t.filter fun ω => Z ω = z) : ℝ) / #s =
      (#t / #s : ℝ) * (#(t.filter fun ω => Z ω = z) / #t) := by
    rcases Nat.eq_zero_or_pos #t with ht | ht
    · have : t = ∅ := card_eq_zero.1 ht
      simp [this]
    · have ht' : (#t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp
  convert key using 3
  refine congrArg card ?_
  ext ω
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨w082701 h.1, h.2, h.1⟩⟩

theorem w701192 (t : Finset Ω) (ht : t.Nonempty) (Z : Ω → α) {S : Finset α} (hS : t.image Z ⊆ S) :
    ∑ z ∈ S, (w403676.v656763 t).w987722 (fun ω => Z ω = z) = 1 := by
  simp only [w099631.w693795, ← sum_div]
  have w428092 : ∀ ω ∈ t, Z ω ∈ S := fun ω hω => hS (mem_image_of_mem Z hω)
  have hcard : ∑ z ∈ S, (#(t.filter fun ω => Z ω = z) : ℝ) = #t := by
    exact_mod_cast (card_eq_sum_card_fiberwise w428092).symm
  rw [hcard, div_self (by exact_mod_cast ht.card_pos.ne')]

theorem w280363 (s t : Finset Ω) (w082701 : t ⊆ s) (Z : Ω → α) :
    (w403676.v656763 s).w536605 (fun ω => (Z ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (w403676.v656763 t).w536605 Z + (#(s \ t) / #s : ℝ) * (w403676.v656763 (s \ t)).w536605 Z +
        (w403676.v656763 s).w536605 (fun ω => decide (ω ∈ t)) := by
  set S := s.image Z
  rw [w099631.w250369 _ _ (s := S ×ˢ {true, false}) (by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      simp only [mem_product, mem_insert, mem_singleton]
      exact ⟨mem_image_of_mem Z hω, by cases decide (ω ∈ t) <;> simp⟩), sum_product,
    w099631.w250369 (w403676.v656763 s) (fun ω => decide (ω ∈ t)) (s := {true, false})
      (fun b _ => by cases b <;> simp)]
  have hdiff : s \ t ⊆ s := sdiff_subset
  have hT : ∀ z, ((w403676.v656763 s).w987722 fun ω => (Z ω, decide (ω ∈ t)) = (z, true)) =
      (#t / #s : ℝ) * (w403676.v656763 t).w987722 fun ω => Z ω = z := by
    intro z
    rw [← w209161 s t w082701 Z z]
    unfold w403676.w987722
    exact sum_congr (by ext ω; simp) fun _ _ => rfl
  have hF : ∀ z, ((w403676.v656763 s).w987722 fun ω => (Z ω, decide (ω ∈ t)) = (z, false)) =
      (#(s \ t) / #s : ℝ) * (w403676.v656763 (s \ t)).w987722 fun ω => Z ω = z := by
    intro z
    rw [← w209161 s (s \ t) hdiff Z z]
    unfold w403676.w987722
    refine sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_sdiff, w403676.v656763, Prod.mk.injEq, decide_eq_false_iff_not]
    tauto
  have w153368 : ((w403676.v656763 s).w987722 fun ω => decide (ω ∈ t) = true) = #t / #s := by
    rw [w099631.w693795]
    simp only [decide_eq_true_eq]
    have w107372 : (s.filter fun ω => ω ∈ t) = t := by
      ext ω
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨w082701 h, h⟩⟩
    rw [w107372]
  have w384548 : ((w403676.v656763 s).w987722 fun ω => decide (ω ∈ t) = false) = #(s \ t) / #s := by
    rw [w099631.w693795]
    simp only [decide_eq_false_iff_not]
    have w107372 : (s.filter fun ω => ω ∉ t) = s \ t := by
      ext ω
      simp [mem_sdiff]
    rw [w107372]
  have w998640 : ∀ (u : Finset Ω), u ⊆ s → ∑ z ∈ S, negMulLog ((#u / #s : ℝ) * (w403676.v656763 u).w987722 fun ω => Z ω = z) =
      (#u / #s : ℝ) * (w403676.v656763 u).w536605 Z + negMulLog (#u / #s : ℝ) := by
    intro u hus
    have w902299 : (w403676.v656763 u).supp.image Z ⊆ S := image_subset_image hus
    rw [w099631.w250369 _ _ w902299, mul_sum]
    simp only [negMulLog_mul, sum_add_distrib, ← sum_mul]
    rw [add_comm]
    congr 1
    rcases u.eq_empty_or_nonempty with hu | hu
    · simp [hu]
    · rw [w701192 u hu Z w902299, one_mul]
  simp only [sum_insert (show true ∉ ({false} : Finset Bool) by simp), sum_singleton, hT, hF, w153368, w384548]
  rw [sum_add_distrib, w998640 t w082701, w998640 (s \ t) hdiff]
  ring

theorem w089765 {β : Type} (μ : w403676 Ω) (X : Ω → α) {f : α → β} (hf : Function.Injective f) :
    μ.w536605 (fun ω => f (X ω)) = μ.w536605 X := by
  rw [w099631.w250369 μ (fun ω => f (X ω)) (s := (μ.supp.image X).image f) ?_,
    w099631.w250369 μ X (s := μ.supp.image X) ?_, sum_image fun x _ y _ h => hf h]
  · refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold w403676.w987722
    exact sum_congr (by ext ω; simp [hf.eq_iff]) fun _ _ => rfl
  · intro y hy
    simp only [mem_image] at hy ⊢
    obtain ⟨ω, hω, rfl⟩ := hy
    exact ⟨ω, hω, rfl⟩
  · intro y hy
    simpa using hy

theorem w783005 {β : Type} (s t : Finset Ω) (w082701 : t ⊆ s) (X : Ω → α) (Y : Ω → β) :
    (w403676.v656763 s).w974530 X (fun ω => (Y ω, decide (ω ∈ t))) =
      (#t / #s : ℝ) * (w403676.v656763 t).w974530 X Y + (#(s \ t) / #s : ℝ) * (w403676.v656763 (s \ t)).w974530 X Y := by
  unfold w403676.w974530
  have w812489 : (w403676.v656763 s).w536605 (fun ω => (X ω, (Y ω, decide (ω ∈ t)))) =
      (w403676.v656763 s).w536605 (fun ω => ((X ω, Y ω), decide (ω ∈ t))) := by
    have h := w089765 (w403676.v656763 s) (fun ω => ((X ω, Y ω), decide (ω ∈ t)))
      (f := fun p : (α × β) × Bool => (p.1.1, (p.1.2, p.2)))
      (fun p q h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)
    exact h
  rw [w812489, w280363 s t w082701 (fun ω => (X ω, Y ω)), w280363 s t w082701 Y]
  ring

end w387988.w898504.w386341
