module
public import P.M46448

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem w773425 {M Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : w464293 M Λ₁ s₁) (hs₂ : w464293 M Λ₂ s₂) {k : Type} [Field k]
    {a c d : ℂ → k} {e : ℕ} {l : k} (he : 0 < e) (hl : l ≠ 0) (h2 : (2 : k) ≠ 0)
    (w759487 : C l * w488802 a c d s₁ ^ e * w787782 a s₂ ^ e =
      C l * w488802 a c d s₂ ^ e * w787782 a s₁ ^ e)
    (ha : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice))
    (hcd : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u)
    (w937357 : ∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) : Λ₁.lattice ≤ Λ₂.lattice := by
  obtain ⟨-, -, w062385, w345841⟩ := hs₁
  obtain ⟨hle₂, w959408, -, -⟩ := hs₂
  have hsub : ∀ t ∈ s₁, t ∈ s₁ ∪ s₂ := fun t ht ↦ Finset.mem_union_left _ ht
  have hcard : ∀ t ∈ s₁, ((s₁.filter (fun u ↦ a u = a t)).card : k) ≠ 0 := by
    intro t ht
    set F := s₁.filter (fun u ↦ a u = a t)
    have htF : t ∈ F := Finset.mem_filter.mpr ⟨ht, rfl⟩
    have w112639 : F ⊆ insert t (F.filter (fun u ↦ t + u ∈ M.lattice)) := by
      intro u hu
      obtain ⟨hu₁, hau⟩ := Finset.mem_filter.mp hu
      rcases (ha t (hsub t ht) u (hsub u hu₁)).mp hau.symm with h | h
      · exact Finset.mem_insert.mpr (Or.inl (w062385 t ht u hu₁ h).symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, h⟩)
    have w399561 : (F.filter (fun u ↦ t + u ∈ M.lattice)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v w573381 ↦ ?_
      obtain ⟨hu', htu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv', htv⟩ := Finset.mem_filter.mp w573381
      refine w062385 u (Finset.mem_filter.mp hu').1 v (Finset.mem_filter.mp hv').1 ?_
      simpa using M.lattice.sub_mem htu htv
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨t, htF⟩
    have w400025 : F.card ≤ 2 :=
      (Finset.card_le_card w112639).trans ((Finset.card_insert_le _ _).trans (by omega))
    interval_cases F.card
    · simp
    · simpa using h2
  have hsum : ∀ t ∈ s₁, ∀ f : ℂ → k, (∀ u ∈ s₁, a u = a t → f u = f t) →
      ∑ u ∈ s₁.filter (fun u ↦ a u = a t), f u =
        ((s₁.filter (fun u ↦ a u = a t)).card : k) * f t := by
    intro t _ f hf
    rw [Finset.sum_congr rfl fun u hu ↦
      hf u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2, Finset.sum_const, nsmul_eq_mul]
  have hex := w793746 he hl w759487 fun t ht ↦ by
    rw [hsum t ht c fun u hu h ↦ (hcd u (hsub u hu) t (hsub t ht) h).1,
      hsum t ht d fun u hu h ↦ (hcd u (hsub u hu) t (hsub t ht) h).2]
    exact (w937357 t (hsub t ht)).imp (mul_ne_zero (hcard t ht)) (mul_ne_zero (hcard t ht))
  have hmem : ∀ t ∈ s₁, t ∈ Λ₂.lattice := by
    intro t ht
    obtain ⟨u, hu, hau⟩ := hex t ht
    have hu₂ := (w959408 u hu).1
    rcases (ha t (hsub t ht) u (Finset.mem_union_right _ hu)).mp hau.symm with h | h
    · simpa using Λ₂.lattice.add_mem (hle₂ h) hu₂
    · simpa using Λ₂.lattice.sub_mem (hle₂ h) hu₂
  intro z hz
  rcases w345841 z hz with h | ⟨t, ht, h⟩
  · exact hle₂ h
  · simpa using Λ₂.lattice.add_mem (hle₂ h) (hmem t ht)

theorem w611962 {M Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : w464293 M Λ₁ s₁) (hs₂ : w464293 M Λ₂ s₂) {k : Type} [Field k]
    {a c d : ℂ → k} {e : ℕ} {l : k} (he : 0 < e) (hl : l ≠ 0) (h2 : (2 : k) ≠ 0)
    (w759487 : C l * w488802 a c d s₁ ^ e * w787782 a s₂ ^ e =
      C l * w488802 a c d s₂ ^ e * w787782 a s₁ ^ e)
    (ha : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice))
    (hcd : ∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u)
    (w937357 : ∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) : Λ₁.lattice = Λ₂.lattice := by
  refine le_antisymm (w773425 hs₁ hs₂ he hl h2 w759487 ha hcd w937357) ?_
  rw [Finset.union_comm] at ha hcd w937357
  exact w773425 hs₂ hs₁ he hl h2 w759487.symm ha hcd w937357

end w387988.v622112
