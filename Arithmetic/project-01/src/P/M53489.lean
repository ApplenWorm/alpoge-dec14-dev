module

public import P.M72248

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

namespace w866350

variable {n : ℕ} (s : w866350 n)

private theorem w566639 (lam : Fin n → ℤ) (f : MvPolynomial (Fin n) ℤ) :
    w364020 lam (rename Fin.castSucc f) = f := by
  unfold w364020
  rw [aeval_rename]
  have : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext x
    simp
  rw [this, aeval_X_left_apply]

private theorem w282747 (w644103 : ∀ v ∈ s.leading.vars, s.w656135 v)
    (w756992 : ∀ v ∈ s.remainder.vars, s.w015783 v) :
    ∀ v ∈ s.w381559.vars, s.w015783 v := by
  classical
  intro v w573381
  have hv' := vars_add_subset _ _ w573381
  rcases Finset.mem_union.mp hv' with h1 | h1
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
    · exact (w644103 v h2).2
    · have h3 := vars_pow _ _ h2
      rw [vars_X] at h3
      rw [Finset.mem_singleton.mp h3]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne' hx
  · exact w756992 v h1

end w866350

theorem w600990 : w724639 := by
  classical
  intro w149453 w883164 n P s hs f hf
  obtain ⟨⟨-, w644103, w756992, w764981, w426778, w004183, -, -⟩, hG, hO, -, -, -, w159613⟩ := hs
  set f' : MvPolynomial (Fin (n + 1)) ℤ := rename Fin.castSucc f with hf'
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℤ) := P.comap (w364020 s.w192970)
  have w477261 : Ideal.span s.equations ≤ J := by
    rw [Ideal.span_le]
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hG
    · exact hO x hx
  have w411111 : f' ∈ J := by
    change w364020 s.w192970 f' ∈ P
    rw [hf', w866350.w566639]
    exact hf
  let X' : Finset (Fin (n + 1)) := s.others.map Fin.castSuccEmb
  let h : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.lastCases 0 s.w374670
  have hX' : ∀ v, v ∈ X' ↔ ∃ x ∈ s.others, v = x.castSucc := by
    intro v
    simp only [X', Finset.mem_map, Fin.castSuccEmb_apply]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, e.symm⟩⟩
  have hδ : ∀ v ∈ s.denominator.vars, v ∉ X' := by
    intro v w573381 w992246
    obtain ⟨x, hx, rfl⟩ := (hX' v).mp w992246
    exact (w426778 _ w573381).2 x hx rfl
  have hh : ∀ x ∈ X', ∀ v ∈ (h x).vars, v ∉ X' := by
    intro x hx v w573381 w992246
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    obtain ⟨y, hy, rfl⟩ := (hX' v).mp w992246
    simp only [h, Fin.lastCases_castSucc] at w573381
    exact w004183 x₀ hx₀ _ w573381 y hy rfl
  set t : ℕ := s.denominator.totalDegree + ∑ x ∈ X', (h x).totalDegree
  obtain ⟨q₁, e, w500296, -, -, hq₁⟩ := w149453 (Fin (n + 1)) ℤ X' s.denominator h t hδ hh
    (Nat.le_add_right _ _)
    (fun x hx => le_add_left (Finset.single_le_sum (f := fun x => (h x).totalDegree)
      (fun _ _ => Nat.zero_le _) hx)) f'
  have hsum : ∑ x ∈ X', e x * (s.denominator * X x - h x) ∈ Ideal.span s.equations := by
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    obtain ⟨x₀, hx₀, rfl⟩ := (hX' x).mp hx
    apply Ideal.subset_span
    have : s.denominator * X x₀.castSucc - h x₀.castSucc = s.w470166 x₀ := by
      simp [h, w866350.w470166]
    rw [this]
    exact Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx₀)
  set u : ℕ := s.leading.totalDegree + s.w381559.totalDegree
  obtain ⟨Q, r, w157548, w963299, -, -, -, w433663⟩ := w883164 (Fin (n + 1)) ℤ (Fin.last n) s.leading
    s.remainder s.degree u w764981 (fun v w573381 => (w644103 v w573381).1) (Nat.le_add_right _ _)
    (Nat.le_add_left _ _) q₁
  have w281082 : s.leading * X (Fin.last n) ^ s.degree + s.remainder = s.w381559 := rfl
  rw [w281082] at w157548 w433663
  have w961278 : s.w381559 ∈ Ideal.span s.equations :=
    Ideal.subset_span (Set.mem_insert _ _)
  have w610451 : q₁ ∈ J := by
    have : q₁ = s.denominator ^ f'.totalDegree * f' -
        ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← hq₁]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ w411111) (w477261 hsum)
  have w422802 : r ∈ J := by
    have : r = s.leading ^ (q₁.totalDegree + 1) * q₁ - Q * s.w381559 := by
      rw [w157548]; ring
    rw [this]
    exact J.sub_mem (J.mul_mem_left _ w610451) (J.mul_mem_left _ (w477261 w961278))
  have hr0 : r = 0 := by
    refine w159613 r ?_ w963299 w422802
    intro v w573381
    rcases w433663 v w573381 with h1 | h1
    · intro x hx hvx
      exact w500296 v h1 ((hX' v).mpr ⟨x, hx, hvx⟩)
    · exact s.w282747 w644103 w756992 v h1
  rw [hr0, add_zero] at w157548
  set k₁ : ℕ := q₁.totalDegree + 1
  set m : ℕ := f'.totalDegree
  have w137697 : s.leading ^ k₁ * s.denominator ^ m * f' ∈ Ideal.span s.equations := by
    have : s.leading ^ k₁ * s.denominator ^ m * f' = Q * s.w381559 +
        s.leading ^ k₁ * ∑ x ∈ X', e x * (s.denominator * X x - h x) := by
      rw [← w157548, ← hq₁]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ w961278) (Ideal.mul_mem_left _ _ hsum)
  refine ⟨k₁ + m, ?_⟩
  have : (s.leading * s.denominator) ^ (k₁ + m) * f' =
      s.leading ^ m * s.denominator ^ k₁ * (s.leading ^ k₁ * s.denominator ^ m * f') := by
    ring
  rw [this]
  exact Ideal.mul_mem_left _ _ w137697

end w439130.w611278
