module
public import P.M72248

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w265606 (hC : w600772) (n : ℕ) (ρ : List w310290) :
    ∀ (J : Ideal (MvPolynomial (Fin n) ℤ)) (w436464 : List w310290),
      Ideal.ofList ((ρ ++ w436464).map (w310290.v324270 n)) = J →
      ∃ l : List w374183,
        (∀ t < l.length, (l.getD t default).check n ρ
          (w436464 ++ (l.map (w374183.w478615 n)).take t) = true) ∧
        ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList
          ((ρ ++ w436464 ++ l.map (w374183.w478615 n)).map (w310290.v324270 n)) := by
  intro J
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro w436464 w513829
  by_cases h : ∃ c : ℤ, c ≠ 0 ∧ C c ∈ Ideal.ofList ((ρ ++ w436464).map (w310290.v324270 n))
  · refine ⟨[], fun t ht => absurd ht (Nat.not_lt_zero _), ?_⟩
    simpa using h
  · simp only [not_exists, not_and] at h
    obtain ⟨s, hs, hnot⟩ := hC n ρ w436464 fun c hc => by
      by_contra hc0
      exact h c hc0 hc
    have hlt : J < Ideal.ofList
        ((ρ ++ (w436464 ++ [s.w478615 n])).map (w310290.v324270 n)) := by
      rw [← w513829]
      refine lt_of_le_of_ne ?_ ?_
      · apply Ideal.span_mono
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_append] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, by tauto, rfl⟩
      · intro heq
        apply hnot
        rw [heq]
        apply Ideal.subset_span
        simp
    obtain ⟨l', hl', c, hc, hmem⟩ := ih _ hlt (w436464 ++ [s.w478615 n]) rfl
    refine ⟨s :: l', ?_, c, hc, ?_⟩
    · intro t ht
      cases t with
      | zero => simpa using hs
      | succ t =>
        have := hl' t (by simpa using ht)
        simpa [List.take_succ_cons, List.append_assoc] using this
    · simpa [List.append_assoc] using hmem

theorem w458399 : w053537 := by
  intro hS hN hC n ρ
  obtain ⟨w081924, -, -, -, hconst, -, -, -, -, hsum, w646084, -⟩ := id hS
  obtain ⟨l, hl, c, hc, hmem⟩ := w265606 hC n ρ _ [] rfl
  simp only [List.append_nil] at hmem
  obtain ⟨cs, hlen, hcs⟩ := (hN hS).2 n (ρ ++ l.map (w374183.w478615 n)) (C c) hmem
  have w034147 : (cs.take ρ.length).length = ρ.length := by
    simp [hlen]
  have w369614 : (cs.drop ρ.length).length = l.length := by
    simp [hlen]
  have hsplit : cs.zip (ρ ++ l.map (w374183.w478615 n)) =
      (cs.take ρ.length).zip ρ ++
        (cs.drop ρ.length).zip (l.map (w374183.w478615 n)) := by
    rw [← List.zip_append w034147, List.take_append_drop]
  rw [hsplit, hsum, List.map_append, List.sum_append] at hcs
  have heq : w310290.w437927 n (w310290.add (w310290.w004896 ((cs.take ρ.length).zip ρ))
      (w310290.w004896 ((cs.drop ρ.length).zip (l.map (w374183.w478615 n)))))
      (w310290.const c) = true := by
    rw [w646084, w081924, hsum, hsum, hconst]
    exact hcs
  have w264725 : ((List.range l.length).all fun t =>
      (l.getD t default).check n ρ ((l.map (w374183.w478615 n)).take t)) = true := by
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    simpa using hl t ht
  refine ⟨(l, cs.take ρ.length, cs.drop ρ.length, c), ?_⟩
  simp only [w683990, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hc, w034147⟩, w369614⟩, heq⟩, w264725⟩

end w439130.w611278
