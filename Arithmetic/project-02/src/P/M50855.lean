import P.M25476

noncomputable section

open w439130.V.w052580 w439130.w633140

namespace w439130.w691679

theorem w690494 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (y : Fin p → K) :
    w611105 (v489398 L ![1 / ∏ i, y i] ![y]) := fun O _ =>
  ⟨1, ![1], ![y], fun a => by fin_cases a; exact O.one_mem, by simp [v489398]⟩

theorem w530299 {L K : Type} [Field L] [Field K] [Algebra L K] {X : v827334 L K} {Δ : w546665 X}
    {n p m : ℕ} {τ : Fin p → K} {f : Fin (p + 1) → K} (h : w981548 Δ n m τ f) :
    w258338 Δ n m (w172914 L p τ) f := h

theorem w513557 : w731189 (n := 0) (J := Unit) (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ => id)
    (fun _ _ _ => 1) (fun _ _ => 0) fun _ _ _ => 0 where
  isOpen _ _ := ⟨isOpen_univ, isOpen_univ, le_rfl⟩
  transition _ _ _ _ := ⟨trivial, rfl, differentiableAt_id⟩
  smooth _ _ := ⟨contDiffOn_const, fun _ _ => zero_le_one⟩
  agree _ _ _ _ _ := rfl
  support _ _ _ h := (h.2 trivial).elim
  compact _ := ⟨Set.univ, le_rfl, (Set.toFinite _).isCompact, fun _ h => (h.2 trivial).elim⟩
  w579535 _ _ _ := by simp
  w357069 _ := ⟨contDiffOn_const, fun _ => contDiffOn_const⟩
  w494150 _ _ _ _ := by simp
  top _ _ _ _ := by simp
  below _ _ _ _ _ := Subsingleton.elim _ _

end w439130.w691679
