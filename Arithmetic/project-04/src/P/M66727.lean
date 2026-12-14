module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open MvPolynomial

private theorem w778699 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem w309937 {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
    (T : Finset (MvPolynomial σ ℤ)) (hT : ∀ G ∈ T, ∃ e, G.IsHomogeneous e ∧ P G) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, P (g j)) ∧ Set.range g = (T : Set _) := by
  refine ⟨T.card, fun j => (T.equivFin.symm j : MvPolynomial σ ℤ),
    fun j => Classical.choose (hT _ (T.equivFin.symm j).2),
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).1,
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).2, ?_⟩
  ext G
  constructor
  · rintro ⟨j, rfl⟩
    exact (T.equivFin.symm j).2
  · intro hG
    exact ⟨T.equivFin ⟨G, hG⟩, by simp⟩

theorem w093331 : w482833 := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, w477261⟩ := w778699
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.w799776 θ D G}
  obtain ⟨r, g, deg, hhom, w307406, hrange⟩ :=
    w309937 (P := V.w799776 θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, w307406, fun G e hG w573381 => ?_⟩
  rw [hrange, ← w477261]
  exact Ideal.subset_span ⟨e, hG, w573381⟩

end w439130.V.w052580
