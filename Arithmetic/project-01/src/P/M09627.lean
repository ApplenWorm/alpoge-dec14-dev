import P.M79335

namespace w439130.v274497

theorem w063338 : w886472 := by
  intro L _ v s N b w573381 hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := w573381.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i) Finset.univ_nonempty
  refine hσ.trans ?_
  have w997474 : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, w997474, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end w439130.v274497
