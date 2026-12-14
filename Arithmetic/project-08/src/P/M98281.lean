import P.M59825

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field

theorem w922372 : w672904 := by
  intro hC hR hD F K _ _ _ _ g D y
  refine ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => e ▸ D.w553080 f hf⟩
  obtain ⟨_, -, -, hI⟩ := hR F K g D
  obtain ⟨t, n⟩ := D.w580842
  obtain ⟨t', n'⟩ := D.w152239
  obtain ⟨-, -, -, hP, -⟩ := hC F K _ t n
  obtain ⟨-, -, -, hP', hE⟩ := hC D.κ D.L _ t' n'
  obtain ⟨m, ⟨⟨hm, e'⟩, e⟩, hg⟩ := ((((hE y hy).and (D.w236986.2.2 _ D.regular.1).2.2).and
    (D.w236986.1.2 _ fun h => D.regular.1 (D.w438523 _ h)).2.2).and (eventually_gt_atTop g)).exists
  have hpos : 0 < finrank F (w146028 F D.φ.1 m) := by
    have := finrank_pos (R := F⟮D.φ.1⟯) (M := K)
    nlinarith
  obtain ⟨W, hW, hd⟩ := hD F K g D _ (Module.finite_of_finrank_pos hpos)
  rw [D.regular.2] at e'
  have := Module.finite_of_finrank_pos (R := D.κ) (M := w146028 D.κ (D.ρ D.φ) m) (by omega)
  have key : W = w146028 D.κ (D.ρ D.φ) m := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h1, h2⟩ := (hP m f).1 hf
    refine (hP' m _).2 ⟨D.w553080 f (((hI _ (.inl rfl)).2 _).2 ⟨f.2, h1⟩), ?_⟩
    have h : IsIntegral (Algebra.adjoin D.κ {D.ρ D.v308409}) (D.ρ (f * D.v308409 ^ m)) :=
      D.swap.w553080 (f * D.v308409 ^ m) (((hI _ (.inr rfl)).2 _).2
        ⟨(f * D.v308409 ^ m).2, by simpa [v760493.v308409, div_eq_mul_inv] using h2⟩)
    rwa [map_mul, map_pow, D.w356003, inv_pow, ← div_eq_mul_inv] at h
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hm)
  exact ⟨f, ((hI _ (.inl rfl)).2 _).2 ⟨f.2, ((hP m f).1 hf).1⟩, rfl⟩

end w439130.w705092.Field
