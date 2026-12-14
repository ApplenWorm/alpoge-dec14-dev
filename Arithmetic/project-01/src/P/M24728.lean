import P.M69158

open MvPolynomial w439130 w439130.V.w052580 w439130.w772194

namespace w341306

theorem w062713 : w733592.w665913 → w799124 → w023433 → w838732 := by
  intro w379032 w510753 w557745 K ι _ _ _ s p m x ψ τ f w902116 w155750 ind w085608 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, w837908, hπ, w579066, alt, w710273, -⟩ := w557745 K ι s x ψ w902116 w155750
  obtain ⟨e, q, c, c0, hq⟩ := w441309.w382262 Y.x_zero Y.w501751 fun i => f * v122109 τ i
  obtain ⟨G, g, -, w586492, h⟩ := w379032 ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (w441309.v892529 w510753 w579066 alt p0 ind w085608 fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := w441309.pull w837908 hπ c0 w085608 (fun i => (hq i).2) w586492
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, w573381⟩
  obtain ⟨t1, t2, w823203, w748634, w874698⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, w823203, w710273 F T y on good, fun i => by rw [w573381, w874698, div_mul_cancel₀ _ w748634]⟩

end w341306
