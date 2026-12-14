import P.M91209
import P.M58420

open MvPolynomial w439130 w439130.V.w052580 w439130.w772194

namespace w341306

theorem w441309.v892529 (w510753 : w799124) {K : Type} [Field K] [CharZero K] {p m : ℕ} {τ : Fin p → K} {f : K} {Y : v827334 ℚ K} {Δ : w733592.w546665 Y} {j : Fin Δ.count}
    {U : ValuationSubring K → Prop} (w579066 : Δ.weight j = 0) (alt : ∀ O, Over ℚ O → U O ∨ ∃ w, Δ.w148481 O j w ∧ O.valuation w < 1) (p0 : 0 < p)
    (ind : AlgebraicIndependent ℚ τ) (w085608 : f ≠ 0) (fr : ∀ O, Over ℚ O → ∃ ρ, Frame ℚ O {z | U O → O.valuation z = 1} τ ρ ∧ ∀ i, f * v122109 τ i * ρ ^ m ∈ O) :
    Δ.w778047 m τ fun i => f * v122109 τ i := by
  refine ⟨p0, (w510753 ℚ K p m τ f).1 ind w085608, fun i O o => ?_⟩
  obtain ⟨ρ, a, b⟩ := fr O o
  obtain ⟨t, c, z, c1, w617143, e⟩ := (w510753 ℚ K p m τ (f * v122109 τ i)).2 O _ ρ o a (b i)
  have l : ∀ a, O.valuation (c a) ^ Δ.level ≤ 1 := fun a => pow_le_one' ((O.valuation_le_one_iff _).2 (c1 a)) _
  rcases alt O o with g | g
  · exact ⟨t, c, z, fun _ _ _ => none, fun a e i => (w617143 a e i).2 g, fun a => (l a).trans_eq (by simp), e⟩
  · exact ⟨t, c, z, fun _ _ _ => some j, fun _ _ _ => Or.inr ⟨w579066, g⟩, fun a => (l a).trans_eq (by simp [w579066]), e⟩

theorem w556089 : w733592.w151512 → w799124 → w023433 → w562887 := by
  intro w941228 w510753 w557745 K ι _ _ _ s p m x ψ τ f w902116 w155750 ind w085608 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ a => a.elim0⟩⟩
  obtain ⟨Y, Δ, j, π, w837908, hπ, w579066, alt, -, w757149⟩ := w557745 K ι s x ψ w902116 w155750
  obtain ⟨e, q, c, c0, hq⟩ := w441309.w382262 Y.x_zero Y.w501751 fun i => f * v122109 τ i
  obtain ⟨G, g, -, w586492, h⟩ := w941228 ℚ K Y Δ p m e τ _ q c (w441309.v892529 w510753 w579066 alt p0 ind w085608 fr) hq 1 one_pos
  obtain ⟨u, w, u0, hw, t⟩ := w441309.pull w837908 hπ c0 w085608 (fun i => (hq i).2) w586492
  refine ⟨u, w, u0, hw, fun r => ?_⟩
  obtain ⟨C, h⟩ := h r
  refine ⟨2 * m * r + |C|, fun F _ _ y N hr w314287 on n good a => ?_⟩
  obtain ⟨t1, t2, w823203, -, w874698⟩ := t F y _ rfl on n
  have b := w757149 F y N w314287 on good
  rw [hr] at b
  rw [w874698]
  exact w441309.bound (h F hr _ ⟨t1, fun P _ _ => t2 P⟩ w823203) b a

end w341306
