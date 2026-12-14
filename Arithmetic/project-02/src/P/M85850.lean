module
public import P.M55332

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

namespace w196431

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hgg : g ≤ g')
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, w000881⟩ := h
  exact ⟨H, hH, ⟨w795580.trans hgg, hsum.trans (Nat.pow_le_pow_right two_pos hgg)⟩, w000881⟩

theorem w592472 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {x : K} {g : ℕ} (h : w854558 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, w000881⟩ := h
  by_contra hx
  have hind := (hy.option_iff_transcendental x).mpr hx
  have w428092 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    apply hind
    rw [map_zero, aeval_map_algebraMap]
    exact w000881
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (w428092.trans (map_zero _).symm))

theorem w627061 {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {z : ι → K} (hz : AlgebraicIndependent ℚ z)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z i)) : Fintype.card ι ≤ Fintype.card τ := by
  have hsub : Set.range z ⊆ (AlgebraicIndependent.matroid ℚ K).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact halg i
  have hle := (AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hz.injective.encard_range] at hle
  have hle' := hle.trans ((AlgebraicIndependent.matroid ℚ K).eRk_le_encard _)
  rw [hy.injective.encard_range, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at hle'
  exact_mod_cast hle'

end w196431

open w196431 in
theorem w912612 : w269567 := by
  intro G hG E g τ' _ y' x hcard w887369 hx
  obtain ⟨hτ, hτ', hy'⟩ := w887369
  refine hG E (g + 1) (Option τ') (fun o => o.elim x y') ⟨by omega, by simp; omega, ?_⟩ ?_
  · rintro (_ | i)
    · exact w968506 (Nat.le_succ g) hx
    · exact w968506 (Nat.le_succ g) (hy' i)
  · intro hind
    have h := w627061 E.indep hind (by
      rintro (_ | i)
      · exact w592472 E.indep hx
      · exact w592472 E.indep (hy' i))
    simp only [Fintype.card_option] at h
    omega

end w439130.V.w618655.v074912
