module
public import P.M33057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w403803 (P : Nat.Primes) (x y : w.W.M.F) : dist (w.v040221 P x) (w.v040221 P y) ≤ dist x y := by
  unfold v040221
  split_ifs with hP
  · exact w.w586893 _ x y
  · simp only [dist_self]
    exact dist_nonneg

theorem w851305.mono {ω : v052466} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : w131897 → w778835 w.D q}
    {x : w.W.M.F} {e e' τ τ' ε ε' : ℝ} (h : w.w851305 ω n a β X x e τ ε) (he : e ≤ e') (hτ : τ' ≤ τ)
    (hε : ε ≤ ε') : w.w851305 ω n a β X x e' τ' ε' := by
  unfold w851305 v052466.w953472 at *
  classical
  refine le_trans ?_ (h.trans hε)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => (hQ E ⟨hE.1, hE.2.trans hτ⟩).trans he⟩
  · intro P _ _
    exact ω.nonneg P

theorem w851305.w586441 {ω : v052466} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} {X : w131897 → w778835 w.D q}
    {x x' : w.W.M.F} {e τ ε r : ℝ} (h : w.w851305 ω n a β X x e τ ε) (hx : dist x x' ≤ r) :
    w.w851305 ω n a β X x' (e + r) τ ε := by
  unfold w851305 v052466.w953472 at *
  classical
  refine le_trans ?_ h
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 fun E hE => ?_⟩
    calc dist (w.v040221 P x') (w.v886128.v439092 P n a E)
        ≤ dist (w.v040221 P x') (w.v040221 P x) + dist (w.v040221 P x) (w.v886128.v439092 P n a E) := dist_triangle _ _ _
      _ ≤ r + e := by
        gcongr
        · exact (w403803 w P x' x).trans (by rw [dist_comm]; exact hx)
        · exact hQ E hE
      _ = e + r := add_comm _ _
  · intro P _ _
    exact ω.nonneg P

theorem w223076.mono {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R R' B B' e e' τ τ' ε ε' : ℝ} (ζ : w.w223076 ω β q n a R B e τ ε) (hR : R ≤ R') (hB : B ≤ B') (he : e ≤ e')
    (hτ : τ' ≤ τ) (hε : ε ≤ ε') : ∃ ζ' : w.w223076 ω β q n a R' B' e' τ' ε', ζ'.Y = ζ.Y := by
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.w252960, ζ.fix, fun X hX => ?_, fun X hX => w851305.mono w (ζ.names X hX) he hτ hε⟩, rfl⟩
  obtain ⟨y, hy, hd⟩ := ζ.approx X hX
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem w223076.v463997 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.w223076 ω β q n a R B e τ ε) {X : w131897 → w778835 w.D q} (hX : w369767 X) : (ζ.Y X).v463997 = 0 := by
  exact (ζ.w252960 X hX).v463997

theorem w223076.w228972 {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.w223076 ω β q n a R B e τ ε) : w762319 ζ.Y := by
  exact ⟨ζ.eqv, fun E hE => ζ.w252960 E hE⟩

end w178017

end w883580.Field.v690086
