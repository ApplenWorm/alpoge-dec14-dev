module
public import P.M19182
public import P.M59559
public import P.M89921
public import P.M52545
public import P.M32419
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w527593

theorem w612433 (w : w178017 L) {q : ℕ} [NeZero q] {X : w131897 → w778835 w.D q} (hX : w369767 X) {Γ : Type} [Fintype Γ]
    (f : w778835 w.D q → Γ) {T : ℝ} (hq : (Fintype.card w.D : ℝ) * Real.log q ≤ T) :
    w225675 (w851296 w.W (f ∘ X)) ≤ √T := by
  have h1 : H (f ∘ X) ≤ H X := w899499 hX.1 (fun ω ω' h => by simp [Function.comp, h])
  rw [hX.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow] at h1
  rw [← Real.sqrt_sq (w603083 _), w761826 (hX.1.comp f)]
  exact Real.sqrt_le_sqrt (h1.trans hq)

theorem w166329 (w : w178017 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis w.b]

theorem w992493 (sc : w816080) : sc.τ ≤ 1 := by
  have hT := sc.w487912
  have he := sc.w126749
  have hTi : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith [sc.w174030]
  exact sc.w840497.trans (pow_le_one₀ (div_nonneg he.le (by linarith)) h1)

end w527593

open w527593

theorem w653830 (w : w178017 L) {sc : w816080} {M M₀ : ℕ} [NeZero M] [NeZero M₀]
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.w464112 sc M a) (J' : w.w464112 sc M₀ a) (hc : w.w809109 ≤ sc.T) (hM : M₀ ≤ M)
    {X : w131897 → w778835 w.D M} {X' : w131897 → w778835 w.D M₀} (hX : w369767 X) (hX' : w369767 X') {ρ : ℝ}
    (hρ : v780494 (fun o => w.w623945 1 X o ≠ w.w623945 1 X' o) ≤ ρ) (w928899 : ρ ≤ sc.τ / 4) {Γ : Type} [Fintype Γ]
    (f : 𝓞 L → Γ) (hf : Real.log (Fintype.card Γ) ≤ sc.T) :
    w530770 (w.w713064 J X) (w851296 w.W (f ∘ w.w623945 1 X)) ≤
      w530770 (w.w713064 J' X') (w851296 w.W (f ∘ w.w623945 1 X')) + 40 * (Fintype.card w.D : ℝ) * sc.e * √sc.T +
        2 * w176568 ρ sc.T * (w225675 (w.w713064 J X) + w225675 (w.w713064 J' X')) := by
  have hτ1 := w992493 sc
  have w833458 : ∀ τ : L ≃ₐ[ℚ] L, v780494 (fun o => w.w623945 τ X o ≠ w.w623945 τ X' o) ≤ sc.τ / 2 := fun τ => by
    refine le_trans (v724198.w344807 fun o h => ?_) (hρ.trans (by linarith [sc.w282656]))
    intro h'
    exact h (by rw [w178017.w453859 w τ X o, w178017.w453859 w τ X' o, h'])
  have hdist : dist (w.w713064 J X) (w.w713064 J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e) := by
    refine (w121177 _ _ _).trans ?_
    calc ∑ τ ∈ Finset.univ, dist ((J τ).Y X) ((J' τ).Y X') ≤ ∑ w354584 ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 20 * sc.e :=
          Finset.sum_le_sum fun τ _ => w883580.Field.v690086.w178017.w514595.w642359 w (J τ) hc (J' τ) hX hX' (w833458 τ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hL : Loc (f ∘ w.w623945 1 X) := (w.w409168 1 hX.1).comp f
  have hL' : Loc (f ∘ w.w623945 1 X') := (w.w409168 1 hX'.1).comp f
  have hF : dist (w851296 w.W (f ∘ w.w623945 1 X)) (w851296 w.W (f ∘ w.w623945 1 X')) ≤ 2 * w176568 ρ sc.T :=
    w883580.w545772 w.W hL hL'
      (le_trans (v724198.w344807 fun o h => by intro h'; apply h; simp only [Function.comp_apply, h']) hρ) (by linarith) hf
  have w929615 : w225675 (w851296 w.W (f ∘ w.w623945 1 X')) ≤ √sc.T := by
    rw [← Real.sqrt_sq (w603083 _), w761826 hL']
    exact Real.sqrt_le_sqrt ((w883580.w340130 hL').trans hf)
  have hA := w366186 (w.w713064 J X) (w851296 w.W (f ∘ w.w623945 1 X)) (w851296 w.W (f ∘ w.w623945 1 X'))
  have hB := w366186 (w851296 w.W (f ∘ w.w623945 1 X')) (w.w713064 J X) (w.w713064 J' X')
  rw [w044525 (w851296 _ _) (w.w713064 J X), w044525 (w851296 _ _) (w.w713064 J' X')] at hB
  have he : 0 ≤ sc.e := sc.w126749.le
  have hs : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have w741467 : 0 ≤ w176568 ρ sc.T := Real.sqrt_nonneg _
  have w840784 : w225675 (w.w713064 J X) * dist (w851296 w.W (f ∘ w.w623945 1 X)) (w851296 w.W (f ∘ w.w623945 1 X')) ≤
      w225675 (w.w713064 J X) * (2 * w176568 ρ sc.T) := mul_le_mul_of_nonneg_left hF (w603083 _)
  have w386718 : w225675 (w851296 w.W (f ∘ w.w623945 1 X')) * dist (w.w713064 J X) (w.w713064 J' X') ≤
      √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) :=
    mul_le_mul w929615 hdist dist_nonneg hs
  have hA' := (le_abs_self _).trans hA
  have hB' := (le_abs_self _).trans hB
  have h3 : 0 ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T := mul_nonneg (mul_nonneg hd he) hs
  have h4 : √sc.T * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (20 * sc.e)) =
      20 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * sc.e * √sc.T) := by ring
  have h5 : 0 ≤ w176568 ρ sc.T * w225675 (w.w713064 J' X') := mul_nonneg w741467 (w603083 _)
  rw [← w166329 w]
  nlinarith

end w883580.Field.v690086
