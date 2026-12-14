module
public import P.M19182
public import P.M89921
public import P.M38292
public import P.M03106

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086.w959298
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w013300 (w : w178017 L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    w225675 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => w225675 (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w357961.w080701.w565168.w342624 _ _).trans (add_le_add le_rfl ih)

theorem w954858 (w : w178017 L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  unfold w381257
  refine (w013300 w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => w225675 (u i)

theorem w744909 (w : w178017 L) {sc : w816080} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.w464112 sc q a) (ha : ∀ τ', a τ' = 0) {X : w131897 → w778835 w.D q} (hX : w369767 X) {Γ : Type} [Fintype Γ]
    (Z : w131897 → Γ) (w512847 : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    w530770 (w.w713064 J X) (w851296 w.W Z) ≤ 1 / sc.T := by
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w735590 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.w126749.le
  have w513829 : ∀ τ', w225675 ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := w178017.w514595.w099495 w (J τ') hX
    have w783849 : w081091 sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [w081091]
    rw [w783849, sub_zero] at hg
    rw [← Real.sqrt_sq (w603083 ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : w225675 (w.w713064 J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold w178017.w713064
    refine (w954858 w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => w513829 τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : w225675 (w851296 w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (w603083 (w851296 w.W Z)), w761826 w512847]
    exact Real.sqrt_le_sqrt ((w883580.w340130 w512847).trans hcard)
  have w251178 : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have w944431 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right w944431 (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := w251178
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc w530770 (w.w713064 J X) (w851296 w.W Z) ≤ |w530770 (w.w713064 J X) (w851296 w.W Z)| := le_abs_self _
    _ ≤ w225675 (w.w713064 J X) * w225675 (w851296 w.W Z) := w248048 _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (w603083 _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs w735590.le
    _ = 1 / sc.T := by field_simp

end w883580.Field.v690086.w959298
