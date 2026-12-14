module
public import P.M19182
public import P.M89921
public import P.M33164
public import P.M47972
public import P.M59847
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.Field.v690086.w231883
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w015856 (w : w178017 L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (w131897 → w778835 w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [w834850]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem w886122 (w : w178017 L) {sc : w816080} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.w464112 sc q a) : Eqv fun E => w.w713064 J E := by
  unfold w178017.w713064 w381257
  exact w015856 w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem w287607 (w : w178017 L) {sc : w816080} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.w464112 sc q a) {X X' : w131897 → w778835 w.D q} (hX : w369767 X) (hX' : w369767 X') {Γ : Type} (f : w778835 w.D q → Γ) :
    w530770 (w.w713064 J X) (w851296 w.W (f ∘ X)) = w530770 (w.w713064 J X') (w851296 w.W (f ∘ X')) :=
  Eqv.w360990 (x := fun E => w.w713064 J E) (y := fun E : w131897 → w778835 w.D q => w851296 w.W (f ∘ E)) (w886122 w J)
    (fun g E hE => w700113 g (hE.1.comp f)) hX' hX

theorem w148319 (w : w178017 L) {sc : w816080} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.w464112 sc q a) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    w225675 (w.w713064 J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold w178017.w713064
  refine (w959298.w954858 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => w178017.w514595.w847700 w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w454824 (w : w178017 L) {sc sc' : w816080} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.w464112 sc q a) (J' : w.w464112 sc' q' a) {X : w131897 → w778835 w.D q}
    {X' : w131897 → w778835 w.D q'} (hX : w369767 X) (hX' : w369767 X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (w681963 : 100 * sc'.e * sc'.T ≤ 1) :
    w225675 (w.w713064 J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w833458 : ∀ τ', w225675 ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := w178017.w514595.w099495 w (J τ') hX
    have h2 := w178017.w514595.w099495 w (J' τ') hX'
    have h3 := w178017.w514595.w847700 w (J τ') hX
    have h4 : w225675 ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (w603083 _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : w225675 ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : w081091 sc'.n (a τ') (a τ') = w081091 sc.n (a τ') (a τ') := by rw [hn]
      have w911673 := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold w178017.w713064
  refine (w959298.w954858 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => w833458 τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w445296 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    w883580.w176568 x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w462345 : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (w462345 ▸ hx)
  have hb := w883580.w116633 hx0 hx2
  have w254762 : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold w883580.w176568
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end w883580.Field.v690086.w231883
