module
public import P.M12837
public import P.M76381
public import P.M51836
public import P.M84224

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {E₁ E₂ : w131897 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem w164145 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), w584984 p δ' (w459643 p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (w957165 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → w131897 → ZMod (p ^ n)), (∀ v ∈ N, w999350 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (v376252 p n (w309507 (w957165 v) + w175595 (w957165 v)) C +
            ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 (w957165 v) m + ρ (w957165 v) m)) (w883580.v036057 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ (w957165 v) m)) (w883580.v036057 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p - N.card * δ ≤
        w628217.w943908 (N.map (v343061 (K := w702044 p) p))
          (fun v => w255659 S n (w309507 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v))) (L (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
            w255659 S n (w175595 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v))) (L' (Function.invFun (v343061 (K := w702044 p) p) v))) (w867630 S n N' U A C E₁ E₂) := by
  obtain ⟨w418024, hBA⟩ := hA.2.1
  choose w708367 hBc using fun j => (w277847 j).2.1
  set w943263 : ℝ≥0 := ∑ j, w708367 j with w825081
  have w517688 : ∀ j m μ, w175595 j m μ ≤ w943263 := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := w708367) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (w099946 p).real Set.univ with w610340
  have w437587 : 0 ≤ Λ := measureReal_nonneg
  have w578897 : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have w316566 : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w578897
  set w738794 : ℝ := (1 + 4 * n) * (p ^ 2 + w418024 * p) + (2 * n + 3) * w418024 * p ^ 2 with w934238
  set w613442 : ℝ := n * (w943263 * p * Λ + w738794 * Λ) with w081726
  have w216465 : 0 ≤ w613442 := by positivity
  refine ⟨δ / (w613442 + 1), by positivity, fun δ' w604623 w714458 ι _ U hU N hNN' w957165 L L' w908336 => ?_⟩
  have w032394 : δ' * w613442 ≤ δ := by
    calc δ' * w613442 ≤ δ / (w613442 + 1) * w613442 := mul_le_mul_of_nonneg_right w714458 w216465
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := w060847 (A := A) (C := C) (n := n) hU
  have hφ := w191251 hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have w743437 : ∀ μ ∈ v383305 p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have w196553 : MeasurableSet (v383305 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (v343061 (K := w702044 p) p) (v343061 (K := w702044 p) p v) = v := fun v =>
    Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective v
  unfold w867630
  refine le_trans ?_ ((w334891 S hW hN' hE hU.1 hU.2.1 hUI (w781501 n U A C) hγ hφ).2.2.2
    (N.map (v343061 (K := w702044 p) p)) _)
  set w335949 : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with w930786
  set w915273 : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    v376252 p n (w309507 (w957165 v) + w175595 (w957165 v)) (w398937 q.1 (w868153 (U q.2))) +
      w025060 p (w883580.v036057 p (w175595 (w957165 v) q.1)) (w868153 (U q.2)) +
      ((⨅ μ : U q.2, ρ (w957165 v) q.1 μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U q.2)) * w335949 with w262251
  have w347990 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (w781501 n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, w915273 v q - w025060 p (w868153 (U q.2)) (w868153 (U q.2))) ≤
        (w781501 n U A C q.1 q.2 : ℝ) * w628217.w943908 (N.map (v343061 (K := w702044 p) p))
          (fun v => w255659 S n (w309507 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v)))
              (L (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
            w255659 S n (w175595 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v)))
              (L' (Function.invFun (v343061 (K := w702044 p) p) v))) (w045069 S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ w781501 n U A C m i from zero_le) with h0 | w842435
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold w628217.w943908
    rw [Finset.sum_map]
    have w375690 := w154767 S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ w025060 p (w868153 (U i)) (w868153 (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have w245804 : (w045069 S n N' (U i) m E₁ E₂).v201174 ≤ w025060 p (w868153 (U i)) (w868153 (U i)) := by
      refine w375690.trans ?_
      nlinarith
    have w573381 : ∀ v ∈ N, w915273 v (m, i) ≤ w628217.v748064 (v343061 (K := w702044 p) p v)
        (w255659 S n (w309507 (w957165 (Function.invFun (v343061 (K := w702044 p) p) (v343061 (K := w702044 p) p v))))
            (L (Function.invFun (v343061 (K := w702044 p) p) (v343061 (K := w702044 p) p v))) ⊞₂
          w255659 S n (w175595 (w957165 (Function.invFun (v343061 (K := w702044 p) p) (v343061 (K := w702044 p) p v))))
            (L' (Function.invFun (v343061 (K := w702044 p) p) (v343061 (K := w702044 p) p v))))
        (w045069 S n N' (U i) m E₁ E₂) := by
      intro v w573381
      rw [hinv v]
      obtain ⟨lo, hlo, w930454⟩ := hU.2.2.2.1 i
      refine w402096 S hW hN' hE (hU.1 i) (hUI i) hlo w604623.le w930454 hm
        (Finset.disjoint_left.1 hNN' w573381) (w908336 v w573381) (haJ _) (w277847 _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine w770969 _ m μ (hUI i hμ) ?_
        have h1 := w989140 (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < w781501 n U A C m i * μ.toNNReal :=
          mul_pos w842435 (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases w875129 (w957165 v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum w573381
    simp only [w915273] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, v376252 p n (w309507 (w957165 v) + w175595 (w957165 v)) (w514563 n U A C) ≤
      w628217.w943908 (N.map (v343061 (K := w702044 p) p))
          (fun v => w255659 S n (w309507 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v)))
              (L (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
            w255659 S n (w175595 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v)))
              (L' (Function.invFun (v343061 (K := w702044 p) p) v)))
        (w628217.w220534 (w143928.v254319 (w702044 p) p) (w372404 S n (w514563 n U A C) (w514563 n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [w628217.w915378, Finset.sum_map]
    refine Finset.sum_le_sum fun v w573381 => ?_
    simp only [hinv v]
    have h := w566930 S (haJ (w957165 v)) (w277847 (w957165 v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (w908336 v w573381)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w309507 (w957165 v) m ⊓ w175595 (w957165 v) m))
        (w883580.v036057 p (w514563 n U A C m - w514563 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [w025060, w883580.v036057]
    linarith
  have w980400 : ∀ v ∈ N,
      v376252 p n (w309507 (w957165 v) + w175595 (w957165 v)) C +
          ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 (w957165 v) m + ρ (w957165 v) m)) (w883580.v036057 p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ (w957165 v) m)) (w883580.v036057 p (A m - C m)) ≤
        v376252 p n (w309507 (w957165 v) + w175595 (w957165 v)) (w514563 n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (w781501 n U A C q.1 q.2 : ℝ) * w915273 v q + δ :=
    fun v _ => w170699 hW hA hC hAC hBA w517688 hρ w604623.le hU (w957165 v) (haJ (w957165 v)) (w277847 (w957165 v)) hε0 w316566 w032394
  have w254702 := w629307 hW hA hC hAC hU
  have hsum := Finset.sum_le_sum w347990
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (w781501 n U A C q.1 q.2 : ℝ) * w915273 v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (w781501 n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, w915273 v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have w833458 := Finset.sum_le_sum w980400
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at w833458
  linarith

end w883580.Cone.w307353
