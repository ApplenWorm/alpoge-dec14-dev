module
public import P.M73033
public import P.M33943
public import P.M10878
public import P.M04298
public import P.M67300
public import P.M26377
public import P.M62594
public import P.M12837
public import P.M39821
public import P.M93621
public import P.M01321

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J]

theorem w474556 (hW : w356041) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : w849085 n A)
    (hC : w849085 n C) (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : w369767 (v908891 E₁ E₂))
    {δ : ℝ} (hδ : 0 < δ) (w309507 w175595 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, w849085 n (w309507 j)) (w277847 : ∀ j, w849085 n (w175595 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ)
    (w770969 : ∀ j m, ∀ μ ∈ v383305 p, C m μ < A m μ → w175595 j m μ + ρ j m μ ≤ w309507 j m μ)
    (w875129 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ v383305 p, ρ j m μ ≤ t ∧ t ≤ w309507 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ v383305 p, w175595 j m μ ≤ w309507 j m μ ∧ w309507 j (m + 1) μ ≤ w175595 j m μ) :
    ∃ η : w250134 p W.M, η.w106031 ∧
      (∀ s : OnePoint (w702044 p), v050344 (v908891 E₁ E₂) (η.v892529 s)) ∧
      (∀ s : OnePoint (ZMod p), dist (η.v892529 (v343061 (K := w702044 p) p s)) (w372404 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * v376252 p n (A - C) (A - C)) + δ) ∧
      (∀ (a c : ℕ → ℝ → ℝ≥0), w849085 n a → w849085 n c → ∀ (v : OnePoint (ZMod p)) (L L' : w131897 → ZMod (p ^ n)),
        w999350 E₁ E₂ v L L' →
        v376252 p n (a + c) C + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (A m - C m)) -
            δ * (√(v376252 p n a a) + √(v376252 p n c c)) ≤
          w530770 (w628217.w220534 _ (w255659 S n a L ⊞₂ w255659 S n c L')) η) ∧
      (∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η) ∧
      (∀ B : w036615, -v296260 p n A - v296260 p n C - δ ≤ w530770 (w628217.w220534 _ (B.v480196 W)) η) ∧
      η.v201174 ≤ ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p ∧
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (w957165 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → w131897 → ZMod (p ^ n)), (∀ v ∈ N, w999350 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (v376252 p n (w309507 (w957165 v) + w175595 (w957165 v)) C +
            ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (w175595 (w957165 v) m + ρ (w957165 v) m)) (w883580.v036057 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (ρ (w957165 v) m)) (w883580.v036057 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p - N.card * δ ≤
        w628217.w943908 (N.map (v343061 (K := w702044 p) p))
          (fun v => w255659 S n (w309507 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v))) (L (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
            w255659 S n (w175595 (w957165 (Function.invFun (v343061 (K := w702044 p) p) v))) (L' (Function.invFun (v343061 (K := w702044 p) p) v))) η := by
  classical
  obtain ⟨δ₁, hδ₁, H₁⟩ := w307353.w804300 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hδ
  obtain ⟨δ₂, hδ₂, H₂⟩ := w307353.w223704 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hδ
  obtain ⟨δ₃, w642482, H₃⟩ := w307353.w736604 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hδ
  obtain ⟨w054455, w805974, H₄⟩ := w307353.w164145 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hδ
  have w472162 : 0 < min (min δ₁ δ₂) (min δ₃ w054455) := lt_min (lt_min hδ₁ hδ₂) (lt_min w642482 w805974)
  obtain ⟨ι, hι, U, hU⟩ := w307353.w545741 (p := p) hW w472162 (w307353.w459643 p n A C ρ) (w307353.w288900 hW hA hC ρ hρ)
  have h1 : min (min δ₁ δ₂) (min δ₃ w054455) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min δ₁ δ₂) (min δ₃ w054455) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : min (min δ₁ δ₂) (min δ₃ w054455) ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min (min δ₁ δ₂) (min δ₃ w054455) ≤ w054455 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨w307353.w867630 S n N' U A C E₁ E₂,
    w307353.w256897 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hU,
    w307353.w274883 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hU,
    H₁ _ w472162 h1 ι U hU, H₂ _ w472162 h2 ι U hU,
    w307353.w506965 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hU,
    H₃ _ w472162 h3 ι U hU,
    w307353.w218551 S hW hN' hA hC hAC hE w309507 w175595 ρ haJ w277847 hρ w770969 w875129 hU,
    H₄ _ w472162 h4 ι U hU⟩

end w883580.Cone
