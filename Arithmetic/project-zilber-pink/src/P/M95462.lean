module
public import P.M49111
public import P.M63724

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (w886607 : w911996 D)

structure w553202 (n : ℕ) (E₁ E₂ : w131897 → ZMod (p ^ n)) (A C : ℕ → ℝ → ℝ≥0) (ε δ : ℝ) where
  η : w250134 p W.M
  w361703 : η.w106031
  w243205 : ∀ s : OnePoint (w702044 p), v050344 (v908891 E₁ E₂) (η.v892529 s)
  w390840 : ∀ s : OnePoint (ZMod p), dist (η.v892529 (v343061 (K := w702044 p) p s)) (w372404 w886607 n A C E₁ E₂ s) ≤ ε
  w238191 : ∀ (a c : ℕ → ℝ → ℝ≥0), w849085 n a → w849085 n c → ∀ (v : OnePoint (ZMod p)) (L L' : w131897 → ZMod (p ^ n)),
    w999350 E₁ E₂ v L L' →
    v376252 p n (a + c) C + ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a m ⊓ c m)) (w883580.v036057 p (A m - C m)) -
        δ * (√(v376252 p n a a) + √(v376252 p n c c)) ≤
      w530770 (w628217.w220534 _ (w255659 w886607 n a L ⊞₂ w255659 w886607 n c L')) η
  pos : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η
  neg : ∀ B : w036615, -v296260 p n A - v296260 p n C - δ ≤ w530770 (w628217.w220534 _ (B.v480196 W)) η
  w358080 : η.v201174 ≤ ∑ m ∈ Finset.range n, ∫ μ in v383305 p, ((A m μ : ℝ) - C m μ) * μ ∂w099946 p

structure w137023 (n : ℕ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (t lam e : ℝ) (k : ℕ) (om : ℕ → ℝ → ℝ≥0)
    (N' : Finset (OnePoint (ZMod p))) (ε₁ δ : ℝ) where
  β : w553202 w886607 n w651553 w479881 (pS t lam e om n) (w571447 t lam e om n) ε₁ δ
  b : w553202 w886607 n w651553 w479881 (w218785 t lam e om) (w356057 e om) ε₁ δ
  w617739 : ∀ s : OnePoint (ZMod p), s ∉ N' → ∀ L L' : w131897 → ZMod (p ^ n), w999350 w651553 w479881 s L L' →
    t * w744351 p t lam e om n (w466947 t lam e om n) (v799669 t lam e om n) - t * ε₁ ≤
      w628217.w943908 {v343061 (K := w702044 p) p s}
        (fun _ => t.toNNReal • (w255659 w886607 n (w466947 t lam e om n) L ⊞₂ w255659 w886607 n (v799669 t lam e om n) L')) β.η
  w727061 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → w131897 → ZMod (p ^ n), (∀ v ∈ N, w999350 w651553 w479881 v (L v) (L' v)) →
    lam * (v376252 p n (fun i μ => pS t lam e om n i μ + w218785 t lam e om i μ) (pS t lam e om n) +
        v376252 p n (fun i μ => w571447 t lam e om n i μ + w356057 e om i μ) (w571447 t lam e om n) - ε₁) ≤
      w628217.w943908 (N.map (v343061 (K := w702044 p) p))
        (fun v => t.toNNReal • (w255659 w886607 n (w970840 t lam e om n) (L (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
          w255659 w886607 n (w302485 t lam e om n) (L' (Function.invFun (v343061 (K := w702044 p) p) v)))) β.η
  w042554 : ∀ N : Finset (OnePoint (ZMod p)), Disjoint N N' → N.card = k →
    ∀ L L' : OnePoint (ZMod p) → w131897 → ZMod (p ^ n), (∀ v ∈ N, w999350 w651553 w479881 v (L v) (L' v)) →
    lam * (v376252 p n (w218785 t lam e om) (w218785 t lam e om) + v376252 p n (w356057 e om) (w356057 e om) +
        w579144.w456816 e * (v296260 p n (w218785 t lam e om) + v296260 p n (w356057 e om)) - ε₁) ≤
      w628217.w943908 (N.map (v343061 (K := w702044 p) p))
        (fun v => t.toNNReal • (w255659 w886607 n (w551851 om n) (L (Function.invFun (v343061 (K := w702044 p) p) v)) ⊞₂
          w255659 w886607 n om (L' (Function.invFun (v343061 (K := w702044 p) p) v)))) b.η

end w883580
