module
public import P.M63130

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

open Classical in
def w553284 {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def w739813 (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (w702044 p)) :=
  {s | ∃ c : ZMod p, s = v343061 (K := w702044 p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def w102199 (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup w328301) (x : Θ × G) : OnePoint (w702044 p) :=
  v343061 (K := w702044 p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def w733407 (w886607 : w911996 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (w651553 w479881 : w131897 → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset v642603)
    (G : Subgroup w328301) {Θ : Type} (lv : Θ → w131897 → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : w328301) • w457746 W I₀))

structure w862803 (w886607 : w911996 D) (n : ℕ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset v642603) (G : Subgroup w328301) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → w131897 → ℤ)
    (ε₁ δ' δ M η w009972 ζ ρ : ℝ) where
  hw : w356041
  hyps : w464998 t lam e S k i₀ n om
  w405995 : w369767 (v908891 w651553 w479881)
  T : w137023 w886607 n w651553 w479881 t lam e k om (w553284 N') ε₁ δ'
  w472162 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  w343787 : w225675 (w851296 W (w886509 I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : w355778 w886607 n I₀ ![w651553, w479881] w009972 (S + n + 2)
  lifts : v113175 W n w651553 w479881 I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  w809222 : 3 ≤ k
  w666504 : k * t ≤ p
  hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀
  hpr : ∀ s : ZMod p, dist (Lift.w123375 G (w831599 (w886509 I₀) (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W I₀))
    (w831599 (w886509 I₀) (w831599 (w886509 I₀) (w372404 w886607 n (w072119 t lam e om n) (w561584 t lam e om n) w651553 w479881
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • w457746 W I₀)) ≤ w009972
  hη : 0 ≤ η
  w604525 : 0 ≤ w009972
  w553653 : w009972 + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  w522544 : 0 ≤ δ
  w604623 : 0 ≤ δ'
  w396909 : 0 ≤ ζ

end w883580.Field.v690086.v893965
