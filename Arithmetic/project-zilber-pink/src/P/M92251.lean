module
public import P.M01968
public import P.M49126
public import P.M05155
public import P.M39319
public import P.M87024
public import P.M41975

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone w883580.w957514 w883580.w154282

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

open Classical in
def w553284 (p H' k : ℕ) : Finset (OnePoint (ZMod p)) :=
  (w739280.v108763 p H' k).image fun c : ZMod p => (c : OnePoint (ZMod p))

def w739813 (p H' k : ℕ) [Fact p.Prime] : Set (OnePoint (w702044 p)) :=
  {s | ∃ c : ZMod p, s = v343061 (K := w702044 p) p (c : OnePoint (ZMod p)) ∧ c ∉ w739280.v108763 p H' k ∧ c ≠ 0}

def w102199 (p : ℕ) [Fact p.Prime] (Y H' : ℕ) (G : Subgroup w328301) (x : (Bool × Fin H') × G) : OnePoint (w702044 p) :=
  v343061 (K := w702044 p) p (((w739280.v272779 Y H' x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def w753808 (w886607 : w911996 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (w651553 w479881 : w131897 → ZMod (p ^ n)) : W.M.F :=
  w255659 w886607 n om w651553 ⊞₂ w255659 w886607 n om w479881

def w733407 (w886607 : w911996 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (w651553 w479881 : w131897 → ZMod (p ^ n)) (t e : ℝ) (Y N' H' : ℕ)
    (I₀ : Finset v642603) (G : Subgroup w328301) (x : (Bool × Fin H') × G) : W.M.F :=
  t.toNNReal • ((w753808 w886607 n om w651553 w479881 ⊞₂ w851296 W (w932078 Y N' (w739280.v272779 Y H' x.1))) ⊞₂
    (1 / 2 + e.toNNReal) • ((x.2 : w328301) • w457746 W I₀))

def w064874 (w886607 : w911996 D) (n : ℕ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (β : w250134 p W.M)
    (s : OnePoint (w702044 p)) (w : w250134 p W.M) : ℝ :=
  w628217.v748064 s (t.toNNReal • w372404 w886607 n (w970840 t lam e om n) (w302485 t lam e om n) w651553 w479881
    (Function.invFun (v343061 (K := w702044 p) p) s)) w - t * w530770 β w

structure w914889 (w886607 : w911996 D) (n : ℕ) (w651553 w479881 : w131897 → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset v642603) (G : Subgroup w328301) [Fintype G] (Y N' H' : ℕ)
    (ε₁ δ' δ M η w009972 ζ : ℝ) where
  hw : w356041
  hyps : w464998 t lam e S k i₀ n om
  w405995 : w369767 (v908891 w651553 w479881)
  T : w137023 w886607 n w651553 w479881 t lam e k om (w553284 p H' k) ε₁ δ'
  w472162 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  w343787 : w225675 (w851296 W (w886509 I₀)) + 1 ≤ M
  w204204 : ∀ v : ℤ, w225675 (w851296 W (w932078 Y N' v)) ≤ M
  ht : 1 ≤ t
  hH : w355778 w886607 n I₀ ![w651553, w479881] w009972 (S + n + 2)
  edges : ∀ v : ℤ, |v| ≤ H' → |v + p - Y| ≤ 2 * H' →
    Nonempty (w739071 W n v w651553 w479881 I₀ (w932078 Y N' v) (w932078 Y N' (v + p)) η)
  w439650 : Y ≤ p
  w395747 : (p : ℝ) - Y ≤ ζ * H'
  hζ : ζ ≤ 1
  w331660 : 4 * H' + k ≤ p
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
  w231329 : 0 < H'

end w883580
