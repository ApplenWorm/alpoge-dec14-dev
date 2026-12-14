module

public import P.M32461

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

def v232916 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs
open Classical in
def w179921 (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ := fun i j => if j = .inl i then 1 else 0
open Classical in
def w788089 (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ := fun j k => if j = .inr k then 1 else 0

open Classical in
def w223589 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R := fun k i => if e i = k then 1 else 0
open Classical in
def w522081 {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k, Real.log (1 + (Finset.univ.filter fun i => g k i ≠ 0).card)

namespace v746865
variable (A : v746865) {ι κ : Type} [Fintype ι] [Fintype κ]
def w546686 (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.w199037 ℓ (S.map (w837720 ℚ t))) ((A.w199037 ℓ S).map t)
def w752167 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.w546686 ℓ t S
def w640768 (ℓ : Nat.Primes) (S S' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.w199037 ℓ (S ⊔ S')) (A.w199037 ℓ S ⊔ A.w199037 ℓ S')).toReal
variable {A}
abbrev w373349 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub κ := v747052.Sub.map (w837720 ℚ t) S
abbrev v569334 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.M.Sub ι := S ⊓ v747052.Sub.v663963 (w837720 ℚ t) ⊥
abbrev flat (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ := v747052.Sub.v663963 (w837720 ℚ (w788089 ι κ)) S
abbrev w771921 (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι := v747052.Sub.map (w837720 ℚ (w179921 ι κ)) S
abbrev v639631 (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ := v747052.Sub.map (w223589 ℚ e) S
abbrev w550236 (S : A.M.Sub ι) (S' : A.M.Sub κ) : A.M.Sub (ι ⊕ κ) := v747052.Sub.w530411 S S'
abbrev w427422 (n : ℕ) (S : A.M.Sub ι) : A.M.Sub (ι × Fin n) := v747052.Sub.v361912 fun _ : Fin n => S
end v746865

open v746865 in
structure v622112 (A : v746865) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.v968609 S → A.w752167 t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), A.v968609 S → deg S ≤ 0
  w530411 : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.v968609 S → A.v968609 S' →
    deg (w550236 S S') = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.v968609 S → deg (v639631 e S) = deg S
  act : ∀ g {ι} [Fintype ι] (S : A.M.Sub ι), A.v968609 S → deg ((A.act.hom g).app ι S) = deg S
  step : ∀ U ∈ A.v160903, -Real.binEntropy (w322504.w553964 U) ≤ deg U
  w373349 : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.v968609 S →
    Function.Injective g.mulVec →
    deg S + A.v918804 g S - w322504.w553964 S * Real.log (v232916 g) - w522081 g ≤ deg (v746865.w373349 g S)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.v968609 S →
    deg S + A.v918804 (w179921 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤ deg (flat S) + deg (w771921 S)

end w357961
