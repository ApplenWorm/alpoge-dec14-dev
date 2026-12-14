module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

def w606687 {A : v746865} (ν : v746865.v001272 A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) v887503.o

def w228578 {A : v746865} (ν : v746865.v001272 A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def w176568 (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def w392675 {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, w131897 → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  w381257 Finset.univ fun j => t j • w851296 W (Z j)

end w883580
