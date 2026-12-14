module
public import P.M58536

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w780991 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ) (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) G).coeff j ∈
      w548977 p (fun _ : ι => n) (w080701.w702044 p) (fun l => (w l : ℝ)) ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

end w439130.v447140
