import P.M95339

namespace w217432

def w688777 : Prop :=
  ∀ (k : w870640) [NumberField k] (p : ℕ) [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) (z : w340002),
    (∀ g : v419327 k, w963085 e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end w217432
