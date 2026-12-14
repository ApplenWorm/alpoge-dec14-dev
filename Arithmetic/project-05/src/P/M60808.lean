module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

theorem w751119 : w877464 := fun m => by
  simp only [w856042, UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.primeFactors,
    Nat.factors_eq, Nat.primeFactors]
  exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

end w387988
