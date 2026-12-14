import P.M82723

namespace v790910

open NumberField IsDedekindDomain w217432 Height

def v937299 : Prop :=
  ∀ (K : w870640) (A : w589644 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := w207321 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := w207321 A) n).ker = n ^ (2 * dim A)

end v790910
