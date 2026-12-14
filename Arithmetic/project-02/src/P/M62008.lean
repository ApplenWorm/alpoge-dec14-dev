import P.M60383

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w589591 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (a : A.v129527) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.w955899 q a U U' ∧ A.B.w955899 q a U U' ≤ w370835 a * w919496.rel U U'

def w970708 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (a : A.v129527) (U U' w070701 : A.M.Sub Unit), a ≠ 0 →
    A.B.w955899 q a U w070701 ≤ A.B.w955899 q a U U' + A.B.w955899 q a U' w070701

def w994861 : Prop :=
  ∀ (A : v166225) (q : Nat.Primes) (a : A.v129527) (U U' V : A.M.Sub Unit), a ≠ 0 → A.v968609 U → A.v968609 U' →
    A.B.w955899 q a (U ⊔ U') V ≤ A.B.w955899 q a U V + A.B.w955899 q a U' V + A.B.w628717 q U U' ∧
    A.B.w955899 q a V (U ⊓ U') ≤ A.B.w955899 q a V U + A.B.w955899 q a V U' + A.B.w628717 q U U' ∧
    w691912 q a * w919496.rel U U' - A.B.w955899 q a U U' ≤ A.B.w628717 q U U'

end w439130.w906888.v602443
