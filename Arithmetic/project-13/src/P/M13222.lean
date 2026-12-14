import P.M35333

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

def w098432 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (s : A.v129527),
      (∀ v, s ≠ N v) →
    A.w152852 (C.v892529 s) ∧ w904492.w327685 (C.v892529 s) (k * R)

def w504114 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (p : A.F × A.F), E.w932892 p →
    A.D (E.v892529 p) = -∑ j ∈ Finset.range (2 * E.w492462), A.v957260 ((E.w915440 (j + 1)).map (w781849 p (j + 1)))

end w439130.w906888.v602443.w514021
