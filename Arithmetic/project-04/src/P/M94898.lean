import P.M43400
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w506188

def w637237 (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  E291425.w293372 {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def v265048 : Prop := ∀ (k : Type) [Field k] [CharZero k], w637237 k

end w506188
