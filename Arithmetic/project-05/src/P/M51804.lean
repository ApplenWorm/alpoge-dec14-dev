import P.M34033

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119 w439130.E.w980052

def w348103 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * w697623 q t ≤ 2 ^ (w413758 d q t + 6)

def w249072 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * w697623 q t ≤ 2 ^ (w413758 d q t + 6) →
  w098372 1 (w413758 d q t) 40 (w341637 q t + 1)

def w993966 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * w697623 q t ≤ 2 ^ (w413758 d q t + 6) →
  w098372 1 (w413758 d q t) 40 (w341637 q t + 1) → w098372 1 (w413758 d q t) 100 (w131092 d q t)

def w481224 : Prop := ∀ d q t : ℕ, 3 ≤ q → w098372 1 (w413758 d q t) 100 (w131092 d q t) →
  w098372 7 (w413758 d q t) 300 (w747988 d q t)

def w490228 : Prop := ∀ d q t : ℕ, w413758 d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def w391830 : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → w706379 d q δ A → w706379 d q δ A'

end w439130.v262029.w451509.w139836.w042895
