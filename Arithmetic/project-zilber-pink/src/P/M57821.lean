import P.M37643

namespace w439130.E.w541061
open w357961

def w116612 : Prop := ∀ (T : w439130.w673368) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.v855993 → 0 < J → w439130.E.w077423 T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ w439130.v023688 (y r.z f.ϖ) / J ∧ w439130.v023688 (y r.z f.ϖ) / J ≤ 1

def w319977 : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def w151791 : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (w439130.E.w815907 D P)

end w439130.E.w541061
