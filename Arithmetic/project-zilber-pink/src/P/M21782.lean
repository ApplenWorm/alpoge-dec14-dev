import P.M95459

namespace w439130.D

def w476857 : Prop :=
  ∀ (B w949398 : ℕ → ℕ) (w930378 : ℕ → ℕ → ℕ → ℕ), Computable B → Computable w949398 →
    Computable (fun q : ℕ × ℕ × ℕ => w930378 q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => w272355 B w949398 w930378 q.1 q.2.1 q.2.2)

end w439130.D
