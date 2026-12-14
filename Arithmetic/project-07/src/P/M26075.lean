module
public import P.M71087

@[expose] public section

namespace w351061

def w719260 : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ w719260 h x

def w537808 : Prop := ∀ n : ℕ, w481361 (1 / (n + 1)) (w719260 10 (2 ^ 15 * (n + 2)) : ℕ)

def w384358 : Prop := ∀ d n : ℕ, w588642 d (1 / (n + 1)) (w719260 9 (2 ^ (d + 14) * (n + 2)) : ℕ)

end w351061
