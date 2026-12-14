module
public import P.M51105

@[expose] public section

namespace w439130.V.v817492

def w522146 (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def w976274 (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, w522146 a b ≤ G b

def v155653 (a : ℕ) (G G' : ℕ → ℕ) : Prop := w976274 a G ∧ ∀ b, G^[9] b ≤ G' b

def w575420 : Prop := ∀ a : ℕ, w976274 a (w522146 a) ∧ (∀ i b, (w522146 a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧
  ∀ G, w976274 a G → (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
    (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → v155653 a G^[9 ^ i] G'

end w439130.V.v817492
