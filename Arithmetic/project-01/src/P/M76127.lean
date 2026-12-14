import P.M91202
import P.M90026
import P.M75772

namespace w595962.v556251

def w767388 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def w126701 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def w300917 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open v531393 in
def w915832 : Prop := ∀ G, w767388 G →
  (∀ g d k, w582285 G (w300917 G) (g, d, k) ≤ w126701^[2] G (g + d + k)) ∧
  (∀ g d, w026530 G (w300917 G) g d ≤ w126701^[2] G (g + d)) ∧
  (∀ b n, let S := w385343 b n (w072227 G (w300917 G) b)
    (w657636 b S).factorial + w866604 b n S + w966917 b n S +
      w293838.w539110 G (w300917 G) b n ≤ w126701^[2] G (b + n)) ∧
  (∀ g k N n, w870981 G (w300917 G) g k N n ≤ w126701^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, w145952 e C g N d ≤ w126701^[2] G (g + N + d)

end w595962.v556251
