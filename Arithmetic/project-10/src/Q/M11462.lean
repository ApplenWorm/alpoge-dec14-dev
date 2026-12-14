module
public import Q.M84779

@[expose] public section

namespace w983227
open Finset w552359 w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section
variable [Val]

def w830890 : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → v188849 k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → v188849 k), ∃ (pos : ℕ → J → v188849 k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end w983227
