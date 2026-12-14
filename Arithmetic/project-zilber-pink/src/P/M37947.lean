import P.M79423
import P.M60026
import P.M63581

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w448063
open w399838.w930260 w399838.w930260.w226393
theorem w871007 [Sc] (pos : w184742) (D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀) (d : w926680.w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀) :
    w399838.w930260.w213904 (w873665 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀) (v836415 8) w856118 fun η => η > 0 ∧ w929335 ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ η :=
  .up (.w641148 (j := 9) (w336303 pos _ _ _ _ _ _ _ _ _ d) fun R b ⟨⟨⟨s1, _⟩, s2, w624511⟩, w886459, w407511, w215507, w550863, _, w228407⟩ =>
    have g := w659370 _ _ _ _ _ _ _ pos w722080 (w399838.w059462.w474055.v066965 w722080) b (v276258 s1) w886459 (w822039.1 s2) (by
      rintro (⟨i, a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨i, a, b, _⟩ | ⟨i, a, b, _⟩)
      exacts [w661016 (w407511 i a b), w661016 (w215507 a b), w661016 (w550863 a b), w661016 (w624511 i a b), w661016 (w228407 i a b)]) d
    ⟨_, ((congrArg abs (inv_inv _)).trans (Nat.abs_cast _)).le, inv_pos.2 (Nat.cast_pos.2 g.1), g.2⟩)
end w581521.w569026.w448063
