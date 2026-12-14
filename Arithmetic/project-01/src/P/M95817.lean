import P.M90018
import P.M42935
set_option autoImplicit false

namespace w872523.P
open Matrix w810138 w116720
theorem w496204 : w030980 := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, v930430 R (w283160 (.refl _) (w221971 finSumFinEquiv) (φ i) (φ' i)) = w283160 _ _ (v930430 R (φ i)) (v930430 R (φ' i)) :=
    fun R _ i => w759613 _ _ _ _ Int.cast_zero
  refine ⟨g + g', w283160 finSumFinEquiv finSumFinEquiv τ τ', w283160 (.refl _) (.refl _) E E', fun i => w283160 (.refl _) (w221971 finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], v458770 _ s s', by rw [w635426, a, a', w215595], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [w823308 (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, w635426, w832040, Fin.sum_univ_eight, w500688]
  · rw [z, w673710 _ s s', w215595, w832040, c, c', ← w832040 _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨w283160 (w221971 finSumFinEquiv) (w221971 finSumFinEquiv) u u', ⟨_, w538610 _ p p', fun N => (w759613 _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (w759613 _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, w832040, r, r', ← w832040 _ (.refl _)]; rfl⟩
end w872523.P
