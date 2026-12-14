import P.M55684
import P.M23190

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655
open w439130.V.w214750.v126221 (subst)
open w439130.V.w214750.v126221.w163626 (v609126 w531472)

namespace w885648

theorem w811663 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : w021680 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w021680, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [w021680, subst] at hp ⊢ <;> rw [hp]

theorem w895353 {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : w332159 G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : v992012 N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [v609126]
  refine hQ N F γ c _ ⟨_, 1, w531472 hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end w885648

open w885648 in
theorem w699925 (G : ℕ → ℕ) (hQ : w332159 G) : w885648 G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (w439130.V.v817492.w720699.w917806 c q).trans hq.1, w895353 hQ c hq, ?_⟩
  · rw [w811663, h, map_zero]
  · have := w811663 (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end w439130.v262029.v819083.w964330
