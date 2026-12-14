import P.M33226
import P.M12102

namespace w595962

open w313156 w277889

def w474959 (e : ℕ → ℕ) (g : ℕ) : ℕ := w598664 e g * w586307 g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem w429577 (e : ℕ → ℕ) (g : ℕ) : w586307 g ∣ w474959 e g := dvd_mul_left _ _

theorem w796635 (h : w299671 e C) :
    w528229 (w474959 e) fun g => w996782 e C g (w474959 e g) := fun g =>
  have z : w474959 e g ≠ 0 :=
    mul_ne_zero (w681018 e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((w117689 g).mul_right _).mul_right _, w715496 h z (dvd_mul_right _ _)⟩

theorem w652980 (he : Computable e) : Computable (w474959 e) := by
  have h : Computable fun g => w748248 g 2 := w775731.comp .id (.const 2)
  have h' : Computable w586307 := by
    unfold w586307
    exact w823596.w686899.mul (.const 2) (w823596.w686899.v038148 (w823596.w686899.mul (by fun_prop) h))
  unfold w474959
  exact w823596.w686899.mul (w388391 he) h'

theorem w451781 (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => w996782 e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => w555874 e x.1 := (w435228 he).comp .fst
  have h₂ : Computable fun g => w023460 (w211005 g (M g) (4 * (g + 1).factorial)) :=
    w993052.comp (w549644 .id hM (by fun_prop))
  exact w823596.w686899.add (w823596.w686899.mul (w823596.w686899.mul h₁ (w823596.w686899.add (h₂.comp .fst) (.const 1))) .snd)
    (w823596.w686899.w980339 (w823596.w686899.map (w823596.w686899.v377363 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem w028967 (h : w547078) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ w528229 M C' ∧ ∀ g, w586307 g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, w652980 he, w451781 he hC (w652980 he), w796635 h,
    w429577 e⟩

end w595962
