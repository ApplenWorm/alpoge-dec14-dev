import Mathlib
import P.M98769
import P.M18300
import P.M68975

namespace v648205

namespace w507089

namespace w413431

variable {A : Type*} [AddCommGroup A]

private lemma w302558 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (w843171 : AddMonoid.End B) (w666333 : AddMonoid.End C) (n : ℕ)
    (hA : w878995 σA n) (hB : w878995 w843171 n) (hC : w878995 w666333 n)
    (f₀ : v019152 σA n →+ v019152 w843171 n) (f₁ : v019152 w843171 n →+ v019152 w666333 n) (f₂ : v019152 w666333 n →+ w881043 σA n)
    (f₃ : w881043 σA n →+ w881043 w843171 n) (f₄ : w881043 w843171 n →+ w881043 w666333 n) (f₅ : w881043 w666333 n →+ v019152 σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    w020314 w843171 n = w020314 σA n * w020314 w666333 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := w320791 f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (w881043 σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (w881043 w843171 n) := by exact_mod_cast Nat.card_pos
  have w042049 : (0 : ℚ) < Nat.card (w881043 w666333 n) := by exact_mod_cast Nat.card_pos
  have w288224 : (Nat.card (v019152 σA n) : ℚ) * Nat.card (v019152 w666333 n) * Nat.card (w881043 w843171 n) =
      (Nat.card (v019152 w843171 n) : ℚ) * Nat.card (w881043 σA n) * Nat.card (w881043 w666333 n) := by
    exact_mod_cast key
  unfold w020314
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 w042049).ne']
  linear_combination -w288224

theorem w443331 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (w843171 : AddMonoid.End B) (w666333 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = w843171 (f a)) (w496416 : ∀ b, g (w843171 b) = w666333 (g b))
    (hA : σA ^ n = 1) (hB : w843171 ^ n = 1) (hC : w666333 ^ n = 1) :
    (w878995 σA n → w878995 w666333 n → w878995 w843171 n ∧ w020314 w843171 n = w020314 σA n * w020314 w666333 n) ∧
    (w878995 σA n → w878995 w843171 n → w878995 w666333 n ∧ w020314 w843171 n = w020314 σA n * w020314 w666333 n) ∧
    (w878995 w843171 n → w878995 w666333 n → w878995 σA n ∧ w020314 w843171 n = w020314 σA n * w020314 w666333 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    w225474 σA w843171 w666333 n f g hf hg hfg hfσ w496416 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : w878995 w843171 n := ⟨w903576 f₀ f₁ e₀, w903576 f₃ f₄ e₃⟩
    exact ⟨hb, w302558 σA w843171 w666333 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : w878995 w666333 n := ⟨w903576 f₁ f₂ e₁, w903576 f₄ f₅ e₄⟩
    exact ⟨hc, w302558 σA w843171 w666333 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : w878995 σA n := ⟨w903576 f₅ f₀ e₅, w903576 f₂ f₃ e₂⟩
    exact ⟨ha, w302558 σA w843171 w666333 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end w413431

end w507089

end v648205
