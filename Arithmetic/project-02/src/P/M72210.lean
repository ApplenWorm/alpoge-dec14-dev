module
public import P.M18623
public import P.M45340

@[expose] public section

noncomputable section
namespace w387988.w430892
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w436414.w665258 (hF : w732178) (hρ : v178736 ρ) {T : w424533 ρ}
    (hT : ∀ j, T.w449565 j) {t : ℕ} (X : w436414 T t) (hX : X.w275534) : X.w998114 := by
  obtain ⟨D⟩ := w436414.w023067 hT hX
  exact D.w231397 hF hρ hT

end w387988.w430892
