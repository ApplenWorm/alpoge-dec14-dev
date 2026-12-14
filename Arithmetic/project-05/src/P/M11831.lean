module
public import P.M37235

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w190676
open MvPolynomial

variable {E ι : Type} [Field E] [Fintype ι] {r : ℕ}

def v489398 (ℓ : Fin r → ι → E) (k : Fin r) : MvPolynomial ι E := ∑ i, C (ℓ k i) * X i

def w444146 (t : ι → ℕ) : MvPolynomial ι E := ∑ i, (t i : MvPolynomial ι E) * X i

def v748800 (ℓ : Fin r → ι → E) (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) : MvPolynomial ι E :=
  P.eval₂ (aeval (v489398 ℓ)).toRingHom (w444146 t)

theorem w760866 {A : Type} [CommRing A] [Algebra E A] (ℓ : Fin r → ι → E)
    (P : Polynomial (MvPolynomial (Fin r) E)) (t : ι → ℕ) (z : ι → A) :
    aeval z (v748800 ℓ P t) =
      P.eval₂ (aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i).toRingHom (∑ i, (t i : A) * z i) := by
  rw [v748800, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · have key : (aeval z).comp (aeval (v489398 ℓ)) = aeval fun k => ∑ i, algebraMap E A (ℓ k i) * z i := by
      rw [comp_aeval]
      congr 1
      funext k
      simp [v489398]
    rw [← key]
    rfl
  · simp [w444146]

def w332908 (G : ℕ → ℕ) (m : ℕ) : ℕ := G (G (2 * (2 * m + 1) ^ (m + 1) + 2) + (2 * m + 1) ^ (m + 1))

def v258190 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (G (G g))

def v992182 (G : ℕ → ℕ) (g : ℕ) : ℕ := v258190 G g ^ g

def w131092 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (v992182 G g * g + v258190 G g)

def w601869 (G : ℕ → ℕ) (g : ℕ) : ℕ := G (w131092 G g)

def w008383 (G : ℕ → ℕ) (g : ℕ) : ℕ := w332908 G (w601869 G g)

def w438239 (G : ℕ → ℕ) (g : ℕ) : ℕ := G ((w008383 G g + 2) ^ (w008383 G g + 4))

end w190676
end w387988.w430892
