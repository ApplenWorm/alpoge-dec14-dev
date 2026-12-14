import P.M47063
import P.M38878

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

section
variable {ι κ : Type} {s : ℕ}

def w699046 (u : ℕ → ι) : ℕ → Unit → MvPolynomial ι ℤ := fun j _ => X (u j)

def w716883 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) : w056039 ι Unit s → ℝ := w232697 n k τ (w699046 u)

def w829441 (s : ℕ) (j : ℕ) : w056039 ι Unit s := w024830 s j ()

def w195741 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) : MvPolynomial (w056039 ι Unit s) R :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι Unit s) (E - Finsupp.weight w a))
    (U.coeff a)

def w126728 {R : Type} [CommRing R] (n k : ℕ) (τ : ι → ℝ) (E : κ → ℕ) (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) :
    w844196 κ Unit s → MvPolynomial (w056039 ι Unit s) R
  | Sum.inl i => w195741 (w927159 n k τ) (E i) (ρ i)
  | Sum.inr ((j, f), a) => (![X (Sum.inl (u j)) - X (w147868 j f 0) * X (w147868 j f 1),
      X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1] : Fin 2 → MvPolynomial (w056039 ι Unit s) R) a
end

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

def w986759 (q : ℕ) (x : 𝓞 F) : ℕ := Nat.log q ⌊house (x : F)⌋₊

def w744622 (s : ℕ) (z : ι → 𝓞 F) (u : ℕ → ι) (M : 𝓞 F) : 𝓞 F := M * ∏ j : Fin s, z (u j)

def w696057 (n k q : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : w056039 ι Unit s → 𝓞 F
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, _), a)) => (![z (u j), (q : 𝓞 F) ^ w986759 q (z (u j)),
      (q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j), c j] : Fin 4 → 𝓞 F) a

def w859413 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) : w056039 ι Unit s → ℕ
  | Sum.inl l => w529005 n k q J * w927159 n k τ l
  | Sum.inr (Sum.inl _) => w529005 n k q J
  | Sum.inr (Sum.inr ((j, _), a)) => (![w986759 q (z (u j)), w529005 n k q J * w927159 n k τ (u j), w986759 q (z (u j)) + 1,
      w529005 n k q J + 1] : Fin 4 → ℕ) a

def w479713 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (i : κ) : ℕ :=
  (ρ i).support.sup fun a => Finsupp.weight (w927159 n k τ) a
end Field

end w439130.w906888.w735106
