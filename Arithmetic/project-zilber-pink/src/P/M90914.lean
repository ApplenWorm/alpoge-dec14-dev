module
public import P.M69152

@[expose] public section

noncomputable section
namespace w439130.w000119.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w000119

abbrev w049505 (r m : ℕ) : w667447 r → ℕ := fun _ => m + 1

def v224228 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def w479220 (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) : w300491 p (Fin 5) (v129527 K (w049505 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K) (ρ j)

def w635708 (k : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) : Submodule K (v129527 K (w049505 r m)) :=
  w783971 p K (m + 1) k (w479220 p K r m ρ)

def w402618 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    Submodule K (v129527 K (w025609 d r m)) :=
  w783971 p K (m + 1) k (w247660 p K d r m ρ)

def w126839 (i : Fin d) : v129527 K (w049505 r m) →ₐ[K] v129527 K (w025609 d r m) :=
  ev (p := p) K (w049505 r m) (fun y => w317477 p (w025609 d r m) K (y, i))

def w569591 (y : w667447 r) : v129527 K (w049505 r m) := w199037 p (w049505 r m) K (X y)

def w454515 : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
  ![w317477 p (w049505 r m) K w667447.w136368, w317477 p (w049505 r m) K w667447.v198511]

end

section w738162
variable (K : Type) [Field K] (d r : ℕ)

def w368838 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (w667447 r × Fin d) K :=
  aeval ![X (w667447.w136368, i), X (w667447.v198511, i)] (h i)

def w891719 (w103971 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (w667447 r × Fin d) K :=
  X (w667447.w136368, i) ^ w103971 * w368838 K d r h i

def w026800 (w103971 E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (w667447 r × Fin d) K :=
  X (w667447.w136368, i) ^ (w103971 + δ i) * (∏ i' ∈ Finset.univ.erase i, X (w667447.w136368, i')) ^ E

def w249105 (w103971 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (w667447 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), w891719 K d r w103971 h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), w026800 K d r w103971 (E ((i : ℕ) + 1)) δ i

def w743224 (w103971 : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  w103971 + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def w058155 (c : K) (i : Fin d) : MvPolynomial (w667447 r × Fin d) K :=
  X (w667447.w073645, i) * X (w667447.w136368, i) + X (w667447.w214677, i) * X (w667447.v198511, i) - C c

end w738162

end w439130.w000119.w851393
