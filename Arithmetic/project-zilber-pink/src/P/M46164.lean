import P.M09725
import P.M43982

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888

abbrev w667447 (r : ℕ) : Type := w966525 r

namespace w667447
variable {r : ℕ}
abbrev w136368 : w667447 r := .inl 0
abbrev v198511 : w667447 r := .inl 1
abbrev beta : w667447 r := .inl 2
abbrev v537254 : w667447 r := .inl 3
abbrev zeta : w667447 r := .inl 4
abbrev v258472 : w667447 r := .inl 5
abbrev w433116 : w667447 r := .inl 6
abbrev lead : w667447 r := .inl 7
abbrev w073645 : w667447 r := .inl 8
abbrev w214677 : w667447 r := .inl 9
abbrev v804236 (j : Fin (r ^ 2 + 1)) : w667447 r := .inr j
end w667447

abbrev w049505 (r m : ℕ) : w667447 r → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def w479220 (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) : w300491 p (Fin 5) (v129527 K (w049505 r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w317477 p (w049505 r m) K) (ρ j)

def w635708 (k : ℕ) (ρ : Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) : Submodule K (v129527 K (w049505 r m)) :=
  w783971 p K (m + 1) k (w479220 p K r m ρ)

def w569591 (y : w667447 r) : v129527 K (w049505 r m) := w199037 p (w049505 r m) K (X y)

def w454515 : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
  ![w317477 p (w049505 r m) K w667447.w136368, w317477 p (w049505 r m) K w667447.v198511]

def w673526 (K' : ℕ) {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) :
    Fin 5 → MvPolynomial (w667447 r) (WittVector p K) :=
  w597723 r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def w151515 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (v129527 K (w049505 r m)) :=
  eval₂ (WittVector.map (C : K →+* v129527 K (w049505 r m))) (w454515 p K r m) G

def w207692 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (v129527 K (w049505 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (w317477 p (w049505 r m) K w667447.v198511 - WittVector.map C (θ w) * w317477 p (w049505 r m) K w667447.w136368)

end

def w191924 (q r : ℕ) (τ : w667447 r → ℝ) : ℝ :=
  max (τ w667447.w136368) (max (τ w667447.v198511) ((r * τ w667447.beta + τ w667447.v537254) / q))

end w439130.w906888.w042895.w851393
