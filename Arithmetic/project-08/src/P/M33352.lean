import P.M95527

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

abbrev w049505 (r m : ℕ) : v574918 r → ℕ := fun _ => m + 1
abbrev w225893 (d r m : ℕ) : v574918 r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def w479220 : w300491 p (Fin 7) (v129527 K (w049505 r m)) := fun j => aeval (w317477 p (w049505 r m) K) (rel r j)
def w901910 : w300491 p (Fin 7 × Fin d) (v129527 K (w225893 d r m)) :=
  fun x => aeval (fun y => w317477 p (w225893 d r m) K (y, x.2)) (rel r x.1)
def w635708 (k : ℕ) : Submodule K (v129527 K (w049505 r m)) := w783971 p K (m + 1) k (w479220 p K r m)
def w402618 (k : ℕ) : Submodule K (v129527 K (w225893 d r m)) := w783971 p K (m + 1) k (w901910 p K d r m)
def w126839 (i : Fin d) : v129527 K (w049505 r m) →ₐ[K] v129527 K (w225893 d r m) :=
  ev (p := p) K (w049505 r m) (fun y => w317477 p (w225893 d r m) K (y, i))
def w472556 : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
  ![w317477 p (w049505 r m) K v574918.v599770 ^ r * w317477 p (w049505 r m) K v574918.v604374, w317477 p (w049505 r m) K v574918.v641011 ^ r * w317477 p (w049505 r m) K v574918.w277002]
def w569591 (y : v574918 r) : v129527 K (w049505 r m) := w199037 p (w049505 r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def w368838 (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (v574918 r × Fin d) K :=
  aeval ![X (v574918.a, i), X (v574918.c, i) - X (v574918.a, i)] h
def w666467 (κ : ℕ) (i : Fin d) : ℕ := w354531 d κ ((i : ℕ) + 1)
def w026800 (κ δ : ℕ) (i : Fin d) : MvPolynomial (v574918 r × Fin d) K :=
  X (v574918.c, i) ^ δ * X (v574918.m, i) ^ w666467 d κ i * (∏ i' ∈ Finset.univ.erase i, X (v574918.c, i')) ^ w666467 d κ i
def w249105 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (v574918 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), w368838 K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), w026800 K d r κ δ i
def w889142 (j : Fin 7) (i : Fin d) : MvPolynomial (v574918 r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def w191955 (r s l m : ℕ) : ℕ := w355979 m * ((r - 1) * l - s * r)
def w932453 (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * w355979 m * (l + s))
def w476057 (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, w666467 d κ i'
def w111033 (d κ : ℕ) (i : Fin d) : ℕ := w666467 d κ i

end w439130.A
