module
public import P.M44426
public import P.M96927

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w806292 {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def w643889 {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def w019829 (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  w806292 a u ∧ (w643889 a).Separable ∧ (w643889 a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def w389621 {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def w429092 {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def w069693 {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def w337575 {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def w964535 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * w337575 x (e i)

def w235638 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def w230892 (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def w601773 (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def w803121 (n d h : ℕ) : ℕ := (n * h * w601773 d + 2 * n + 2) ^ n + 1

def w684701 (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def w496017 (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def w850194 (n k κ : ℕ) : ℕ := 4 * κ * (2 * w496017 n k + 1) ^ n + 1

def w518697 (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def w484003 {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def w958964 (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def w084524 (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ w958964 s D₀ * (w958964 s D₀ * (h + D₀ + 1) + 1) + h + 1)

def w681034 {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def w439661 (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def w055708 (d s m D₀ h : ℕ) : ℕ :=
  ((2 * w518697 s D₀) ^ s + 1) *
    3 ^ (2 * d * w439661 ((2 * w518697 s D₀) ^ s) (w958964 s D₀) (w084524 s m D₀ h))

def w026530 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def w493020 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * w230892 d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * w230892 d h * (n + 2 * d * h) + 1

def w748694 (n d h : ℕ) : ℕ :=
  let Lt := w026530 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := w055708 d n (2 * n) (w684701 n (w803121 n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (w850194 n k (3 ^ (d * (n * w496017 n k * hν + 1))) + 2)

def w352530 (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def w684830 (k H d : ℕ) : ℕ := k * (w352530 k H + w026530 d * H + 1)

def w707927 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => w026530 d *
    ((Finset.range (k + 1)).sup (fun n => w493020 A n d (w684830 k H d) (C k d * (1 + k * H))) + 1)

def w114975 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => w026530 d *
    ((Finset.range (k + 1)).sup (fun n => w493020 A n d (w684830 k H d) (C k d * (1 + k * H)) +
      w748694 n d (w684830 k H d)) + 1)

end w439130.v447140.v804606
