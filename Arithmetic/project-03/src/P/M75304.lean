import P.M40951
import P.M43655

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

def w733343 (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  w806292 a u ∧ (w643889 a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def w467722 (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = w321188 β Q m

def w820725 (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (w643889 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def w966123 {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def w141269 {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = w966123 β

def w035868 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ w141269 β, (Q i).eval (x : ℂ) * β i ^ m).re

def w146320 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (w141269 β).sup fun i => (Q i).natDegree

def w570454 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ w141269 β, (Q i).coeff (w146320 β Q) * β i ^ m).re

def w612299 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ w141269 β, ((Q i).natDegree + 1)

def w389237 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ w035868 β Q x m

def w643925 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, w570454 β Q m < 0

def w940569 (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), w035868 β Q x m =
      w966123 β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def w800532 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  w389237 β Q ∨ w643925 β Q ∨ w612299 β Q ≤ 5 ∨ w612299 β Q = 7 ∨
    (w612299 β Q = 6 ∧ ¬w940569 7 β Q)

def w368302 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < w558593 k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    w467722 u (w558593 k) r β Q → 0 < s → P s β Q

def w609207 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q

def w354126 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def w691623 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (w558593 k * m + r) : ℝ) * w035868 β Q m m

def w276568 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ w691623 N

def w219184 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      w389237 β Q → ∀ m, N k H ≤ m → 0 ≤ u (w558593 k * m + r)

def w662842 (N W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      w643925 β Q → ∀ M, N k H ≤ M →
        ∃ m, M ≤ m ∧ m < M + W k H ∧ u (w558593 k * m + r) < 0

def w395588 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      0 < s → ¬w389237 β Q → ¬w643925 β Q →
        6 ≤ w612299 β Q ∧ w612299 β Q ≠ 7

def w070796 (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      w612299 β Q = 6 → ¬w940569 7 β Q → ¬w389237 β Q →
        (∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (w558593 k * m + r) < 0) ∧
          ∀ M, ∃ m, M ≤ m ∧ u (w558593 k * m + r) < 0

def w604360 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (w558593 k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (w558593 k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (w558593 k * m + r) < 0)

def w081435 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ w604360 P N N'

def w155325 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, w820725 a init →
    w368302 P a.length (w875853 a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ w875853 a init m)

def w782307 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, w820725 a init →
    w368302 P a.length (w875853 a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ w875853 a init m)

def w572746 : Prop :=
  w081435 (fun _ β Q => w389237 β Q ∨ w643925 β Q) ∧
    w155325 (fun _ β Q => w389237 β Q ∨ w643925 β Q) ∧
      w782307 (fun _ β Q => w389237 β Q ∨ w643925 β Q)

def w762158 : Prop :=
  w155325 (fun _ β Q => w146320 β Q = 0) ∧
    w782307 (fun _ β Q => w146320 β Q = 0)

def w647727 : Prop :=
  w081435 (fun _ β Q => w800532 β Q) ∧
    w155325 (fun _ β Q => w800532 β Q) ∧
      w782307 (fun _ β Q => w800532 β Q)

def w295832 : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, w820725 a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ w875853 a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ w875853 a init m)

end w439130.v447140.v204334
