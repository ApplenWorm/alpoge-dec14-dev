module
public import P.M21204
public import P.M05058

@[expose] public section

namespace w439130.v447140

def w886195 (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def w858573 (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def w356611 (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (w886195 n d t + 1)

def w210011 (n d t : ℕ) : ℕ := w858573 (2 * (n - 1)) (w886195 n d t) + w356611 n d t + 4 * n

def w581183 (n d t : ℕ) : ℕ := 6 * w210011 n d t + w886195 n d t + 8 * (d + 2)

def w283155 (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def w836684 (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def w538339 (B : ℕ → ℕ) (n d t : ℕ) : ℕ := w836684 (w283155 (B (w581183 n d t)) (B (w581183 n d t)) (w581183 n d t)) d

def w591814 (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def w149115 (t : ℕ) : ℕ := 12 * t + 11

def w246411 (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (w591814 d t) d (w149115 t) + 8 * (d + 2) * (t + 1))

end w439130.v447140

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

def w793855 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def w540466 (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def w209927 (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def w307991 (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (w080701.w702044 p) n k (fun j => aeval (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p)) (w192940 F j)) τ
      (w209927 γ₀ γ₁)
      (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466 K (3 * h) j f) 2,
    ev (w080701.w702044 p) (fun _ : Fin 3 => n) (w664217 p (w080701.w702044 p) (w041377 F x y)) P ≠ 0

def w428036 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w206100 F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ k * (1 + Real.log (w859874 F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → w206100 F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    w307991 p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def w053542 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def w690265 (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, w053542 n d (w581183 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      w428036 n d (w581183 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def w576437 : Prop := w690265 w449064

def w110591 (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w123670 d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def w459539 (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → w206100 F x y ≠ 0 →
    C * (1 + Real.log (w859874 F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(w206100 F x y : ℝ)|

def w155979 : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → w053542 n d k K h e t₀ κ → w428036 n d k K h e t₀ κ →
    v285448 (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w206100 F 1 0 ≠ 0 → w459539 d κ (w283155 J₀ Q k) F

def w231272 : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w206100 F 1 0 ≠ 0 → w459539 d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, w000119 d F → w123670 d κ 0 (w836684 C d) F

def w829334 : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, w322954 C → w006371 (w246411 C)

end w439130.v447140
