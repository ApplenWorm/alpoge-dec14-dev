import P.M75304

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

def w572932 : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, w321188 β Q m = 0) → ∀ i, Q i = 0

def w118750 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ w792472 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def w689213 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < w558593 k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        w091271 (B k H) D ∧ (∀ i, w091271 (B k H) (β i)) ∧
        (∀ i j, w091271 (B k H) ((Q i).coeff j)) ∧
        w467722 u (w558593 k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def w993394 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ w689213 B

def w816185 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ w792472 β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def w357448 : Prop :=
  w572932 → w118750 → w816185

def w915389 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      0 < s → ¬w643925 β Q →
        ∃ i, β i = (w966123 β : ℂ) ∧ (Q i).natDegree = w146320 β Q

def w160861 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      0 < s → ¬w389237 β Q → ¬w643925 β Q →
        1 ≤ w146320 β Q ∧ ∃ j ∈ w141269 β,
          β j ≠ (w966123 β : ℂ) ∧ (Q j).natDegree = w146320 β Q

def w339079 : Prop :=
  w816185 → w915389 → w160861 → w395588

def w102962 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ w219184 N

def w120272 : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ w662842 N W

def w395884 (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), w733343 k H a u → ∀ r < w558593 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), w467722 u (w558593 k) r β Q →
      w612299 β Q = 6 → ¬w940569 7 β Q → ¬w389237 β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (w558593 k * m + r) < 0

def w915430 : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ w395884 fun N k H => N' (N, k, H)

def w815232 : Prop :=
  w395588 → w102962 → w120272 → w915430 →
    w081435 fun _ β Q => w800532 β Q

def w707474 : Prop :=
  ∀ a init : List ℤ, w820725 a init →
    w733343 a.length (w029831 a init) (fun i => a.get i) (w875853 a init)

def w516875 : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, w081435 P →
    w155325 P ∧ w782307 P

end w439130.v447140.v204334
