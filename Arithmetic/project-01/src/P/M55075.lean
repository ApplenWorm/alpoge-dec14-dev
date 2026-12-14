import Mathlib
import P.M45796
import P.M77948
import P.M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M

open MvPolynomial w733392.E w733392.G

noncomputable section

def w463390 : Prop := ∀ (k : Fin 3) (j : ℕ), (w637756 j).map (V ℚ k) = 0

def w364527 : Prop := ∀ b : w550267 ℚ,
  w098693 (D ℚ) (w917679 b) = PowerSeries.derivative (R := w550267 ℚ) (w917679 b) ∧
    PowerSeries.derivative (R := w550267 ℚ) (w917679 b) = w917679 (D ℚ b)

def w796501 : Prop :=
  ∀ (w927159 K : Type) [Field w927159] [Field K] [Algebra w927159 K] (w396367 : Derivation w927159 K K) (l l' : K)
    (n n' : Fin 3 → K), (w268184 w396367 l n).det ≠ 0 →
    (w268184 w396367 l n).det • w120220 w396367 l' (w120220 w396367 l' (w120220 w396367 l' n')) =
      (w268184 w396367 l' n').mulVec ((w268184 w396367 l n).adjugate.mulVec (w120220 w396367 l (w120220 w396367 l (w120220 w396367 l n)))) →
    (w268184 w396367 l' n' * (w268184 w396367 l n)⁻¹).map w396367 =
      w396367 l' • (w934579 l' * (w268184 w396367 l' n' * (w268184 w396367 l n)⁻¹)) -
        w396367 l • ((w268184 w396367 l' n' * (w268184 w396367 l n)⁻¹) * w934579 l)

def w102489 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (v601280 ℤ) ≠ 0 → ∃! n : Fin 3 → K, w224396 d y n

def w961068 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (w871030 : Type) [Field w871030] [CharZero w871030]
    (η : Fin 10 → w871030) (d : Derivation ℚ w871030 w871030) (i : Fin 10),
    1024 ≤ δ → w960950 x z δ ξ lam mu m → w802876 z δ ξ m η → w916375 z lam m η ≠ 0 →
    i.val < z → w101243 z η d i →
      (∀ n : Fin 3 → w871030, w224396 d (w140923 lam η) n → ∀ k, n k ∈ w196953 z δ lam m η 1) ∧
        ∀ n' : Fin 3 → w871030, w224396 d (w656543 lam η) n' → ∀ k, n' k ∈ w196953 z δ lam m η 1

def w882884 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), w767388 y → w767388 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → w960950 (w178212 y q) z δ ξ lam mu m →
    ∀ (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030) (d : Fin 10 → Derivation ℚ w871030 w871030),
    w802876 z δ ξ m η → aeval (w140923 lam η) (w575353 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → w101243 z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (w140923 lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → w224396 (d i) (w140923 lam η) 0) →
      w733392.Core.w426908 y (δ ^ 14)

def w030224 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), w767388 y → w767388 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → w960950 (w178212 y q) z δ ξ lam mu m →
    ∀ (w871030 : Type) [Field w871030] [CharZero w871030] (η : Fin 10 → w871030) (d : Fin 10 → Derivation ℚ w871030 w871030),
    w802876 z δ ξ m η → aeval (w140923 lam η) (w575353 ℤ) = 0 ∧ aeval (w656543 lam η) (w575353 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → w101243 z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (w140923 lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → w871030,
    w224396 (d i) (w140923 lam η) n → w224396 (d i) (w656543 lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation w871030 (WithTop ℤ)) (π : w871030), w932045 (κ := w943568 z η) (η w) nu π →
    0 < nu (w312948 lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (w022117 (w543874 δ) i')) / ((w543874 δ).factorial : w871030)) ≤
          (((w543874 δ : ℕ) : ℤ) : WithTop ℤ)

end

end w733392.M
