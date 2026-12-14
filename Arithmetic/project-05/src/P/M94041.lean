module
public import P.M09024

@[expose] public section

noncomputable section
namespace w439130.V.w052580
open MvPolynomial

def w417568 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (ξ : ℕ → K) (W : MvPolynomial ℕ ℤ),
  W ∈ supported ℤ (Set.Iio (a + n + 1)) → aeval ξ W = 0 →
    (∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ξ f = 0 → W ∣ f) →
    (∀ κ : K, ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio (a + n)) ∧ p ∈ supported ℤ (Set.Iio (a + n + 1)) ∧
      aeval ξ D ≠ 0 ∧ aeval ξ D * κ = aeval ξ p) →
    ∀ (J : ℕ) (A : Fin J → w624375 (fun i : Fin a => ξ i) n), v028727 A →
      ∃ P : w706430, P.1.val X = W ∧ P.check a (a + n) = true

def w501636 : Prop := w173926 → w417568

def w602876 : Prop := w417568 → w612245

end w439130.V.w052580
