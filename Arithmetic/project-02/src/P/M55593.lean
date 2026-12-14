import P.M12227

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

def v542752 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (w837720 A.F t)) +
    A.B.v918804 t S

def w848103 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.w199037 ℓ (⊤ : A.M.Sub ι) = (A.v132842 ℓ).T.o.pow ι ∧ A.B.w199037 ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.w199037 ℓ (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) = A.B.w199037 ℓ S ⊓ v747052.Sub.v663963 t ⊥ ∧
    (A.B.w199037 ℓ S).map t ≤ A.B.w199037 ℓ (S.map (w837720 A.F t))

def w900469 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.w546686 ℓ (s * t) S + A.B.w546686 ℓ t (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.w546686 ℓ s (S.map (w837720 A.F t)) + A.B.w546686 ℓ t S

def w163343 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.w546686 ℓ (q • t) S =
      A.B.w546686 ℓ t S + ENNReal.ofReal (padicValInt ℓ q * w322504.w553964 (S.map (w837720 A.F t)))

def w807862 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.w546686 ℓ t S = 0

def w627754 : Prop :=
  ∀ (A : v166225) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F t') (⊥ : A.M.Sub κ) → A.B.w546686 ℓ t S = A.B.w546686 ℓ t' S

def w719639 : Prop :=
  ∀ (A : v166225) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def w935227 : Prop :=
  ∀ (A : v166225) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.tow058570.v968609 S →
    v542752 A S (s * t) + v542752 A (S ⊓ v747052.Sub.v663963 (w837720 A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      v542752 A S t + v542752 A (S.map (w837720 A.F t)) s

def w593573 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.tow058570.v968609 S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    v542752 A S g ≤ w322504.w553964 S * Real.log q + w522081 g

def w869063 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.tow058570.v968609 X →
    v542752 A X (w179921 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def w483957 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.tow058570.v968609 K → q ≠ 0 →
    v542752 A K (q • w788089 κ ι) = w322504.w553964 K * Real.log |(q : ℝ)|

def w220551 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ v747052.Sub.v663963 (w837720 A.F t - w837720 A.F t') (⊥ : A.M.Sub κ) → v542752 A S t = v542752 A S t'

end w439130.w906888.v602443.w514021.v262492
