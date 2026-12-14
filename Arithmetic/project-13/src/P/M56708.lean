import P.M99862
import P.M13222

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

def w538283 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.tow058570.v968609 S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (w837720 A.F t)) +
      A.B.v918804 t S ≤ w322504.w553964 (S.map (w837720 A.F t)) * Real.log q + 2 * w894435 (Fintype.card ι + Fintype.card κ)

def w986043 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.tow058570.v968609 Λ →
    A.dg.deg (w982506.v076777 (w837720 A.F t) Λ) ≤
      A.dg.deg (Λ.v663963 (w837720 A.F t)) + w894435 (Fintype.card ι + Fintype.card κ)

def w245957 : Prop :=
  ∀ (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.tow058570.v968609 Λ → 1 ≤ N → v232916 t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).w530411 Λ).map (w837720 A.F (w982506.v388986 t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.w546686 ℓ (w982506.v388986 t) ((⊤ : A.M.Sub ι).w530411 Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * w894435 (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.v663963 (w837720 A.F t))

def w018014 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k), A.dg.deg (w982506.lam E.z E.R) = ∑ v, -A.D (E.z v)

def w359073 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.w492462 → e ≤ 2 * E.w492462 + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.w546686 P (w982506.v388986 (w982506.co E.w858857 E.R e))
      ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))).toReal -
      90 * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ A.dg.deg (E.w915440 e)

def w065523 : Prop := ∀ (A : v166225) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def w511547 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (s : A.v129527), E.w932892 ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (w903616 E s (e + 1)) ≤ A.dg.deg (w903616 E s e) +
      A.v957260 ((E.w915440 (e + 1)).map (w781849 ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def w622358 : Prop :=
  ∀ (A : v166225) (s : A.v129527) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.tow058570.v968609 S →
    A.dg.deg S - e * (e * (Real.log 2 + w168457 s) + w848556 A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (v341367 (w741098 (w453264 s) e)))

end w439130.w906888.v602443.w514021
