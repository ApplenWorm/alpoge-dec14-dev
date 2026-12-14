import P.M38407

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w809431 : Prop :=
  ∀ (A : v166225) (y : A.M.F) (R : ℕ), A.w152852 y → w904492.w327685 y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.v957260 (y.step i)

def w897541 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (e : ℕ), e ≤ 2 * E.w492462 + 1 → 1 ≤ E.w492462 →
    ∑ v, -A.D (E.z v) - 300 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462) ≤ A.dg.deg (E.w915440 e)

def w296078 : Prop :=
  ∀ (A : v166225) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.tow058570.v968609 S →
    A.dg.deg S + A.B.v918804 (w645948.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).v663963 (w837720 A.F (w645948.ev 0 e))) +
        A.dg.deg (S.map (w837720 A.F (w645948.ev 0 e))) + 2 * w894435 (e + 1)

def w436776 : Prop :=
  ∀ (A : v166225) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.tow058570.v968609 S →
    A.dg.deg (S.map (w837720 A.F (w645948.w995356 e))) ≤ A.dg.deg S + 2 * w894435 (2 * e + 1)

def w435915 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k), E.w932892 (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.w546686 ℓ (w645948.ev 0 (e + 1)) (E.w915440 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.w915440 e) - A.dg.deg (E.w915440 (e + 1)) + A.v957260 ((E.v892529 (0, 1)).step ((E.w492462 : ℝ) - e)) +
        4 * w894435 (2 * e + 2)

def w720238 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k), E.w932892 (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, w574944 A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.v892529 (0, 1)) + 400 * (E.w492462 : ℝ) ^ 2 * Real.log (2 * E.H * E.w492462)

end w439130.w906888.v602443.w237942
