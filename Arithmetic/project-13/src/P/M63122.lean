import P.M29951

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w615795 {A : v166225} {k : ℕ} (E : A.B.w494126 k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.w858857 v 0 0 * p.1 + E.w858857 v 0 1 * p.2

def v542752 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ v747052.Sub.v663963 (w837720 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (w837720 A.F t)) +
    A.B.v918804 t S

def w219998 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.w932892 ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.w492462 →
    v542752 A (E.w915440 (j + 1)) (w904492.w781849 p (j + 1)) ≤
      j * ht p * w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j)) + 3 * w894435
          (4 * E.w492462 + 1)

def w011423 : Prop :=
  ∀ (A : v166225) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.tow058570.v968609 S →
    A.dg.deg (S.map (w837720 A.F (w904492.w271316 p.2 (-p.1) e))) ≤
        A.dg.deg S - w322504.w553964 S * ht p + 2 * w894435 (2 * e + 1)

def w164430 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.w932892 ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).v463997) * padicValInt ℓ (w615795 E v p) *
        w322504.w553964 ((E.w915440 e).map (w837720 A.F (w904492.w781849 p e))) -
      A.B.w689796 ℓ ((E.w915440 e).map (w837720 A.F (w904492.w781849 p e)))
        ((A.v132842 ℓ).v885041 ((padicValInt ℓ (w615795 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.w546686 ℓ (w904492.w781849 p e) (E.w915440 e)).toReal

def w895838 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.w932892 ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.w915440 (j + 1)) - A.dg.deg (E.w915440 j) + w322504.w553964 (E.w915440 j) * ht p - 2 * w894435 (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (w615795 E v p) * Real.log ℓ) *
          w322504.w553964 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.w689796 ℓ
            ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j))
          ((A.v132842 ℓ).v885041 ((padicValInt ℓ (w615795 E v p) : ℝ≥0) • E.z v)) -
        v542752 A (E.w915440 (j + 1)) (w904492.w781849 p (j + 1)) ≤
      A.v957260 ((E.v892529 ((p.1 : A.F), (p.2 : A.F))).step ((E.w492462 : ℝ) - j))

def w443116 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.w932892 ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.w915440 (2 * E.w492462)) + ht p * (w225675 (E.v892529 ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.w492462 ^ 2) +
        (E.w492462 + (E.v892529 ((p.1 : A.F), (p.2 : A.F))).v463997) *
          ∑ v, (E.R v - (E.z v).v463997) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (w615795 E v p) * Real.log ℓ -
        200 * E.w492462 ^ 2 * Real.log (2 * E.w492462) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.v132842 ℓ).b (E.v892529 ((p.1 : A.F), (p.2 : A.F)))
          ((A.v132842 ℓ).v885041 ((padicValInt ℓ (w615795 E v p) : ℝ≥0) • E.z v)) -
        A.D (E.v892529 ((p.1 : A.F), (p.2 : A.F)))

end w439130.w906888.v602443.w237942
