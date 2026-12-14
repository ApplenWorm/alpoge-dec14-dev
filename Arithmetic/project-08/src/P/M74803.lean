module
public import P.M37975

@[expose] public section

namespace w387988

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

noncomputable def w719564 {L : Type} [Field L] (r : RatFunc L) : RatFunc L :=
  (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num) *
        algebraMap L[X] (RatFunc L) r.denom -
      algebraMap L[X] (RatFunc L) r.num *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)) /
    algebraMap L[X] (RatFunc L) r.denom ^ 2

noncomputable def w767112 {L : Type} [Field L] (A B : L) : RatFunc L :=
  RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B

noncomputable def w117578 {L : Type} [Field L] (A B : L) (h : RatFunc L) : RatFunc L :=
  w767112 A B * w719564 h + (3 * RatFunc.X ^ 2 + RatFunc.C A) / 2 * h

def w566442 {R : Type} [CommRing R] (A : R) (p : ℕ) (x : ℕ → R) : R :=
  A - 5 * ∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)

def w158316 {R : Type} [CommRing R] (A B : R) (p : ℕ) (x : ℕ → R) : R :=
  B - 7 * ∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)

noncomputable def w685134 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  RatFunc.X + ∑ k ∈ Finset.Ico 1 p,
    (RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) +
      2 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 2)

def w772445 {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : Prop :=
  w767112 A B * w719564 (w685134 A B p x) ^ 2 =
    w685134 A B p x ^ 3 + RatFunc.C (w566442 A p x) * w685134 A B p x +
      RatFunc.C (w158316 A B p x)

def w192437 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ) (T : W.toAffine.Point),
    W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 → W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      w772445 W.a₄ W.a₆ p (fun k => (k • T).xRep 0)

def w207111 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧),
    w772445 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) →
      ∃ h : RatFunc (LaurentSeries K),
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (w566442 A p x))) *
              w685134 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
            RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (w158316 A B p x)))) /
          (2 * (w685134 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                  (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (w566442 A p x)) *
                  w685134 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (w158316 A B p x)))) =
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A)) * RatFunc.X +
              RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B))) /
            (2 * w767112 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B)) +
          w117578 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) h

def w384828 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B a b : L) (h : RatFunc L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    RatFunc.C a + RatFunc.C b * RatFunc.X = w117578 A B h → a = 0 ∧ b = 0

def w733430 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B α β : L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ (a b : L) (U : L[X]),
      Polynomial.C α * Polynomial.X + Polynomial.C β =
          2 * (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) *
              (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.derivative U) -
            U * (3 * Polynomial.X ^ 2 + Polynomial.C A) ∧
        2 * (4 * A ^ 3 + 27 * B ^ 2) * b = 3 * (2 * A * β - 3 * B * α)

def w886249 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B e : L),
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.X - RatFunc.C e + w117578 A B (-2 / (RatFunc.X - RatFunc.C e))

def w685697 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B A' B' : L) (I : RatFunc L) (U : L[X]),
    w767112 A B * w719564 I ^ 2 = I ^ 3 + RatFunc.C A' * I + RatFunc.C B' →
    w719564 I ≠ 0 →
      w117578 A B
          (Polynomial.aeval I U / (I ^ 3 + RatFunc.C A' * I + RatFunc.C B') * w719564 I) =
        Polynomial.aeval I (Polynomial.derivative U) -
          Polynomial.aeval I U * (3 * I ^ 2 + RatFunc.C A') /
            (2 * (I ^ 3 + RatFunc.C A' * I + RatFunc.C B'))

def w795076 : Prop :=
  w387516 → w476456 → w994546 → w192437 →
    w207111 → w384828 → w733430 → w886249 →
      w685697 → w389861

end w387988
