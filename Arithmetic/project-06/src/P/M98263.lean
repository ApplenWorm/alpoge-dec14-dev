import P.M06702

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

def w860690 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.w932892 (0, 1) → u ≠ 0 →
    E.w932892 ((u : A.F), 1) → A.w152852 z → w904492.w327685 z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.w629235 e).w625229 1 z R - z.v463997 * E.w687699 e) -
        2 * R * (A.B.w546686 ℓ (w645948.ev 0 e) (E.w915440 e)).toReal ≤
      A.B.w689796 ℓ ((E.w915440 e).map (w837720 A.F (w645948.ev u e))) ((A.v132842 ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))

def w733280 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.w932892 (0, 1) → u ≠ 0 →
    E.w932892 ((u : A.F), 1) → A.w152852 z → w904492.w327685 z R →
    padicValInt ℓ u * ((E.h A.v296260).w625229 1 z R - z.v463997 * ∑ v, (E.z v).v463997) - 2 * R * w574944 A E ℓ ≤
      (A.v132842 ℓ).b (E.v892529 ((u : A.F), 1)) ((A.v132842 ℓ).v885041 ((padicValInt ℓ u : ℝ≥0) • z))

end w439130.w906888.v602443.w237942
