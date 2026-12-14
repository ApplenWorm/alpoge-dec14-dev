import P.M12227

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

def w705835 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (π : A.w682678),
    2 * H < (π.1 : ℕ) → (∃ E' : w904492.v999155 (A.A₀.res π.1).M k, C.E.w540751 π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def w600056 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (P : Nat.Primes) (s : Finset (A.v129527 →+* v608917 P))
    (E' : (A.v129527 →+* v608917 P) → w904492.v999155 (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.w540751 ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, w322504.w553964 (E.w915440 e) ≤ w322504.w553964 ((E' τ).w915440 e)) ∧
    ∑ τ ∈ s, (w322504.w553964 ((E' τ).w915440 e) - w322504.w553964 (E.w915440 e)) ≤
      A.dim * (A.B.w546686 P (w982506.v388986 (w982506.co E.w858857 E.R e))
        ((⊤ : A.M.Sub (Fin e)).w530411 (w982506.lam E.z E.R))).toReal

def w273078 : Prop :=
  ∀ (A : v166225) {k : ℕ} (E : A.B.w494126 k) (π : A.w682678) (E' : w904492.v999155 (A.A₀.res π.1).M k) (s : A.v129527), E.w540751 π E' →
    E'.w932892 (Pair.v163401 π s, 1) →
    dist (A.w420401 π (E.v892529 ((s : A.F), 1))) (E'.v892529 (Pair.v163401 π s, 1)) ^ 2 ≤
      4 * E.w492462 * ∑ j ∈ Finset.range (2 * E.w492462), (w322504.w553964 ((E'.w915440 (j + 1))) - w322504.w553964 (E.w915440 (j + 1)))

def w647684 : Prop :=
  ∀ (A : v166225) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.w569116 k R H N z) (π : A.w682678)
    (E' : w904492.v999155 (A.A₀.res π.1).M k) (s : A.v129527), C.E.w540751 π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.w932892 (Pair.v163401 π s, 1) →
    v568159 π.1 (fun v => w910115 (N v : ZMod π.1)) (fun v => A.w420401 π (z v)) (w356867 (π.2 s)) =
      E'.v892529 (Pair.v163401 π s, 1)

end w439130.w906888.v602443.w514021
