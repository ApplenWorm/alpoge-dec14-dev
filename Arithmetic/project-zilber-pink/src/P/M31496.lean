module
public import P.M45997
public import P.M22940
public import P.M69931

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803
open w903466

namespace v232698
variable {R : w913560} (S : v232698 R)

abbrev w599178 : Type := ℕ → S.A.M.Sub Unit

theorem w544664 :
    ∃ (N : Type) (_ : w694147 N), Nonempty (w694147.v821677 R.U (fun _ => S.A.M.Sub Unit) N) := by
  obtain ⟨N, ⟨U⟩⟩ := w322504.w544664 R.U (fun _ => S.A.M) _ fun _ => le_rfl
  exact ⟨_, inferInstance, ⟨U.w521594 Unit⟩⟩

def w226473 : Type := S.w544664.choose

instance : w694147 S.w226473 := S.w544664.choose_spec.choose

def w664113 : w694147.v821677 R.U (fun _ => S.A.M.Sub Unit) S.w226473 :=
  S.w544664.choose_spec.choose_spec.some

abbrev v500975 : LatticeHom S.w599178 S.w226473 := S.w664113.cls

theorem w620613 (T T' : S.w599178) : S.v500975 (T ⊔ T') = S.v500975 T ⊔ S.v500975 T' :=
  map_sup _ _ _

theorem w341674 (T T' : S.w599178) : S.v500975 (T ⊓ T') = S.v500975 T ⊓ S.v500975 T' :=
  map_inf _ _ _

def v651521 (T : S.w226473) : S.w599178 := (S.w664113.surj T).choose

theorem w718080 (T : S.w226473) : S.v500975 (S.v651521 T) = T :=
  (S.w664113.surj T).choose_spec

def w831028 (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def v602423 (x : S.X) : w560912 S.w226473 := S.w664113.v054060 (S.w831028 (S.rep x))

structure w193074 (T : S.w599178) : Prop where
  word : ∀ i, S.A.v968609 (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def w934158 (T : S.w599178) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • w560912.v777704 (T i)).v933416 (-(⌊(S.lam i : ℝ) * w322504.w553964 (T i)⌋ : ℤ))

open Classical in
def v510590 (T : S.w599178) : S.X := if h : ∃ x : S.X, S.v208099 (S.w934158 T) x.1 then h.choose else 0

def v201174 (T : S.w599178) : ℝ := w973788 R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : w913560) : v921748 := .inf (u₀ R)

def w469344 (x z : S.X) : ℝ := S.v319415.w427330 (P₀ R) x (S.v319415.ν (P₀ R) z)

def w760293 (z : S.X) (T : S.w599178) : ℝ := S.v201174 T + S.w469344 (S.v510590 T) z

def v970510 (z : S.X) (T : S.w599178) : Prop := S.w193074 T ∧ S.w760293 z T = 0

def v759745 (T T' : S.w599178) : ℝ :=
  w973788 R.U fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.w640768 ℓ (T i) (T' i)) / (S.lam i * R.J i)

def w862484 (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ v928440 m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.w199037 ℓ U)
      ((S.A.pl ℓ).T.w247121 (φ * m.factorization ℓ) (S.A.w199037 ℓ U'))).toReal

def v725453 (u : ℕ → ℕ) (g : ℝ) (T T' : S.w599178) : ℝ :=
  w973788 R.U fun i => S.w862484 (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev w236753 : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure w440246 (T : S.w599178) (V : S.w236753) : Prop where
  tm : S.w193074 T
  w305471 : Tendsto (fun p : ℕ × Nat.Primes => w919496.v560712 (S.A.red p.2 (T p.1)) (V p))
    R.w113581 (𝓝 0)

end v232698

def w496816 {L : Type*} [w694147 L] (y y' : w560912 L) : Prop :=
  ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a

end w357961.w075803
