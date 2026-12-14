module

public import P.M85574

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
def X : Type := S.w733139
instance : w593988 S.X := w593988.v052705 S.w733139 S.w461947 S.w223065 S.w665507
instance : MulAction w675311 S.X where
  smul g x := ⟨S.w415434 g x.1, S.w096957 g x.1 x.2⟩
  one_smul x := Subtype.ext (S.w758399 x.1)
  mul_smul g h x := Subtype.ext (S.w900181 g h x.1)
def D (x : S.X) : ℝ := S.w154632 x.1
def v832321 (a : ℝ≥0) : Set S.X := {x | x.1 ∈ S.w083006 a}
def v311397 (a : ℝ≥0) (x : S.X) : S.X := ⟨S.w179099 a x.1, w083006.w050328 (S.w396231 a x.1 x.2)⟩
def rep (x : S.X) : ℕ → S.A.M.F := x.2.1.choose
theorem w851747 (x : S.X) : S.v208099 (S.rep x) x.1 := x.2.1.choose_spec

def v035323 (x : S.X) (w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F) : Prop := w781595 S.d R S.lam x.1 w
open Classical in
def K {σ : Type} [Fintype σ] (Z : σ → w453644) (a : σ × Fin R.n → ℝ≥0) : S.X :=
  if h : (∀ α i, Loc (Z α i)) ∧ ∃ x : S.X, ∃ E, R.w648824 Z E ∧ S.v035323 x fun p => S.ζ p (E p) a then
    h.2.choose
  else 0
def w881442 (x y z : S.A.M.F) : S.A.M.F := v754111 S.A.mass (w447294 ℚ) ![x, y, z] (0, 1)
def w744042 (x y z : S.X) : ℝ :=
  w973788 R.U fun i => w903466.w225675 (S.w881442 (S.rep x i) (S.rep y i) (S.rep z i)) / S.lam i
def w118274 (v : ℕ → ℕ) (y z : S.X) : ℝ :=
  w973788 R.U fun i => S.A.w464261 (v i) (S.rep y i) (S.rep z i) / ((S.lam i : ℝ) ^ 2 * R.J i)

structure w537143 : Type 1 where
  B : Type
  [w734432 : MetricSpace B]
  [w010438 : v767560 B]
  [w158012 : MulAction w675311 B]
  [w571457 : IsIsometricSMul w675311 B]
  ν : S.X → B
  w427330 : S.X → B → ℝ
attribute [instance] w537143.w734432 w537143.w010438 w537143.w158012 w537143.w571457
variable {S}
structure w537143.v602443 (v : S.w537143) : Prop where
  w628312 : ∀ (g : w675311) x, v.ν (g • x) = g • v.ν x
  w623901 : ∀ x y, dist (v.ν x) (v.ν y) ≤ dist x y
  w791263 : ∀ x, dist (v.ν x) (v.ν 0) = w225675 x
  w144505 : ∀ x, v767560.w496661 (v.w427330 x)
  w462505 : ∀ x, v.w427330 x (v.ν 0) = 0
  w110835 : ∀ (t : ℝ≥0) x p, v.w427330 (t • x) p = t * v.w427330 x p
  w588041 : ∀ (g : w675311) x p, v.w427330 (g • x) (g • p) = v.w427330 x p
  w200129 : ∀ x y p q, (v.w427330 x p - v.w427330 y p) - (v.w427330 x q - v.w427330 y q) ≤ dist x y * dist p q
  w908617 : ∀ x z, w530770 x z ≤ v.w427330 x (v.ν z)
  w534185 : ∀ x p, dist p (v.ν x) ^ 2 ≤ dist p (v.ν 0) ^ 2 + w225675 x ^ 2 - 2 * v.w427330 x p
variable (S)
def v928440 (m : ℕ) : Finset Nat.Primes := (m.primeFactors.subtype Nat.Prime :)
abbrev w703009 := ℕ → ∀ ℓ, S.A.X ℓ
def w506045 (u : ℕ → ℕ) (n n' : S.w703009) (i : ℕ) : ℝ :=
  (∑ ℓ ∈ v928440 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2) /
    (Real.log (u i) * (S.lam i : ℝ) ^ 2)
def w768461 (u : ℕ → ℕ) (n : S.w703009) : Prop :=
  (∀ i ℓ, (S.A.pl ℓ).w907786 (n i ℓ) = 0) ∧
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), S.w506045 u n (fun _ _ => v887503.o) i ≤ C
variable {S}
structure w534041 (u : ℕ → ℕ) (v : S.w537143) (pt : S.w703009 → v.B) : Prop where
  surj : ∀ p, ∃ n, S.w768461 u n ∧ pt n = p
  w832431 : ∀ n n', S.w768461 u n → S.w768461 u n' →
    Tendsto (S.w506045 u n n') (R.U : Filter ℕ) (𝓝 (dist (pt n) (pt n') ^ 2))
  w827110 : ∀ (g : w675311) n, S.w768461 u n →
    S.w768461 u (fun i ℓ => g i • n i ℓ) ∧ g • pt n = pt fun i ℓ => g i • n i ℓ
  w284144 : ∀ (x : S.X) y, S.v208099 y x.1 →
    S.w768461 u (fun i ℓ => (S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i)) ∧
    v.ν x = pt fun i ℓ => (S.A.pl ℓ).v885041 (((u i).factorization ℓ : ℝ≥0) • y i)
  w949475 : ∀ (x : S.X) y n, S.v208099 y x.1 → S.w768461 u n → Tendsto (fun i =>
    (∑ ℓ ∈ v928440 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) /
      (Real.log (u i) * (S.lam i : ℝ) ^ 2))
    (R.U : Filter ℕ) (𝓝 (v.w427330 x (pt n)))
structure w681553 (u : ℕ → ℕ) (v : S.w537143) : Prop where
  w731718 : ∀ (x z : S.X) y y' (ρ ρ' : ℕ → ℕ) (c : ℝ) (t : ℕ → ℚ) (ξ : ℝ≥0),
    S.v208099 y x.1 → S.v208099 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ' i) ∧
      (ρ i : ℝ) ≤ c * S.lam i ∧ (ρ' i : ℝ) ≤ c * S.lam i ∧ 1 ≤ |t i|) →
    Tendsto (fun i => Real.log |(t i : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ξ) →
    Tendsto (fun i =>
        S.d.w731718 (y i) (y' i) (ρ i) (ρ' i) (t i) / ((S.lam i : ℝ) ^ 2 * Real.log (u i)))
      (R.U : Filter ℕ) (𝓝 (v.w427330 x (v.ν (ξ • z))))
  col : ∀ (x z : S.X) y y' (c : ℕ) (e : ℝ), S.v208099 y x.1 → S.v208099 y' z.1 →
    (∀ᶠ i in (R.U : Filter ℕ), w904492.w327685 (y i) (c * S.lam i) ∧ w904492.w327685 (y' i) (c * S.lam i) ∧
      S.d.w354763 (y i) (y' i) ≤ e * ((S.lam i : ℝ) ^ 2 * Real.log (u i))) →
    ∀ n, v.w427330 x n + v.w427330 z n - e ≤ v.w427330 (x ⊞ z) n
end v232698

end w357961.w075803
