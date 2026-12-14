module

public import P.M31764
public import P.M62496
import P.M19582

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev w957165 : w846893.v973332 dep → ℕ := fun β => β.1.2
variable {dep}
def v834982 (dep : ι → ℕ) (T : Finset ι) : Finset (w846893.v973332 dep) :=
  Finset.univ.filter fun β => β.1.1 ∈ T
def w529675 (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type :=
  {a : w846893.v174850 dep // w846893.w935783 p 1 a < N}
theorem w917798 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (w529675 p dep N) :=
  Set.Finite.to_subtype (s := {a | w846893.w935783 p 1 a < N})
    ((w846893.w453686
      (w := fun β : w846893.v973332 dep => 1 / (p : ℝ) ^ β.1.2)
      (fun _ => one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) _)) N).subset
      (Set.setOf_subset_setOf.2 fun _ => le_of_lt))
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (w529675 p dep N) :=
  @Fintype.ofFinite _ (w917798 p N)

structure v352836 (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (w646443 p) A]
    (T : w846893.v174850 (w846893.w088082 dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, w846893.v129527 (w646443 p) dep →ₗ[w646443 p] w846893.w461399 p dep (w646443 p) N
  e : (ι → ℤ) → w846893.v129527 (w646443 p) dep
  ϱ : w846893.v129527 (w646443 p) dep →ₐ[w646443 p] A
  μ : w846893.v129527 (w646443 p) dep →ₐ[w646443 p] A
  dist : w846893.v411299 p dep (w646443 p) π e
  lift : w846893.Lift p (w646443 p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (w529675 p dep N) (w646443 p) (w846893.w461399 p dep (w646443 p) N)
  w378108 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure w342987 (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : w322504.{0} (w646443 p)
  κ : ℝ
  X : w207321 p Ω (w957165 dep) κ
  P : w478944
  ok : P.v364617 (w957165 dep) κ
  w396367 : ℕ
  m : v974137 X P w396367
  cut : P.R + P.Δ + 3 ≤ p
  h : v352836 p (dep := dep) m.a.T w396367 P.N
attribute [instance] w342987.hp

namespace w342987
variable (S : w342987 dep)
def w818240 : ℝ := ∏ β : w846893.v973332 dep, (S.p : ℝ) ^ β.1.2
def w856897 : ℕ := ⌈S.P.N⌉₊
def v015092 (t : w846893.v973332 dep → ℕ) : Set (w846893.v973332 dep → ℕ) :=
  {d | ∀ β, d β / S.p ^ S.w396367 = t β}
def v382616 (t : w846893.v973332 dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.v121055 (S.v015092 t)
def w492574 (s : w846893.v973332 dep → ℕ) (f : S.m.N.tov747052.w775052) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.w396367 • s) * f
def w219439 (β : w846893.v973332 dep) : S.m.N.tov747052.w775052 := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def v569334 : S.m.N.Sub Unit := Sub.w884235 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.w856897))) ⊥
structure v893965 (t : w846893.v973332 dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.w818240 * w553964 (S.v382616 t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.w818240 * w553964 (S.v382616 t ⊓ S.v569334) ≤ C * S.P.ε * S.P.r
def v494687 : Matrix Unit (w529675 S.p dep S.P.N) S.m.N.tov747052.w775052 :=
  fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def w626286 (t : w846893.v973332 dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (w529675 S.p dep S.P.N) :=
  (S.v382616 t).pow _ ⊓ Sub.w747238 S.v494687 (S.m.lift Z)
def v804134 (t : w846893.v973332 dep → ℕ)
    (b : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) :
    S.m.N.Sub (w529675 S.p dep S.P.N) :=
  w668941 (b.map S.h.bas.equivFun.toLinearMap) (S.v382616 t)
def w824822 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (w344779 (v834982 dep T)) 0 ((v834982 dep T).card * S.P.A - θ) ⊔
    S.X.v129527 S.P
def w421557 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N) :=
  w846893.w181772 S.p dep (w646443 S.p) S.P.N
    (w846893.w084218 dep (w646443 S.p) (w846893.w664217 S.p (w646443 S.p) z)
      (w846893.w502878 T) θ)
def w257974 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.v129527 S.P
def w694382 (ω : ι → ℝ≥0) (γ : ℝ) :
    Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N) :=
  w846893.w181772 S.p dep (w646443 S.p) S.P.N
    (w846893.w240864 S.p dep (w646443 S.p) (fun l => ω l) γ)
end w342987

def w874003 (dep : ι → ℕ) (Q : w342987 dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : w342987 dep, S.P.ε ≤ ε₀ → Q S C

end w357961.w560388.w779380
