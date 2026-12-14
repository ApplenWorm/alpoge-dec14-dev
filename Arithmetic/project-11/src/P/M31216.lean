import P.M67108
import P.M17319
import P.M16955
import P.M29448
import P.M56484
import P.M71008
import P.M52671
import P.M58801

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 v080436 w344779 w420888 v501792 w979351 w207321 w478944 w165243 w957165 v834982)
open w357961.w560388.w846893 (v174850 v973332 v129527 w664217 w935783 v411299 w240864 w084218 w502878)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure v868193 (Ω : w322504.{0} (w646443 p)) (j : B → ℕ) (κ : ℝ) extends w207321 p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  w990904 : ∀ β c, C.w911999 (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (v080436 B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    w553964 (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : w322504.{0} (w646443 p)} {κ : ℝ}
structure w569137 {M : w322504.{0} (w646443 p)} {c : ℕ} (w : v501792 M j c) (s : ℕ) (η : ℝ) where
  N : w322504.{0} (w646443 p)
  a : w979351 N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, w553964 S ≤ w553964 (lift S) ∧ w553964 (lift S) ≤ (1 + η) * w553964 S
  w582376 : ∀ S, w.G.v897839 S → a.G.v897839 (lift S)
  le_lift : ∀ d, a.G.v121055 {d} ≤ lift (w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.v121055 H) ≤ a.G.v121055 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.v121055 {d}).v945542 (w165243 a.T ε) ≤ lift ((w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + s}).v945542 (w.U ε).1)

structure v272186 (X : w207321 p Ω j κ) (P : w478944) (η : ℝ) {N : w322504.{0} (w646443 p)} (G : w420888 N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.v436134 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  w895121 : ∀ S, lift (S ⊓ X.M P ⊔ X.v436134 P) = lift S
  length : ∀ S, w553964 (lift S) - (w553964 (S ⊓ X.M P) - w553964 (S ⊓ X.v436134 P)) ∈ Set.Icc 0 η
  w582376 : ∀ S, X.C.w911999 S → G.v897839 (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.v121055 {d} ≤ lift (X.C.cell (P.w682062 ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.v121055 {d | ∃ ω ∈ E ∩ P.w682062, ∀ β, |P.y ω β - τ d β| ≤ r}

structure v737608 (X : w207321 p Ω j κ) (P : w478944) (D : ℕ) (η : ℝ) where
  N : w322504.{0} (w646443 p)
  a : w979351 N j
  L : v272186 X P η a.G (w560388.w779380.w726233 p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w560388.w779380.w726233 p j D d β) →
    (a.G.v121055 {d}).v945542 (w165243 a.T (w664217 p (w646443 p) z)) ≤ L.lift (X.Y z (w344779 T) 0 c)
end Blocks

section w988133
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def w614340 (p : ℕ) (t : v973332 dep → ℕ) (β : v973332 dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def w404436 (p : ℕ) (ω : ι → ℝ) (t : v973332 dep → ℕ) : ℝ := ∑ β, ω β.1.1 * w614340 p t β

structure w404550 (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : w322504.{0} (w646443 p)
  G : w420888 N (v973332 dep → ℕ)
  ϱ : v129527 (w646443 p) dep →ₐ[w646443 p] N.tov747052.w775052
  ν : v973332 dep → N.tov747052.w775052
  r : v973332 dep → v174850 dep →₀ N.tov747052.w775052
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  w727026 : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  w410106 : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  w734052 : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ w935783 p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace w404550
variable (Z : w404550 p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.v121055 {t | ∀ β, a ≤ w614340 p t β ∧ w614340 p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.w884235 ((Finset.univ : Finset (v973332 dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure w507421 (h : ℕ) where
  π : v174850 dep →₀ Z.N.tov747052.w775052
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, w935783 p (w502878 {l}) a = ∑ β ∈ v834982 dep {l}, w614340 p t β
  linear : ∀ β a, w935783 p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (v973332 dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, w614340 p t β ≤ h) → S ≤ Z.G.v121055 H →
    (∀ t ∈ H, S.v945542 (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → w553964 S ≤ w553964 (Z.G.v121055 H ⊓ Z.kernel h)
end w404550

variable {Ω : w322504.{0} (w646443 p)} {κ : ℝ}
structure w128386 (X : w207321 p Ω (w957165 dep) κ) (P : w478944) (η : ℝ) (e : (ι → ℤ) → v129527 (w646443 p) dep)
    extends w404550 p dep where
  L : v272186 X P η G (w614340 p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (v973332 dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - w614340 p t β) →
    (G.v121055 {t}).v945542 (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (w344779 T) 0 c)
  last : ∀ β, ∃ f : Polynomial (w646443 p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - w614340 p t β →
    (G.v121055 {t}).v945542 (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def w185648 (X : w207321 p Ω (w957165 dep) κ) (P : w478944) : w667447 ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (w344779 (v834982 dep T)) 0 ((v834982 dep T).card * P.A - θ * P.N) ⊔ X.v129527 P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.v129527 P
def w128386.v452872 {X : w207321 p Ω (w957165 dep) κ} {P : w478944} {η : ℝ} {e : (ι → ℤ) → v129527 (w646443 p) dep}
    (Z : w128386 X P η e) : w667447 ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.v121055 {t | ∑ β ∈ v834982 dep T, (w614340 p t β - P.Δ + 6) ≤ θ * P.N}).v945542 (Z.ϱ (e z)) ⊔
      Z.L.lift (X.v129527 P)
  | .c ω γ => Z.L.lift (w185648 X P (.c ω γ))
def v732368 : w667447 ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def w124723 (e : ℝ) : w667447 ι (ι → ℤ) → w667447 ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def w451021 (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    w689164 (w667447 ι (ι → ℤ)) → Submodule (w646443 p) (v129527 (w646443 p) dep)
  | .atom (.t z T θ) => w084218 dep (w646443 p) (w664217 p (w646443 p) z) (w502878 T) (θ * N) ⊓ w240864 p dep (w646443 p) 1 N'
  | .atom (.c ω γ) => w240864 p dep (w646443 p) (fun l => (ω l : ℝ)) (γ * N) ⊓ w240864 p dep (w646443 p) 1 N'
  | .sup x y => w451021 p dep N N' x ⊓ w451021 p dep N N' y
  | .inf x y => w451021 p dep N N' x ⊔ w451021 p dep N N' y
end w988133

def v394629 (b n : ℕ) (a e σ : ℝ) : w478944 :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def w132213 {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : v973332 dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (v973332 dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure w991617 (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  w938749 : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  w865349 : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure w725681 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : w991617 (Fintype.card (v973332 dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : w322504.{0} (w646443 p)
  X : v868193 p Ω (w957165 dep) (σ ^ 2)
  E : (ι → ℤ) → v129527 (w646443 p) dep
  dist : ∃ π, v411299 p dep (w646443 p) π E
  Z : w128386 X.tow207321 (v394629 (Fintype.card (v973332 dep)) n a e σ) (1 / (4 * σ)) E

def w594417 (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), w725681 p dep n a e σ → ℝ → w478944 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : w725681 p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (v973332 dep)) (v394629 (Fintype.card (v973332 dep)) n a e σ)

end w439130.w873140
