module

public import P.M32817
public import P.M62496

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

abbrev w646443 (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section w057328
variable {B : Type} [Fintype B]
abbrev v080436 (B : Type) : Type := B → ℝ × ℝ
def w733344 (j : B → ℕ) (κ : ℝ) : Measure (v080436 B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def v957874 (s t : B → ℝ≥0) (ω : v080436 B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def w340883 (ω : v080436 B) (β : B) : ℝ := (ω β).1 + (ω β).2
def w344779 [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure w478944 where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace w478944
variable (P : w478944)
def w178482 : Set (v080436 B) := {ω | ∀ β, P.A ≤ w340883 ω β ∧ 0 ≤ (ω β).2}
def w179815 : Set (v080436 B) := P.w178482 ∩ ({ω | ∃ β, P.A + P.Δ ≤ w340883 ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def w207015 : Set (v080436 B) := {ω | ∀ β, P.A ≤ w340883 ω β ∧ w340883 ω β < P.A + P.Δ}
def w682062 : Set (v080436 B) := P.w207015 ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : v080436 B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def w040854 (G : Set (B → ℝ)) : Set (v080436 B) := P.w207015 ∩ {ω | (fun β => (ω β).2) ∈ G}
def w533395 (G : Set (B → ℝ)) : Set (v080436 B) := P.w207015 ∩ {ω | P.y ω ∈ G}
structure v364617 (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  w421817 : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  w339360 : P.Δ = P.ε * P.N
  w641148 : 8 ≤ P.ε * P.Δ
  w722946 : 0 < P.A
  w492416 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  w543108 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(w733344 j κ).real (P.w040854 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  w884229 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(w733344 j κ).real (P.w533395 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (w733344 j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  w356112 : 0 ≤ P.s
  w938749 : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end w478944

def w799124 (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def w790592 (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := w799124 0 0 N
end w057328

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure w207321 (Ω : w322504.{0} (w646443 p)) (j : B → ℕ) (κ : ℝ) where
  C : w420018 (v080436 B) (Ω.Sub Unit)
  law : C.ν = w733344 j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  w536150 : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ v957874 s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, w553964 (g S) = w553964 S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  w402734 : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (w340883 ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (w340883 ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (v080436 B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    w553964 (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev w088082 (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev w165243 {A : Type} [Ring A] [Algebra (w646443 p) A] (T : w846893.v174850 (w088082 j) →₀ A) (ε : w846893.w300491 p B (w646443 p)) : A :=
  w846893.val T ε

namespace w207321
variable {Ω : w322504.{0} (w646443 p)} {κ : ℝ} (X : w207321 p Ω j κ)
def e : Set (v080436 B) → Ω.tov747052.w775052 := (w074632 X.C).choose
def w441847 (D : ℕ) (k : B → ℤ) : Set (v080436 B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : w478944) : Ω.Sub Unit := X.C.cell P.w178482
def v129527 (P : w478944) : Ω.Sub Unit := X.C.cell P.w179815
def v436134 (P : w478944) : Ω.Sub Unit := X.C.cell (P.w178482 \ P.w682062)
def w702372 (P : w478944) : ℝ := w919496.rel (X.M P) (X.v129527 P)
def w264495 (D : ℕ) (F : w846893.w300491 p B (w646443 p) → Ω.tov747052.w775052) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : w846893.v174850 (w088082 j) →₀ Ω.tov747052.w775052,
    (∀ I ∈ co.support, ∀ β, (w846893.w731930 p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (w441847 (p := p) D k') * F ξ * X.e (w441847 (p := p) D k) = w165243 co ξ
end w207321

structure w592318 {Ω : w322504.{0} (w646443 p)} {κ : ℝ} (X : w207321 p Ω j κ) (D c : ℕ) where
  U : w846893.w300491 p B (w646443 p) → Ω.tov747052.w775052ˣ
  zero : U 0 = 1
  poly : X.w264495 D fun ξ => (U ξ).1
  w608375 : X.w264495 D fun ξ => (U ξ)⁻¹.1
  w214993 : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (w340883 ⁻¹' F))
  w308294 : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).v945542 (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  w692588 : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).v945542 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (w344779 T) 0 a).v945542 (U (w846893.w664217 p (w646443 p) z)).1 ≤
    X.Y z (w344779 T) 0 (a - c / (p : ℝ) ^ D)

structure v501792 (M : w322504.{0} (w646443 p)) (j : B → ℕ) (c : ℕ) where
  G : w420888 M (B → ℕ)
  U : w846893.w300491 p B (w646443 p) → M.tov747052.w775052ˣ
  zero : U 0 = 1
  co : w846893.v174850 (w088082 j) →₀ M.tov747052.w775052
  w803227 : w846893.v174850 (w088082 j) →₀ M.tov747052.w775052
  U_eq : ∀ ξ, (U ξ).1 = w165243 co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = w165243 w803227 ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * w803227 I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + w846893.w731930 p I β
  w692588 : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure w979351 (N : w322504.{0} (w646443 p)) (j : B → ℕ) where
  G : w420888 N (B → ℕ)
  T : w846893.v174850 (w088082 j) →₀ N.tov747052.w775052
  rep : w846893.w710721 p (w646443 p) T
  w378219 : ∀ I d, T I * G.π d = G.π (d + w846893.w731930 p I) * T I

structure w277862 {M : w322504.{0} (w646443 p)} {c : ℕ} (w : v501792 M j c) (s : ℕ) (η : ℝ) where
  N : w322504.{0} (w646443 p)
  a : w979351 N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  w649978 : ∀ S, w553964 S ≤ w553964 (lift S)
  w459166 : ∀ S, w553964 (lift S) ≤ (1 + η) * w553964 S
  w575121 : ∀ d, a.G.v121055 {d} ≤ lift (w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  w380272 : ∀ H : Set (B → ℕ),
    lift (w.G.v121055 H) ≤ a.G.v121055 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.v121055 {d}).v945542 (w165243 a.T ε) ≤
    lift ((w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).v945542 (w.U ε).1)

def w726233 (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure v974137 {Ω : w322504.{0} (w646443 p)} {κ : ℝ} (X : w207321 p Ω j κ) (P : w478944) (D : ℕ) where
  N : w322504.{0} (w646443 p)
  a : w979351 N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.v436134 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  w895121 : ∀ S, lift (S ⊓ X.M P ⊔ X.v436134 P) = lift S
  lift_top : lift ⊤ = ⊤
  w649978 : ∀ S, w553964 (S ⊓ X.M P) - w553964 (S ⊓ X.v436134 P) ≤ w553964 (lift S)
  w459166 : ∀ S, w553964 (lift S) ≤ w553964 (S ⊓ X.M P) - w553964 (S ⊓ X.v436134 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, w726233 p j D d β ≤ P.R + P.Δ + 2
  w389415 : ∀ d, a.G.v121055 {d} ≤ lift (X.C.cell (P.w682062 ∩ {ω | ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2}))
  w905240 : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.v121055 {d | ∃ ω ∈ E ∩ P.w682062, ∀ β, |P.y ω β - w726233 p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w726233 p j D d β) →
    (a.G.v121055 {d}).v945542 (w165243 a.T (w846893.w664217 p (w646443 p) z)) ≤ lift (X.Y z (w344779 T) 0 c)
end Geometry

end w357961.w560388.w779380
