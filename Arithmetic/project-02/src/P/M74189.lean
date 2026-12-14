import P.M33554
import P.M70465
import P.M57357

noncomputable section

namespace w439130.w618655

open MvPolynomial V.w052580 w824234 Encodable Module w902588
open scoped Classical

section
variable {k : Type} [Field k]

def v692232 (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : v107705, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (v189870 y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def v036057 (i : ℕ) : k := if i < 2 * r then x i else 0

def w383403 : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def v010796 (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * v189870 1 x j = 0 ∨
  v692232 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * v189870 1 x j ^ n)) fun u =>
    if u % 2 = 0 then v036057 r x u / x (2 * i) else v189870 1 (v036057 r x) (u / 2) / v189870 1 x j

def v169189 (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  v692232 N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else v036057 r x u / x (2 * l + 1)

end

def v858588 (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  v463997 fun b : w267866 L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List v107705) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, v922859 E fun i => if i < 2 * r then x i else y i

def w731757 (E : List v107705) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : v107705), encode p ≤ N ∧
  (∃ τ, p.val (v189870 τ γ) ≠ 0) ∧ ∀ τ, p.val (v189870 τ γ) ≠ 0 → ∃ x, Proj E r x ∧ w383403 r x ∧ v169189 r x n N γ τ

def w106247 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), v696127 L τ → p L Ω τ

structure w634652 : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → v692232 N y z → v692232 N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : v692232 N (σ y) (σ ∘ z) ↔ v692232 N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, v692232 N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : v692232 N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def w992787 : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), w383403 r x → (∃ n N, v010796 r x m n N) ∨ ¬w106247 fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, w694117 (v036057 r x) x' → v858588 L τ (fun i : Fin r => x' (2 * i + 1)) ≤ v858588 L τ fun i : Fin r => x' (2 * i)

def w433460 : Prop := w106247 fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), w383403 r x →
  v858588 L τ (fun i : Fin r => x (2 * i)) < v858588 L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), v169189 r x n N (fun i => algebraMap L Ω (γ i)) τ

def w766708 : Prop := w106247 fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), w383403 r x →
  v169189 r x n N (fun i => algebraMap L Ω (γ i)) τ →
    v858588 L τ (fun i : Fin r => x (2 * i)) < v858588 L τ fun i : Fin r => x (2 * i + 1)

def v304901 : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, v696127 L τ ∧ ∀ i, γ i ∈ L

structure w304857 : Prop where
  proj : v750849 fun (a : List v107705 × ℕ) x => Proj a.1 a.2 x
  w381627 : v750849 fun (r : ℕ) x => w383403 r x
  pos : v750849 fun (a : ℕ × ℕ × ℕ × ℕ) x => v010796 a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ w383403 a.2.1 x ∧
    v169189 a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  w543017 : v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) _ => w731757 a.1 a.2.1 a.2.2.1 a.2.2.2

def w709063 : Prop := ∀ (E : List v107705) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → w383403 r x →
  ∃ n N, v010796 r x m n N ∨ w731757 E r n N

def v046268 : Prop := ∃ W : ℕ → ℕ, w733139 W ∧ ∀ (E : List v107705) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), v696127 L τ →
  ∀ x, Proj E r x → w383403 r x → v858588 L τ (fun i : Fin r => x (2 * i + 1)) ≤ v858588 L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → w383403 r x → ∃ n, v010796 r x m n (W (encode E + r + m))

structure v359570 (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] v359570.field

section
variable {P : Type} [v074912 P] (V : P → Type)

structure w851393 (φ : ∀ π (τ : v359570 (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : v359570 (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  w780666 : w537421 ((w289150.v929462 P).v952775 V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def w577411 (I : P → Type) (φ : ∀ π (τ : v359570 (V π)), I π → τ.k) : Prop :=
  w133511 I ∧ w851393 (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def v174850 (f : ∀ π, v359570 (V π) → ℝ) : Prop := ∃ I J S T, w577411 V I S ∧ w577411 V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def w540363 (f : ∀ π, v359570 (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, w733139 n ∧ w577411 V I S ∧ w577411 V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def v820467 {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def w551632 {P : Type} [v074912 P] (J : P → Type) (p : ∀ (P' : Type) [v074912 P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [v074912 P'] (ρ : P' → P), w733139 ρ → ∀ j, p P' ρ j

structure w983855 : Prop where
  pull {P P' : Type} [v074912 P] [v074912 P'] {V : P → Type} {φ} {ρ : P' → P} : w851393 V φ → w733139 ρ →
    w851393 (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [v074912 P] {V : P → Type} (a : ∀ π, V π) : w851393 V fun π τ => τ.φ (a π)
  nat {P : Type} [v074912 P] {V : P → Type} {n : P → ℕ} : w733139 n → w851393 V fun π _ => n π
  zero {P : Type} [v074912 P] {V : P → Type} : w851393 V fun _ _ => 0
  one {P : Type} [v074912 P] {V : P → Type} : w851393 V fun _ _ => 1
  add {P : Type} [v074912 P] {V : P → Type} {f g} : w851393 V f → w851393 V g → w851393 V fun π τ => f π τ + g π τ
  sub {P : Type} [v074912 P] {V : P → Type} {f g} : w851393 V f → w851393 V g → w851393 V fun π τ => f π τ - g π τ
  mul {P : Type} [v074912 P] {V : P → Type} {f g} : w851393 V f → w851393 V g → w851393 V fun π τ => f π τ * g π τ
  div {P : Type} [v074912 P] {V : P → Type} {f g} : w851393 V f → w851393 V g → w851393 V fun π τ => f π τ / g π τ
  pow {P : Type} [v074912 P] {V : P → Type} {f} {n : P → ℕ} : w851393 V f → w733139 n → w851393 V fun π τ => f π τ ^ n π
  cases {P : Type} [v074912 P] {V : P → Type} {f : ∀ π (τ : v359570 (V π)), τ.k} (p : P → Prop) :
    (w851393 (fun π : {π // p π} => V π.1) fun π => f π.1) → (w851393 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → w851393 V f
  elim {P : Type} [v074912 P] {V I J : P → Type} {f : ∀ π (τ : v359570 (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (w551632 I fun _ _ ρ i => w851393 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (w551632 J fun _ _ ρ i => w851393 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → w851393 V fun π τ => f π τ (j π)
  ite {P : Type} [v074912 P] {V I : P → Type} {S f g} : w577411 V I S → w851393 V f → w851393 V g →
    w851393 V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [v074912 P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : w577411 V I S → w851393 V fun π τ => ∏ i, S π τ i
  det {P : Type} [v074912 P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : v359570 (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    w733139 n → (w551632 (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      w851393 (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → w851393 V fun π τ => (M π τ).det

structure w080159 : Prop where
  pull {P P' : Type} [v074912 P] [v074912 P'] {V : P → Type} {f} {ρ : P' → P} : v174850 V f → w733139 ρ →
    v174850 (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [v074912 P] {V : P → Type} {f} : w851393 V f → v174850 V fun π τ => τ.v (f π τ)
  zero {P : Type} [v074912 P] {V : P → Type} : v174850 V fun _ _ => 0
  one {P : Type} [v074912 P] {V : P → Type} : v174850 V fun _ _ => 1
  mul {P : Type} [v074912 P] {V : P → Type} {f g} : v174850 V f → v174850 V g → v174850 V fun π τ => f π τ * g π τ
  inv {P : Type} [v074912 P] {V : P → Type} {f} : v174850 V f → v174850 V fun π τ => (f π τ)⁻¹
  pow {P : Type} [v074912 P] {V : P → Type} {f} {n : P → ℕ} : v174850 V f → w733139 n → v174850 V fun π τ => f π τ ^ n π
  max {P : Type} [v074912 P] {V : P → Type} {f g} : v174850 V f → v174850 V g → v174850 V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [v074912 P] {V I J : P → Type} {f : ∀ π, v359570 (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (w551632 I fun _ _ ρ i => v174850 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (w551632 J fun _ _ ρ i => v174850 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → v174850 V fun π τ => f π τ (j π)
  many {P : Type} [v074912 P] {V I : P → Type} {f : ∀ π, v359570 (V π) → I π → ℝ} : w133511 I →
    (w551632 I fun _ _ ρ i => v174850 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (v174850 V fun π τ => ⨆ i, f π τ i) ∧
      (v174850 V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), v174850 V fun π τ => ∏ i ∈ s π, f π τ i

structure w690320 : Prop where
  pull {P P' : Type} [v074912 P] [v074912 P'] {V : P → Type} {f} {ρ : P' → P} : w540363 V f → w733139 ρ →
    w540363 (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [v074912 P] {V : P → Type} {f} : v174850 V f → w540363 V fun π τ => Real.log (f π τ)
  zero {P : Type} [v074912 P] {V : P → Type} : w540363 V fun _ _ => 0
  add {P : Type} [v074912 P] {V : P → Type} {f g} : w540363 V f → w540363 V g → w540363 V fun π τ => f π τ + g π τ
  sub {P : Type} [v074912 P] {V : P → Type} {f g} : w540363 V f → w540363 V g → w540363 V fun π τ => f π τ - g π τ
  neg {P : Type} [v074912 P] {V : P → Type} {f} : w540363 V f → w540363 V fun π τ => -f π τ
  smul {P : Type} [v074912 P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : w540363 V f → w733139 c → w733139 n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → w540363 V fun π τ => c π * f π τ
  max {P : Type} [v074912 P] {V : P → Type} {f g} : w540363 V f → w540363 V g → w540363 V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [v074912 P] {V : P → Type} {f g} : w540363 V f → w540363 V g → w540363 V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [v074912 P] {V I : P → Type} {f : ∀ π, v359570 (V π) → I π → ℝ} : w133511 I →
    (w551632 I fun _ _ ρ i => w540363 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → w540363 V fun π τ => ⨅ i, f π τ i

def w085379 : Prop := v483322 → w064238 → w634652
def w141053 : Prop := w325526 → w900823 → w634652 → w433460
def w369094 : Prop := w325526 → w900823 → w634652 → w766708
def w769395 : Prop := v304901
def w808117 : Prop := v483322 → v794786 → w304857
def w672558 : Prop := v483322 → w799279 → v084879 → w634652 → w992787 → w433460 → w304857 → w709063
def w158273 : Prop := v483322 → w799279 → w064238 → v794786 → v587365 → w634652 → w766708 → v304901 → w304857 →
  w709063 → v046268
def w850319 : Prop := w081967 → w285275 → w983855
def w380478 : Prop := w983855 → w080159
def w495903 : Prop := w983855 → w080159 → w690320

end w439130.w618655
