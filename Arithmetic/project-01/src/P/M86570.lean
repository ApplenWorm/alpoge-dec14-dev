import P.M84806
import P.M71792
import P.M76127

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 NumberField Height Module CategoryTheory AlgebraicGeometry w544855 IsDedekindDomain

abbrev w895700 (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, w544855 g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : w544855 g k Γ), p X

def w397907 : Prop := w895700 fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = w168773 X.Ω X.lattice (16 ^ 2) ∧ w100347 f Λ ∧
    (∀ a, w443008 X.Ω a ∈ Λ ↔ a ∈ X.v610481) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (w443008 X.Ω a)

def w024326 : Prop := w895700 fun X => ∀ σ a, ∃ a', X.w581457 σ a a'

def w436331 : Prop := w895700 fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.w581457 σ a a' → b - a ∈ X.v610481 → (X.w581457 σ b b' ↔ b' - a' ∈ X.v610481)) ∧
    (∀ a a' : w811617 (Fin g), X.action σ a = a' → X.w581457 σ (v382633 a) (v382633 a')) ∧ ∀ a a', X.w581457 σ a a' → X.w581457 σ⁻¹ a' a

def w851218 : Prop := w895700 fun X => ∀ σ a a' b b', X.w581457 σ a a' → X.w581457 σ b b' → X.w581457 σ (a - b) (a' - b')

def w956239 : Prop := w895700 fun {g k Γ} X => ∀ N ≠ 0, Even N → X.w731894 N (w871485 N X.Ω) ∧
  (∀ a, ∃ b, w871485 N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * w933826 g k N).factorial ∧
      ∀ a, X.w847327 a → ∃ y, v760179 i y (w871485 N X.Ω · a)

def w221754 : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', v760179 i y v → v760179 i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def v687229 : Prop := w895700 fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.w731894 r F → X.w731894 s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.w847327 a →
      ∃ x y, v760179 i x (F · a) ∧ v760179 i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def w379968 : Prop := w895700 fun {g _ Γ} X => ∀ a (η : ℝ), X.w847327 a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.w731894 r F → (∀ x, ∃ l, F l x ≠ 0) →
    w502703 F a (r ^ 2 * η) → X.w914227 a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.v610481 →
      X.w847327 a' ∧ (X.w914227 a η → X.w914227 a' (ν ^ 2 * η))

def w656138 : Prop := w895700 fun {_ _ Γ} X => ∀ g' k' (Y : w544855 g' k' Γ) (φ : Hom Y X) b, φ.v917309 →
  (X.w847327 (φ.real b) ↔ Y.w847327 b) ∧ (Γ.index ≠ 0 → Y.w847327 b → ∀ η, X.w914227 (φ.real b) η ↔ Y.w914227 b η)

def w532961 : Prop := w895700 fun {g _ Γ} X => ∃ (W : w544855 (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.v917309 ∧ ∀ a, χ.real (ψ.real a) = a

def w581091 : Prop := w895700 fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.w847327 a →
  ¬ X.w141148 r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.w826904 p (w486558 t).factorial ∧
    (∀ x, v382633 (p x) = q (v382633 x)) ∧ ∃ x, (w486558 t).factorial • a - q x ∈ X.v610481

def w840618 : Prop := w895700 fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.w826904 p c → (∀ x, v382633 (p x) = q (v382633 x)) →
    ∃ g' < g, ∃ (Y : w544855 g' (k * k * c) Γ) (φ : Hom Y X), φ.v917309 ∧ ∀ x, ∃ b, φ.real b = q x

abbrev w564828 (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, w313156.w719683 t (e t) (C t)

def w045056 : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → w529675 (Fin g) N → L) (η : ℝ), w564828 e C → g ≠ 0 → 2 * w493923 g ≤ N →
  4 ∣ N → w421579 Ω → finrank ℚ L ≤ d → (∀ j, v760179 i (y j) (v779970 N Ω (j • a))) → w164741 y η →
  w304857 N (w632187 e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ w145952 e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def w165404 : Prop := w895700 fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.w141148 r a → w304857 N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.w847327 a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (w871485 N X.Ω · (j • a)) = κ • (w871485 N X.Ω · (j • a))) →
      X.w746031 σ (w871485 N X.Ω)

def w546031 {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def w138543 : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : w340002 →+* ℂ)
  (ι : w340002 →+* PadicAlgCl p) (y : w529675 (Fin g) 8 → w340002) (σ : RingAut ℂ) (γ : RingAut w340002) (a a' : w811617 (Fin g)) (n : ℕ) (κ : ℂ),
  w421579 Ω → p ≠ 2 → v760179 e y (w071700 8 Ω) → w546031 ι y → (∀ z, σ (e z) = e (γ z)) → w963085 ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ w829584 _ → σ ∘ (w871485 4 Ω · (v382633 a)) = κ • (w871485 4 Ω · (v382633 a')) → a - a' ∈ w829584 _

def w965117 : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → w546031 f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* w340002)
    (ι : w340002 →+* PadicAlgCl p) (γ : RingAut w340002), p ∉ S → w963085 ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def w064460 : Prop := ∀ e C, w564828 e C → w895700 fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.w847327 a → X.w914227 a η → X.w141148 (w899227 e C d t) a →
    X.w623600 (w189785 e C d t) (w189785 e C d t * η)

def w955403 : Prop := ∀ e C, w564828 e C → ∀ G Γ (X : w544855 G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.w847327 a → X.w914227 a η → X.v728938 a (w527032 e C G d) η

def v520048 {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (w811617 (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (v382633 '' U), ∀ w, w443008 Ω w = Complex.I • w443008 Ω v → w ∈ Submodule.span ℝ (v382633 '' U)

def w695760 : Prop := w895700 fun {g _ _} X => ∀ (U : Submodule ℚ (w811617 (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  v520048 X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, w463289 X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (v382633 '' U), ν • x - v ∈ X.v610481 → F x = 0

def w281528 {g k Γ} (X : w544855 g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, w463289 X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def v234420 : Prop := w895700 fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  w281528 X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.v610481 ∧ ∀ g' k' (Y : w544855 g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.v610481 → ∀ S, Y.w751840 S → X.w751840 S

def w333016 : Prop := w895700 fun {g _ Γ} X => ∀ G (W : w544855 G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : w544855 g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.v917309 → (∀ x, χ.real (ψ.real x) = x) → φ.v917309 →
  ν ≠ 0 → w281528 X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.v610481 →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.v610481, ∃ l, N *ᵥ w443008 X.Ω x = w443008 Y.Ω (w502884 l)) ∧
        ∀ l, ∃ x ∈ X.v610481, Q *ᵥ w443008 Y.Ω (w502884 l) = w443008 X.Ω x

abbrev w597169 (p : ∀ {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {m : ℕ}, w874488 A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))) → Prop) : Prop :=
  ∀ (K : w870640) [NumberField K] (A : w589644 K) (e : w340002 →+* ℂ) m (c : w874488 A.X (Fin m)) U (t : Fin (dim A) → _) u,
    w236420 (U := U) t u → p (e := e) c u

def w860681 : Prop := w597169 fun c u => ∃ k, Nonempty (w890608 c u k)

def w895648 : Prop := w597169 fun c u => ∀ k (Z : w890608 c u k), ∃ X, Z.w408901 X

def w166705 : Prop := w597169 fun c u => ∀ k (Z : w890608 c u k) X, Z.w408901 X →
  X.w731894 2 Z.v586606 ∧ (∀ a, ∃ i, Z.v586606 i a ≠ 0) ∧ ∀ σ a a', X.w581457 σ a a' ↔ Z.w492574 σ.1 a a'

def w044291 : Prop := w597169 fun {K _ A e m} c u => ∀ k (Z : w890608 c u k) X (P : w300491 A (RingHom.id K)),
  Z.w408901 X → ∃ a, X.w847327 a ∧ ∀ j : ℤ, Z.w992691 (j • P) (j • a) ∧ (j • a ∈ X.v610481 ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.w375031 (j • P).v207258 y → c.w375031 (-(j • P)).v207258 y' → ∃ w,
      v760179 (e.comp (algebraMap K w340002)) w (Z.v586606 · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def w978900 : Prop := w597169 fun {K _ A _ _} c u => ∀ k (Z : w890608 c u k) X (α : Type)
  (P : α → w300491 A (RingHom.id K)) (a : α → _), Z.w408901 X → (∀ j, Z.w992691 (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).v207258 ⁻¹ᵁ O) → w281528 X (.range a)

def w110572 : Prop := w597169 fun {_ _ A _ _} c u => ∀ k (Z : w890608 c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.w408901 X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def w853085 : Prop := w597169 fun {K _ A _ _} c u => ∀ k (Z : w890608 c u k) X S (w : w793557 K), Z.w408901 X →
  X.w751840 S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → w966096 A w

def w991502 : Prop := ∀ g (Ω : w630365.w137641 g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  v760179 i y (w071700 8 Ω.1) → w630365.w202907 Ω (128 * finrank ℚ L) (128 * logHeight y)

def w011453 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → w529675 (Fin g) N → L), w421579 Ω → N ≠ 0 → 4 ∣ N → (∀ j, v760179 i (y j) (v779970 N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open w630365 in
def w451509 : Prop := ∀ e C, w564828 e C → w382763 (w011735 e C) ∧ w893907 (w011735 e C) ∧
  w577163 (w011735 e C) ∧
    ∀ c, w630365.v849713 c → w636816 fun g d => w011735 e C g d * (c (g, d, 1) + 1)

def w991617 : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (w011735 e C)) ∧
  ∀ G, v556251.w767388 G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, w011735 e C g d ≤ v556251.w126701^[3] G (g + d)

open w630365 in
def v674743 : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (w382763 c → w382763 c') ∧
  (w893907 c → w893907 c') ∧ (w577163 c → w577163 c') ∧
    (w636816 c → w636816 c')

def v918386 : Prop := w630365.w194368 ∧ w451509 ∧ w991617 ∧ v674743

end w595962.v240081
