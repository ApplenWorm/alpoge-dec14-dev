import P.M60383

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)

structure v501792 (A : v166225) (n : ℕ) where
  c₀ : ℝ
  w727006 : v602443 A c₀
  W : Finset A.w682678
  pmin : ℕ
  w794754 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P.1 : ℕ) ∧ Real.log (P.1 : ℕ) ≤ w794754
  lam : ℝ≥0
  κ : ℝ
  w963999 : 0 ≤ κ
  ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.A₀.res P) n
  ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.A₀.res P) n
  cont : ∀ P ∈ W, w565755 (ζ P.1) (ξ P.1) κ lam
  w392597 : ℕ
  w806956 : ℝ
  η : ℝ
  one_le : 1 ≤ w392597
  w890138 : 0 < η

def v489398 {R 𝒜 σ : Type} [CommRing R] [Fintype 𝒜] (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) : R :=
  ∑ l, w α l * (v l : R)
def w446596 {𝒜 𝒜' : Type} (φ : (𝒜' → ℤ) → 𝒜 → ℤ) : Prop :=
  (∀ v v', φ (v + v') = φ v + φ v') ∧ Function.Surjective φ
def w673423 {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜'] (φ : (𝒜' → ℤ) → 𝒜 → ℤ)
    (w : σ → 𝒜 → R)
    (w' : σ → 𝒜' → R) : Prop := w446596 φ ∧ ∀ α v, v489398 w' α v = v489398 w α (φ v)
def w025540 {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → R)
    (w : σ → 𝒜 → R) :
    σ → 𝒜 → R := fun α l => w α l + ∑ β, if top β = α then c β * w (bot β) l else 0
abbrev w648824 (A : v166225) (n : ℕ) (P : A.w682678) (𝒜 : Type) : Type := 𝒜 → w131897 → ZMod ((P.1 : ℕ) ^ n)
def w999350 {A : v166225} {𝒜 σ : Type} (P : A.w682678) (w : σ → 𝒜 → A.v129527) : Prop :=
  w012146 (Matrix.of fun α l => P.2 (w α l))

namespace v501792
variable {A : v166225} {n : ℕ} (S : v501792 A n)
def card : ℝ := S.W.card / A.dim
def w135607 (y : A.M.F) : Prop := A.v011500 S.w392597 S.w806956 y
def w894435 : ℝ := 2 * S.c₀ * (S.w392597 : ℝ) ^ 2
def w456622 : ℝ := 12 * (S.w806956 + S.w894435) / S.η
def v159054 : ℝ := √(8 * S.w392597 * S.η)
def w176568 (p : ℝ) : ℝ := 4 * (S.lam * n) * √(Real.binEntropy p + p * (n * S.w794754))
def w953472 (m : ℝ) (q : A.w682678 → Prop) : Prop :=
  ∃ B : Finset A.w682678, (B.card : ℝ) ≤ m * A.dim ∧ ∀ P ∈ S.W, P ∉ B → q P

variable {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
def v749107 (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (P : A.w682678) (E : w648824 A n P 𝒜) : (A.v163401 P).M.F :=
  S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
def w889322 (Z : 𝒜 → v936915) (p : ℝ) : Prop := ∀ P ∈ S.W, ∃ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) Z E p
def w557519 (P : A.w682678) (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p : ℝ) : Prop :=
  w999350 P w ∧ ∀ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) Z E p →
      dist (A.w420401 P y) (S.v749107 w a P E) ≤ e
def w710721 (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.w953472 m fun P => S.w557519 P Z w a y e p
def v735472 (I : Finset v642603) (y : A.M.F) (δ e m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ (Γ : Type) (E : w131897 → Γ) (x : (A.v163401 P).M.F), Indep E (w080701.w886509 I) ∧
    (∀ h : w354531, w205776 h E = E → h • x = x) ∧ (∀ g : w354531, Indep (w205776 g E) E → dist x (g • x) ≤ δ) ∧
        dist (A.w420401 P y) x ≤ e
def w836350 (F : 𝒜 → v936915) (y : A.M.F) (e p m : ℝ) : Prop :=
  S.w953472 m fun P => ∀ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) F E p →
    ∃ x : (A.v163401 P).M.F, (∀ h : w354531, (∀ α, w205776 h (E α) = E α) → h • x = x) ∧ dist (A.w420401 P y) x ≤ e
def v810589 (I : Finset v642603) (F : 𝒜 → v936915) (g : w354531) (p m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ E : w648824 A n P 𝒜, w395727 ((P.1 : ℕ) ^ n) F E p ∧
      Indep (fun ω α => w205776 g (E α) ω) (w080701.w886509 I)
structure v494048 (I : Finset v642603) (Φ : A.M.F → ℝ) {j : ℕ} (h : Fin j → w354531) (a₀ a₁ a' μ : ℝ) :
    Prop where
  box : ∀ y z : A.M.F, S.w135607 y → S.w135607 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : w354531) (y : A.M.F), E.v234420.w846758 I g → S.w135607 y → Φ y - a' * w225675 y.w219048 ≤ Φ (g • y)
  le : ∀ (y : A.M.F) (ε : ℝ), S.w135607 y → 0 ≤ ε → (∀ l, dist y (h l • y) ≤ ε) → Φ y ≤
      a₀ * w225675 y.w219048 + a₁ * ε
end v501792

variable {A : v166225} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
def w915440 (S : v501792 A n) (a b : σ × Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x * v376252 σ n S.κ x y * b y
def w113447 (S : v501792 A n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(w915440 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

end w439130.w906888.w682013
