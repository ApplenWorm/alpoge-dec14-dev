import P.M60787
import P.M87680

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554 Polynomial

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

def v468383 (w : Valuation F Γ) : Prop := ∀ c c' : K, w (ι c) ≤ w (ι c') ↔ ‖c‖ ≤ ‖c'‖
def v878938 (t : F) : Set (Valuation F Γ) :=
  {w | v468383 K w ∧ ∀ P : K[X], w (aeval t P) = P.support.sup fun n => w (ι (P.coeff n))}
def w176095 (t : F) (k : ℕ) : Set F := {g | ∀ u, w877358 K u → u g ≤ max 1 (u t) ^ k}
def Le (t g : F) (r : ℝ) : Prop := ∀ w ∈ v878938 K t, ∀ c : K, r ≤ ‖c‖ → w g ≤ w (ι c)
def v574918 (t g : F) (r : ℝ) : Prop := ∃ r' < r, Le K t g r'
def v836415 (q : ℝ) : ℝ := (2 : ℝ) ^ (-q)

variable {K}
def w386538 (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (w982453 : (F → F) → Set F), base.Finite → (∀ δ, (w982453 δ).Finite) →
    ∃ C : Complex 2 K F D base w982453, Nonempty (Core C) ∧ (∀ x, w559789.w505239 (C.S x) ∅ ∧ v468383 K (C.S x).w579066) ∧
      (∀ g ∈ base, ∀ h ∈ base, ∀ w ∈ v878938 K (g / h), ∃ x, (C.S x).w579066.IsEquiv w) ∧
      ∀ e e', C.Edge e e' → ∀ g ∈ w982453 ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
        (C.S e.1).w e.2 (g - ι c) < 1 → (C.S e'.1).w e'.2 (g - ι c) < 1

structure Frame (D : Derivation K F F) (t : F) where
  V : Type
  finite : Finite V
  root : V
  S : V → v895175 2 K F D
  w290733 : ∀ x, (S x).w579066 ∈ v878938 K t
  w069986 : ∀ w ∈ v878938 K t, ∃ x, (S x).w579066.IsEquiv w
  w928708 : ∀ x, w559789.w505239 (S x) ∅
  Adj : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Adj ⟨y, d⟩ ⟨z, d'⟩) root x

variable {D : Derivation K F F} {t : F}
def Frame.w767388 (Φ : Frame D t) (k : ℕ) (y : Φ.V → F) : Prop :=
  (∀ x d, (Φ.S x).w d (y x) ≤ max 1 ((Φ.S x).w d t) ^ k) ∧
  ∀ e e', Φ.Adj e e' → ∀ m ∈ ({1, t} : Set F), (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t) →
    (Φ.S e'.1).w e'.2 m = max 1 ((Φ.S e'.1).w e'.2 t) ∧ ∃ c : K,
      (Φ.S e.1).w e.2 (y e.1 / m ^ k - ι c) < 1 ∧ (Φ.S e'.1).w e'.2 (y e'.1 / m ^ k - ι c) < 1
def Frame.w077896 (Φ : Frame D t) (G : Set (ℕ × F)) : Prop :=
  ∀ s ∈ G, s.2 ∈ w176095 K t s.1 → Le K t s.2 1 → Φ.w767388 s.1 fun _ => s.2

variable (K t)
structure Spec : Prop where
  val : ∀ k g r u (b c : K), g ∈ w176095 K t k → 0 ≤ r → Le K t g r → w877358 K u → u (t - ι b) < 1 → ‖b‖ ≤ 1 →
    u (g - ι c) < 1 → ‖c‖ ≤ r
  w795022 : ∀ k g, g ∈ w176095 K t k → ¬ v574918 K t g 1 → ∃ (u : Valuation F Γ) (b c : K), w877358 K u ∧ u (t - ι b) < 1 ∧
    ‖b‖ ≤ 1 ∧ u (g - ι c) < 1 ∧ 1 ≤ ‖c‖
  opt : ∀ k n (f : Fin n → F) g, g ∈ w176095 K t k → (∀ i, f i ∈ w176095 K t k ∧ Le K t (f i) 1) →
    (∀ c : Fin n → K, v574918 K t (∑ i, ι (c i) * f i) 1 → ∀ i, ‖c i‖ < 1) →
    ∃ c : Fin n → K, ∀ (π : K) (c' : Fin n → K),
      v574918 K t ((g - ∑ i, ι (c i) * f i) / ι π - ∑ i, ι (c' i) * f i) 1 → ∀ i, ‖c' i‖ < 1

variable {K} (D) (a : Fin 4 → F) (la : K)
def w233073 : F := a 2 - 1
def w776876 : F := a 0 - a 1
def w837989 (i j : Fin 4) : F := v132842 D a j i / ι la
def w221971 : F := a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4
structure v232698 : Prop where
  flow : v078632 D
  w482450 : w030724 K F
  w333840 : w376741.w897359 D a
  w782589 : w376741.w103961 K a
  one : a 3 = 1
  ne : la ≠ 0
  le : ∀ i j, Le K (a 1) (a i) 1 ∧ Le K (a 1) (w837989 D a la i j) 1
  speed : v574918 K (a 1) (w837989 D a la 0 2 - a 0 * a 2) 1
def v501792 : Prop := ∀ (G : Set (ℕ × F)) (μ : ℝ) (κ π : K) (w253539 w223984 : F), G.Finite → v836415 (1 / 4) ≤ μ → μ ≤ 1 →
  Le K (a 1) (w233073 a) μ → Le K (a 1) (w776876 a) μ → ‖2 * κ‖ * μ ^ 2 < ‖π‖ → w253539 ∈ w176095 K (a 1) 3 → w223984 ∈ w176095 K (a 1) 3 →
  Le K (a 1) (ι κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) ‖π‖ →
  ∃ Φ : Frame D (a 1), Φ.w077896 G ∧ ∃ y y', Φ.w767388 3 y ∧ Φ.w767388 3 y' ∧ ∀ x, (Φ.S x).w579066
    ((ι κ * w221971 a ^ 2 * w837989 D a la 0 2 / 2 - a 1 ^ 7 * w253539 - w223984) / ι π - a 1 ^ 7 * y x - y' x) < 1
def w131981 : Prop := v232698 D a la ∧ Spec K (a 1) ∧ v501792 D a la

variable (K)
def w788159 (v : K) : Prop :=
  v574918 K (a 1) (w233073 a - ι v * (1 + a 1)) ‖v‖ ∧ v574918 K (a 1) (w776876 a - ι v * (1 + a 1)) ‖v‖
def w597018 : Prop := ∃ v : K, ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧ w788159 K a v
def v810778 : Prop := v574918 K (a 1) (w233073 a) 1 ∧ v574918 K (a 1) (w776876 a) 1
def w518530 : Prop := ∃ (u : Valuation F Γ) (c : K), w877358 K u ∧ u (a 0) < 1 ∧ u (a 1 - ι c) < 1 ∧ v836415 (1 / 4) ≤ ‖c‖ ∧ ‖c‖ ≤ 1
def w262278 : Prop := Le K (a 1) (w233073 a) (v836415 (1 / 4)) ∧ Le K (a 1) (w776876 a) (v836415 (1 / 4))
def w836705 : Prop := ∃ (α v₁ v₂ ρ : K) (s : F), α ^ 4 = 2 ∧ ‖α‖ < ‖v₁‖ ∧ ‖v₁‖ < 1 ∧ ‖v₁ - v₂‖ ≤ ‖ρ‖ ∧
  ρ ^ 2 = α * v₁ * (1 + v₂) ∧ w233073 a = ι v₁ * a 1 + ι v₂ + ι ρ * s ∧ v574918 K (a 1) (s ^ 2 - a 1) 1 ∧
  Le K (a 1) (w776876 a - w233073 a) ‖ρ‖
def w483981 (t x y z : F) (r : ℝ) : Prop := ∃ k c : K, ‖k - 1‖ < 1 ∧ ‖c ^ 4 - 2‖ < 1 / 2 ∧
  Le K t (x ^ 2 + ι k * y ^ 2 - ι c * z) r
def w623087 (r : ℝ) : Prop := w483981 K (a 1) (a 0) (a 1) (a 2) r ∧ w483981 K (a 1) (a 2) 1 (a 0 * a 1) r
variable {K}
def w728443 : Prop := (∃ v : K, ‖v ^ 8 - 2‖ < 1 / 2 ∧ w788159 K a v) ∧ (∃ s, v574918 K (a 1) (s ^ 2 - a 1) 1) ∧
  (∃ k k' : K, Le K (a 1) (a 2 ^ 8 - ι k * a 1 ^ 8 - ι k') (v836415 (7 / 4))) ∧
  ∃ k : K, Le K (a 1) (w837989 D a la 0 2 - ι k * a 0 * a 2) (v836415 (3 / 2))

def w619517 {R : Type} [Field R] (u : Fin 4 → R) : Prop := ∃ (σ : Equiv.Perm (Fin 4)) (α A B C E : R), α ^ 4 = 2 ∧
  A ^ 8 = u (σ 0) ∧ B ^ 8 = u (σ 1) ∧ C ^ 8 = -u (σ 2) ∧ E ^ 8 = -u (σ 3) ∧
  A ^ 2 + B ^ 2 = α * C * E ∧ C ^ 2 + E ^ 2 = α * A * B
def w982453 {R : Type} [Field R] (a : Fin 4 → R) : Fin 4 → R := ![a 0 ^ 8, -a 1 ^ 8, -a 2 ^ 8, a 3 ^ 8]

end w439130.w208215
