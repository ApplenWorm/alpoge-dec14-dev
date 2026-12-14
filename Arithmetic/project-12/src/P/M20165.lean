import P.M67850

noncomputable section
namespace w439130.w057554
open Classical w439130.w469703 Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def w877358 (u : Valuation F Γ) : Prop := (∀ g, w553964 (u g) = 0) ∧ ∀ c : K, w875373 (u (algebraMap K F c)) = 0

variable {K}
structure v078632 (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, w877358 K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, w877358 K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def w494574 (p : ℕ) (K : Type) [Field K] [Algebra K F] (w982453 : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ w982453, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def v949032 (S : v895175 p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.w579066 (w875373 (S.w d g) * algebraMap K F c) ≤ S.w579066 (D g / g) ∧
  ∀ κ : K, S.w579066 (D g / g - algebraMap K F κ) < S.w579066 (algebraMap K F κ) →
    S.w579066 (w875373 (S.w d g) * algebraMap K F c) = S.w579066 (algebraMap K F κ)

structure Core {base : Set F} {w982453 : (F → F) → Set F} (C : Complex p K F D base w982453) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  w694462 : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ v949032 (C.S e.1) e.2 ∧ ∃ b, e.2 = w694462 e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, w877358 K u → (∃ g ∈ base, w875373 (u g) ≠ 0) →
    ∃ x d, w494574 p K (w982453 ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure w624042 (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def w396384 : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def w231743 (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def w668408 (c a ρ : K) : Prop := (w231743 c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure v930451 (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, w875373 (v a ρ g) = 0
  norm : ∀ a ρ (t : K), w553964 (v a ρ (ι t)) = Real.log ‖t‖
  w290733 : ∀ a ρ, w668408 c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  w118672 : ∀ a ρ b σ, w668408 c a ρ → w668408 c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, w231743 c a → w877358 K (u a) ∧ w875373 (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, w668408 c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, w231743 c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, w668408 c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  w994276 : ∀ a ρ, w668408 c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure w289150 (D : Derivation K F F) (z : F) (c : K) extends v930451 D z c where
  δ : K → F → F
  ap : ∀ a ρ, w668408 c a ρ → v090508 p (v a ρ) (δ a)
  w220534 : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, w668408 c a ρ → w668408 c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  w012600 : ∀ a b g, w231743 c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, w231743 c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def w289150.Germ {D : Derivation K F F} {z : F} {c : K} (H : w289150 l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, w668408 c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      w553964 (H.v 0 ρ g) = w553964 (w g) + w875373 (w g) * Real.log ‖if b then ρ else c / ρ‖

def w289150.w783729 {D : Derivation K F F} {z : F} {c : K} (H : w289150 l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, w668408 c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure v420879 (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → v895175 p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, w289150 l D (z i) (c i)
  w156992 : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective w156992
  w069986 : ∀ i b, (b = false → c i ≠ 0) → ∃ e, w156992 e = (i, b)
  germ : ∀ e, (H (w156992 e).1).Germ (w156992 e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (w156992 e).1).δ 0
  w748480 : ∀ i, (H i).w783729
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (w156992 ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (w156992 ⟨y, d⟩).1 = (w156992 ⟨y', d'⟩).1) root x
  w312980 : ∀ g : F, {i | ∃ a, w231743 (c i) a ∧ w875373 ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, w877358 K u → (∃ g, w875373 (u g) ≠ 0) → ∃ i a, w231743 (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure v961944 (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def v807956 (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure v930451.w077896 {D : Derivation K F F} {z : F} {c : K} (H : v930451 D z c) (η : F) : Prop where
  small : ∀ a ρ, w668408 c a ρ → H.v a ρ η < 1
  value : ∀ a, w231743 c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), w231743 c a → w877358 K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def w440473 (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ v807956 z c η ∧ aeval z P / (g * aeval z Q) ∈ v807956 z c η
def w733139 (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end w439130.w057554
