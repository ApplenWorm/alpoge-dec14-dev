import P.M36523

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def w569121 (D : Derivation K F F) (b : Fin 4 → F) (w450000 : K) (i j : Fin 4) : F :=
  v132842 D b j i / (b i * b j * algebraMap K F w450000)

def w800291 (D : Derivation K F F) (b : Fin 4 → F) (w450000 c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (w569121 D b w450000 i j - algebraMap K F c) < 1

def w306248 {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def w956795.w725458 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => w376741.w982453 D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → v078632 D → w030724 K F → w376741.w897359 D a → w376741.w103961 K a →
  w376741.v929462 D a ⊆ B → Core C → (∀ x, v468383 K (C.S x).w579066) → w376741.v667774 → w376741.Choice → w376741.v108580 →
  (∀ x, w376741.Flat (C.S x) (w376741.w002935 (algebraMap K F ζ) i a) X ∧
    w376741.w783729 (C.S x) (w376741.w002935 (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).w579066 2 * L ^ 2 ≤ X) →
  w518530 K fun j => w376741.w002935 (algebraMap K F ζ) i a j / w376741.w002935 (algebraMap K F ζ) i a 3

def w956795.v743419 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def w956795.w426302 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (w450000 c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → w306248 C → (∀ x, v468383 K (C.S x).w579066) →
  (∀ δ i j, w569121 D b w450000 i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  w800291 D b w450000 c ((C.S e.1).w e.2) → w800291 D b w450000 c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def w956795.w251522 : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (w450000 : K) (w456816 w554041 : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → w306248 C → (∀ x, v468383 K (C.S x).w579066) →
  (∀ δ i j, la D a i j / algebraMap K F w450000 ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖w456816 i‖ ≤ 1) → (∀ i, ‖w554041 i‖ ≤ 1) → w456816 3 = 0 → w554041 3 = 0 → w456816 0 = w456816 1 + w456816 2 → w554041 0 = w554041 1 + w554041 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    n746359 ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  w003916 D a w450000 w456816 ((C.S e.1).w e.2) → w003916 D a w450000 w554041 ((C.S e'.1).w e'.2) → ∀ i, ‖w456816 i - w554041 i‖ < 1

end w439130.w208215
