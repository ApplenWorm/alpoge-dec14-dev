import Mathlib
import P.M77948
import P.M44476
import P.M83901
import P.M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.S

noncomputable section

def w059037 {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def w415667 {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => w059037 (u i) (v i)

def w773585 {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => w059037 p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - w733392.a l * s * δ l) - (δ s + 2 * w733392.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + w733392.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * w733392.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + w733392.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + w733392.a l * r ^ 2) * δ l) / s]

def w634516 {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def w039532 (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (w634516 (C := C) t l s r))

def v602423 (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def v090231 (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((w039532 C t l s r).restrictScalars C).comap (v602423 C K ι)

def w320233 {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def w330925 {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (w320233 t s r).mulVec q

def w086096 {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def w938367 {F : Type} [Field F] (e0 e1 e2 : F) : F := w086096 e0 e1 * (e2 - e0)

def w475209 {F : Type} [Field F] (P e0 e1 e2 : F) : F := w086096 e0 e1 * P - (2 * w938367 e0 e1 e2 - 1) / 3

def w560522 {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def w246811 {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (w878712 : Set (Derivation C K K)) : Prop where
  w246104 : ∀ i, s i ≠ 0
  w942329 : ∀ i, l i ≠ 0
  w546127 : ∀ i, l i ≠ 1
  w885832 : ∀ i, Transcendental C (t i)
  w795553 : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  w228561 : ∀ D ∈ w878712, ∀ i, D (t i) = w733392.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * w733392.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + w733392.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ w878712, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ w878712, D f = 0) → ∃ c : C, algebraMap C K c = f

def w725559 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), v857391 C (A ∪ B) ≤ v857391 C A + v857391 C B

def w268760 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → v857391 C (A ∪ B) = v857391 C B

def w778508 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    v857391 C (A ∪ B) = v857391 C B + v857391 (IntermediateField.adjoin C B) A

def w320044 : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), v857391 C' A ≤ v857391 C A

def w385055 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, v857391 C (x '' S) = v857391 C (y '' S)

def w533290 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((w455328 q : ℕ) : ℕ∞) = v857391 ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def w175782 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def w906197 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def w077745 : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ v857391 K (Set.univ : Set F)

def w356632 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def w106478 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def w537287 : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def w814773 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def w343367 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        w086096 e0 e1 ≠ 0 ∧ w938367 e0 e1 e2 ≠ 0 ∧ w938367 e0 e1 e2 ≠ 1 ∧
        D t = w733392.a (w938367 e0 e1 e2) * w086096 e0 e1 * D (w938367 e0 e1 e2) ∧
        D (w086096 e0 e1) =
          -2 * w733392.a (w938367 e0 e1 e2) * w475209 P e0 e1 e2 * w086096 e0 e1 * D (w938367 e0 e1 e2) ∧
        D (w475209 P e0 e1 e2) =
          -(1 / 2 + w733392.a (w938367 e0 e1 e2) * w475209 P e0 e1 e2 ^ 2) * D (w938367 e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = w560522 (w938367 e0 e1 e2)

def w394969 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = w560522 (l i)) →
      v857391 C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        v857391 C (Set.range t) + v857391 C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def w195563 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, w246811 D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, w246811 D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def w093124 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (w878712 : Set (Derivation C K K)),
        Std C K ι t' l s r w878712 ∧
        v857391 C (Set.univ : Set K) ≤
          v857391 C (Set.range t) + v857391 C (Set.range (w178212 Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, v857391 C ({t' i, t' k} : Set K) = v857391 C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, v857391 C ({w178212 Q R i, w178212 Q R k} : Set F) ≤ v857391 C ({l i, l k} : Set K))

def w150538 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = w733392.a l * s * δ l →
      δ s = -2 * w733392.a l * r * s * δ l → δ r = -(1 / 2 + w733392.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def w111372 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        w059037 (omega t l s r δ) (omega t l s r δ')

def w972810 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (w320233 t s r).det = 1 / 2

def w785754 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → w330925 t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def w298171 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (w320233 t s r).map δ = δ l • (w733392.M.w934579 l * w320233 t s r) + w320233 t s r * w773585 (omega t l s r δ)

def w706991 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def w724519 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (w878712 : Set (Derivation C K K)),
    Std C K ι t l s r w878712 → v857391 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      w039532 C t l s r ≠ ⊤

def w548991 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (w878712 : Set (Derivation C K K)),
    Std C K ι t l s r w878712 →
      w039532 C t l s r = Submodule.span K (v602423 C K ι '' (v090231 C t l s r : Set (ι → Fin 3 → C)))

def w900207 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (w878712 : Set (Derivation C K K)),
    Std C K ι t l s r w878712 → ∀ u ∈ v090231 C t l s r, ∀ v ∈ v090231 C t l s r, w415667 u v ∈ v090231 C t l s r

def w999442 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (w878712 : Set (Derivation C K K)),
    Std C K ι t l s r w878712 → v857391 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      v090231 C t l s r ≠ ⊤

def w672972 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (w878712 : Set (Derivation C K K)),
    Std C K ι t l s r w878712 →
    w039532 C t l s r = Submodule.span K (v602423 C K ι '' (v090231 C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ v090231 C t l s r, h i = q

def w736679 : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, w415667 u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (w059037 p q) = w059037 (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def w526792 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (w878712 : Set (Derivation C K K)),
    Std C K ι t l s r w878712 →
    w039532 C t l s r = Submodule.span K (v602423 C K ι '' (v090231 C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (w059037 p q) = w059037 (θ p) (θ q)) → (∀ u ∈ v090231 C t l s r, u k = θ (u i)) →
          v857391 C ({t i, t k} : Set K) ≤ 1 ∧ v857391 C ({l i, l k} : Set K) ≤ 1

def w817985 : Prop :=
  w725559 → w268760 → w778508 → w320044 → w385055 → w533290 → w175782 → w906197 → w077745 → w356632 → w106478 → w537287 →
    w814773 → w343367 → w394969 → w195563 → w093124 → w150538 → w111372 → w972810 → w785754 → w298171 → w706991 →
      w724519 → w548991 → w900207 → w999442 → w672972 → w736679 → w526792 → w211692.w578116

theorem w147456 (p q : Fin 3 → ℚ) : w059037 p q = w099071.I.w059037 p q := rfl

theorem w167687 : w059037 (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    w059037 (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    w059037 (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [w059037]

example : Prop := w733392.M.v773960 ∧ w733392.M.w654583 ∧ w733392.G.w519773 ∧ w733392.G.w506618

end

end w211692.S
