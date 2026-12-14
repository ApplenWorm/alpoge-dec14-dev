import P.M90886
import P.M72668

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

def w598138 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), w030724 ℂ L → w236986 ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  w985607 ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → w208215.w619517 fun i => algebraMap L (AlgebraicClosure L) (u i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : v895175 2 K F D)
def w222322 (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := w877358 K v ∧ (∃ t, w875373 (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, w875373 (S.w d g) = w875373 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def v307400 {B : Set F} {T : (F → F) → (F → F) → Set F} (C : w280684 D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, w877358 K v → (∃ g ∈ B, w875373 (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    w222322 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def w695740 : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : w280684 D B T, v307400 C
def w582286 (L Θ : Γ) : Prop := L ≠ 0 ∧ w875373 L = 0 ∧ Θ ≠ 0 ∧ w875373 Θ = 0 ∧ Θ < 1 ∧ One D S.w579066 S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def w594461 (L Θ : Γ) : Prop := v081207 S.w579066 u = 1 → S.w579066 (w868153 D u) ^ 7 ≤ S.w579066 2 ^ 7 * Θ ^ 4 * L ^ 7
def w526652 (Θ : Γ) : Prop := w476996 D S.w579066 u ≤ S.w579066 2 ^ 4 * Θ ^ 2 ∧ ∀ d, w476996 D (S.w d) u ≤ S.w579066 2 ^ 4 * Θ ^ 2
def w026054 (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [w859662 (S.w d) u, w023256 (w859662 (S.w d) u)],
  w875373 (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.w579066 8 ^ 4 * Θ ^ 2
end

def w142417 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    v895175 2 K F D → Γ → Prop) : Prop :=
  w775528 fun {K F} _ _ _ D u => ∀ (S : v895175 2 K F D) L Θ, w582286 u S L Θ → P u S Θ

def w633546 : Prop := w775528 fun {K F} _ _ _ D u => v078632 D → w030724 K F → w695740 D →
  w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → w985607 K u fun _ e => e = 0 ∨ e = 8
def w730952 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : v420879 l D), A.w514595 → v078632 D → w695740 D
def w873555 : Prop := v113175 fun p _ F _ _ D => p = 2 → v078632 D ∧ w030724 (PadicAlgCl p) F ∧ w695740 D
def w022176 : Prop := w608355 fun {_ _} _ _ _ {D} u {_} C => ∀ x, w559789.o153732 D (C.S x).w579066 u < w559789.f670928 D (C.S x).w579066 u →
  ∃ L Θ, ∀ y, w582286 u (C.S y) L Θ ∧ w594461 u (C.S y) L Θ
def w731940 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → (w492574 u S → S.w579066 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.w579066 S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ w875373 Y = 0 ∧ Y < max (w580876 D S.w579066 S.δ0 u) (S.w579066 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, w023256 u],
    w553964 (max (w680947 D (S.w d) (S.δ d) b) Y) = w553964 (max (w680947 D S.w579066 S.δ0 b) Y)
def w940889 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → ¬ w492574 u S → ∀ b ∈ [u, w023256 u],
  w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u → ∀ d, w680947 D (S.w d) (S.δ d) b = w580876 D S.w579066 S.δ0 u
def w574294 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → w492574 u S →
  ∃ b ∈ [u, w023256 u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ w680947 D (S.w d) (S.δ d) b = w580876 D S.w579066 S.δ0 u
def w938812 : Prop := w142417 fun {K _} _ _ _ {D} u S _ => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  w910758 S q (v013067 D (S.δ d) u) d → ∀ b ∈ [w859662 (S.w d) u, w023256 (w859662 (S.w d) u)],
    w875373 (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ w875373 (w822701 D (S.w d) (S.δ d) b) ∧
    (8 ∣ w875373 (S.w d (b 0 / b 1)) → 0 ≤ w875373 (S.w d (b 0 / b 1 * w563421 D b ^ 8)) ∧
      0 ≤ w875373 (S.w d (b 0 / b 1 * w721339 D (S.δ d) b ^ 8))) ∧ (w875373 (S.w d (b 0 / b 1)) ≠ 0 →
    w822701 D (S.w d) (S.δ d) b ≠ 0 → w875373 (w822701 D (S.w d) (S.δ d) b) = 0 → w875373 (S.w d (b 0 / b 1)) = 8 ∧
      w822701 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (w563421 D b * w721339 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def w336670 : Prop := w775528 fun {K _} _ _ _ D u => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, w257818 D u ⊆ B →
  ∀ (C : w280684 D B fun δ _ => v013067 D δ u) L Θ, ¬ ∀ x, w582286 u (C.S x) L Θ ∧ w526652 u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ w026054 u (C.S x) Θ d
def v748001 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), w030724 K F → v078632 D → (∀ i, u i ≠ 0) → u 0 = 1 →
  w985607 K u (fun _ e => 8 ∣ e) → w877358 K v → (∃ t, w875373 (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), w030724 K L ∧ w236986 K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ v566686 K L, ∀ g, j g ∈ O ↔ v g ≤ 1

def w498333 : Prop := w790453 → w514921 → v175688 → w730952
def w222185 : Prop := w553869 → v827334 → w209990 → w807461 → w786986 → w730952 → w873555
def w182625 : Prop := w176095 → w200138 → w022176
def w892027 : Prop := w731940 → w940889 → w574294 → w938812 → w336670
def w647741 : Prop := w176095 → w200138 → w022176 → w938812 → w336670 → w633546
def w003204 : Prop := w040873 → w216952 → w873555 → w633546 → v748001 → w208215.w691468 → w598138

end w439130.w165290
