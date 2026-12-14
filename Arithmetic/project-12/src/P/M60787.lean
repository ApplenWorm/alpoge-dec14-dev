import P.M58569
import P.M85346

noncomputable section
namespace w439130.w376741
open Classical w439130.w469703 w439130.w057554 IntermediateField

def w118440 : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def w711115 : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def w492574 : Prop := ∃ i j, S.w579066 (a i) = n746359 S.w579066 a ∧ ∀ c : K, ¬ S.w579066 (a j / a i - algebraMap K F c) < 1
def v475981 : Prop := X ≠ 0 ∧ w875373 X = 0 ∧ w486531 D S.w579066 S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, w486531 D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := v475981 S a ζ X ∧ w486531 D S.w579066 S.δ0 a ζ = X ^ 2 ∧ v676901 D S.w579066 S.δ0 a ζ ≤ S.w579066 2 * X ∧
  ∀ d, v676901 D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ w875373 X = 0 ∧ v359527 D S.w579066 S.δ0 a X ∧ ∀ d, v359527 D (S.w d) (S.δ d) a X
def w783729 (L : Γ) : Prop := v688224 D S.w579066 a = L ∧ (∀ d, v688224 D (S.w d) a = L) ∧
  (S.w579066 (a 0) = S.w579066 (a 1) → S.w579066 (a 2) = S.w579066 (a 3) →
    ∃ κ : K, S.w579066 (lam D a - algebraMap K F κ) < S.w579066 (algebraMap K F κ))
def w430492 (d : S.Dir) : Prop := w623087 (S.w d) a ∧ w875373 (e721402 (S.w d) a) < 0
def w103961 (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, w877358 K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = n746359 u a
end

def v783589 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    v895175 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → w897359 D a → P S a (algebraMap K F z) X

def v667774 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → v090508 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * n746359 w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def v108580 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ _ => w486531 D S.w579066 S.δ0 a ζ ≠ 0 ∧ ∀ d,
  w486531 D (S.w d) (S.δ d) a ζ ≠ 0 ∧ w553964 (w486531 D (S.w d) (S.δ d) a ζ) = w553964 (w486531 D S.w579066 S.δ0 a ζ) ∧
  ∀ i, (∃ s, w022940 D S.w579066 S.δ0 (v157470 a ζ (i, s))) → ∃ s, w022940 D (S.w d) (S.δ d) (v157470 a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → v090508 2 w δ →
  ζ ^ 8 = -1 → w897359 D a → ∀ q, w897359 D (v157470 a ζ q) ∧ (w022940 D w δ (v157470 a ζ q) →
    w486531 D w δ a ζ = w211410 D w δ (v157470 a ζ q) ∧ v676901 D w δ a ζ = w359541 D w δ (v157470 a ζ q) ∧
    ∀ q', w022940 D w δ (v157470 a ζ q') → q'.1 = q.1)
def w595132 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ X => v475981 S a ζ X → ∀ d,
  w553964 (max (v676901 D (S.w d) (S.δ d) a ζ) (S.w579066 2 * X)) = w553964 (max (v676901 D S.w579066 S.δ0 a ζ) (S.w579066 2 * X))
def w801904 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ X => v475981 S a ζ X → S.w579066 2 * X < v676901 D S.w579066 S.δ0 a ζ →
  (∀ d, v676901 D (S.w d) (S.δ d) a ζ ≤ v676901 D S.w579066 S.δ0 a ζ) →
  ¬ w492574 S a ∧ ∀ d, v676901 D (S.w d) (S.δ d) a ζ = v676901 D S.w579066 S.δ0 a ζ
def w825791 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, v929462 D a ⊆ B → S.v810589 B d →
  0 ≤ w875373 (w486531 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ w875373 (v676901 D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ v929462 D a, w875373 (S.w d g) = 0
def w883844 : Prop := v783589 fun {K _} _ _ _ {D} S a ζ _ => w103961 K a → ∀ d n, 0 ≤ n →
  S.v728938 (w982453 D (S.δ d) a ζ) n d → 0 ≤ w875373 (w486531 D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ w875373 (v676901 D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ w875373 (f670928 D (S.w d) a) ∧ ∀ q, w875373 (e721402 (S.w d) (v157470 a ζ q)) = 0 ∧ 0 ≤ w875373 (o153732 D (S.w d) (v157470 a ζ q)) ∧
    0 ≤ w875373 (o097893 (S.w d) (v157470 a ζ q))
def w156162 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → w897359 D a →
  (∀ g ∈ w982453 D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => w486531 D v δ a ζ, fun v => v676901 D v δ a ζ, fun v => f670928 D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ w982453 D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (w022940 D w δ (v157470 a ζ q) ↔ w022940 D w' δ (v157470 a ζ q)) ∧ (w623087 w (v157470 a ζ q) ↔ w623087 w' (v157470 a ζ q)) ∧
    ∀ f ∈ ({fun v => e721402 v (v157470 a ζ q), fun v => v081207 v (v157470 a ζ q), fun v => o153732 D v (v157470 a ζ q),
      fun v => o097893 v (v157470 a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ w111896 20 (w083519 D δ a ζ), f w = w g ∧ f w' = w' g
def w690398 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → v426013 D S.w579066 S.δ0 a ζ X →
  ∀ d, v426013 D (S.w d) (S.δ d) a ζ X
def w391842 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  v359527 D S.w579066 S.δ0 (w002935 ζ i a) X → Flat S (w002935 ζ i a) X
def w110200 : Prop := v783589 fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  v238800 D S.w579066 S.δ0 (w002935 ζ i a) X → ¬ v359527 D S.w579066 S.δ0 (w002935 ζ i a) X → ¬ w492574 S a ∧
  (∀ d, ¬ v359527 D (S.w d) (S.δ d) (w002935 ζ i a) X) ∧
  ((∀ d, w486531 D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ w875373 (v081207 (S.w d) (w002935 ζ i a) * f670928 D (S.w d) a)) →
    ∀ d, w486531 D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ w875373 (v081207 (S.w d) (w002935 ζ i a) * f670928 D (S.w d) a) = 0)
def w983617 : Prop := v783589 fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, v688224 D (S.w d) a ≤ v688224 D S.w579066 a) → w783729 S a (v688224 D S.w579066 a)
def v061018 : Prop := v783589 fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → w783729 S a L →
  (w623087 S.w579066 a → S.w579066 (w129178 D a) < X ∨ ∀ d, S.w d (w129178 D a) = X) ∧
  (X < S.w579066 2 * L ^ 2 → v081207 S.w579066 a = 1 → w623087 S.w579066 a ∧ (w492574 S a → S.w579066 (w129178 D a) < X ∧
    (∃ d, e721402 (S.w d) a < 1) ∧ ∃ d, e721402 (S.w d) (w023256 a) < 1))
def v905648 : Prop := v783589 fun S a _ X => ∀ L, Flat S a X → w783729 S a L →
  Flat S (w023256 a) X ∧ w783729 S (w023256 a) L
def w661615 : Prop := v783589 fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → w783729 S a L → e721402 S.w579066 a < 1 →
  ¬ w623087 S.w579066 a → w623087 (S.w d0) a → X = S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2 ∧
  ((∃ d, w430492 S a d ∧ S.w d (w129178 D a) = X) ∨
    (∃ d d', d ≠ d' ∧ w430492 S a d ∧ w430492 S a d') ∧ ∀ d, w875373 (o097893 (S.w d) a) = 0)
def v189202 : Prop := v783589 fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → w783729 S a L →
  X < S.w579066 2 * L ^ 2 → v081207 S.w579066 a = 1 → v949032 S d1 → 0 < w875373 (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → w875373 (S.w d (a 1 / a 3)) = 0) → (∀ d, o153732 D (S.w d) a ≤ o153732 D S.w579066 a) →
  o097893 S.w579066 a ≤ S.w579066 16 ∧ (w875373 (o097893 (S.w d1) a) ≤ 2 * w875373 (S.w d1 (a 1 / a 3)) ∨
    w875373 (o097893 (S.w d2) a) ≤ 2 * w875373 (S.w d1 (a 1 / a 3)))
def w165290 : Prop := v783589 fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.w579066 (A ^ 8 - 1) = S.w579066 8 → (∀ d, d ≠ d1 → 0 ≤ w875373 (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ w875373 (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ w875373 (S.w d2 (A ^ 8 - 1)) → False
def w843039 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := w877358 K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def v294081 : Prop := v783589 fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → w843039 D a u →
  w494574 2 K (w982453 D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ v426013 D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, v359527 D (S.w d) (S.δ d) (w002935 ζ i a) X → X < S.w d 2 * v688224 D (S.w d) (w002935 ζ i a) ^ 2

def w608355 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → v895175 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)),
    z ^ 8 = -1 → w897359 D a → w103961 K a → v929462 D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def w614347 : Prop := w608355 fun {_ _} _ _ _ {D _} S a ζ => (∃ x, w492574 (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, w486531 D (S x).w579066 (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def w784141 : Prop := w608355 fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, v426013 D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (w002935 ζ i a) X ∧ w783729 (S x) (w002935 ζ i a) L)
def v039129 : Prop := w608355 fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (w002935 ζ i a) X ∧ w783729 (S x) (w002935 ζ i a) L) →
  ∀ x, (S x).w579066 2 * L ^ 2 ≤ X
def w208598 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), v078632 D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, v132842 D a i j ≠ 0) →
  (∀ i j, i ≠ j → v132842 D a i j ≠ 0) ∧ w103961 K a ∧ ∀ u, w877358 K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def w216856 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), w030724 k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), v078632 D ∧ w877358 k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def v349236 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), v078632 D → v976633 2 D → w897359 D a → ¬ w843039 D a u

def v930451 (P : Prop) : Prop := v667774 → Choice → v108580 → P
def w816542 : Prop := v108580 → w595132 → w801904 → w825791 → w883844 → w156162 → w614347
def w688820 : Prop := Choice → v108580 → w825791 → w883844 → w156162 → w614347 → w690398 → w391842 →
  w110200 → w983617 → w784141
def w666556 : Prop := Choice → w825791 → w883844 → w156162 → w614347 → v061018 → v905648 → w661615 → v189202 → w165290 → v039129
def w035431 : Prop := w208598 → w784141 → v039129 → v294081 → v349236
def w062543 : Prop := w569116 → v718277 → w675827 → w208598 → w216856 → v349236 → w118440
def w243529 : Prop := v667774 → Choice
def w448204 : Prop := v667774 → Choice → v108580
def w575965 : Prop := w118440 → w711115

theorem w205894 (e1 : w569116) (e2 : v718277) (w694113 : w675827) (r : v667774) (c : w243529)
    (t : w448204) (h1 : v930451 w595132) (h2 : v930451 w801904) (h3 : w825791) (h4 : w883844) (h5 : w156162)
    (w911673 : v930451 w690398) (h7 : v930451 w391842) (w376869 : v930451 w110200) (w004267 : v930451 w983617) (w754179 : v930451 v061018)
    (w147580 : v905648) (w206190 : v930451 w661615) (h12 : v930451 v189202) (h13 : w165290) (w428469 : v930451 v294081) (g1 : w816542) (g2 : w688820)
    (w731638 : w666556) (w969539 : w208598) (w120277 : w216856) (w393090 : w035431) (w002667 : w062543) : w118440 :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  w002667 e1 e2 w694113 w969539 w120277 (w393090 w969539 (g2 c t h3 h4 h5 e (w911673 r c t) (h7 r c t) (w376869 r c t) (w004267 r c t))
    (w731638 c h3 h4 h5 e (w754179 r c t) w147580 (w206190 r c t) (h12 r c t) h13) (w428469 r c t))

end w439130.w376741
