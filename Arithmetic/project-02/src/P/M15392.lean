import P.M27511
import P.M42231
import P.M90629

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w633140

namespace w439130.w691679

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def w886219 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * v015178 D (Fin.cons r (y a))

def v466245 (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, v015178 D (Fin.cons (c a) (y a))

def w611105 (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → w248041 O ω

def w271602 (X : v827334 L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def v086179 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (v827334 L K) → w502629 L K n → ∃ X : v827334 L K, v316879 X ∧ ∀ b (q : PrimeSpectrum (X.w667821 b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.w461946 b q) ∧
      (∀ w ∈ X.w461946 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.w461946 b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.w461946 b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def w161533 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (n : ℕ), w502629 ℂ K n → v316879 X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, w405265 X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, w405265 X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def w521420 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = v489398 L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (v489398 L c y = v489398 L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * v015178 D (y a) = ∑ a, c' a * v015178 D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), w101243 D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * v015178 (D ∘ J) (y a) = ∑ a, c' a * v015178 (D ∘ J) (y' a)) → v489398 L c y = v489398 L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, w101243 D z) ∧ ∀ (X : v827334 L K) b
    (q : PrimeSpectrum (X.w667821 b)), w502629 L K n → (∀ w ∈ X.w461946 b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.w461946 b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, w101243 D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.w461946 b p, D i w ∈ X.w461946 b p

def w957607 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), v489398 L c y = v489398 L c' y' → w886219 D c y r = w886219 D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), w101243 D' z →
    w886219 D' c y r = ∑ l, D' l r * w886219 D' c y (z l) ∧ w886219 D c y r = v015178 D z * w886219 D' c y r ∧
      v466245 D c y = v015178 D z * v466245 D' c y

def w893653 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), w101243 D z →
    ∑ l, D l (w886219 D c y (z l)) = v466245 D c y

def v652689 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → v489398 L c y = v489398 L c' y' →
    v489398 L' (φ ∘ c) (fun a => φ ∘ y a) = v489398 L' (φ ∘ c') fun a => φ ∘ y' a

def v651840 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → w101243 D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def w271448 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (v827334 L K) → Nonempty (E →+* ℂ)

def w429500 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (v827334 L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (v827334 ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def w413583 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  w101243 D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → v454792 O (z i) → w248041 O (v489398 L c y) →
    w886219 D c y (z i) ∈ O ∧ ∀ l, z i * w886219 D c y (z l) ∈ O

def v265048 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), v454792 O π → w248041 O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = v489398 L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + v489398 L (fun a => g' a / ∏ i, u' a i) u'

def v078511 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), w502629 L K (n + 1) → w561641 X O → w101243 D (fun l => (z l : K)) →
  w812490 O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (v827334 L κ) ∧ w502629 L κ n ∧
    w101243 D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def w539958 (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (v827334 ℂ K) → w502629 ℂ K (p + 1) →
    w611105 (v489398 ℂ c y) → w101243 D z → v466245 D c y = 0

def w507421 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), w539958 p → w502629 ℂ K (p + 2) → w561641 X O → w101243 D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → w812490 O (z i) → w611105 (v489398 ℂ c y) → v466245 D c y ∈ O

def v702672 (X : v827334 L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.w667821 b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), w101243 (L := L) D z ∧
    (∀ l, z l ∈ X.w461946 b q ∧ ∀ w ∈ X.w461946 b q, D l w ∈ X.w461946 b q) ∧ v466245 D c y ∈ X.w461946 b q ∧
      ∀ l, w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.w461946 b q

def v992012 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → w539958 p') → Nonempty (v827334 ℂ K) → w502629 ℂ K (p + 1) → w611105 (v489398 ℂ c y) →
    ∃ X : v827334 ℂ K, v316879 X ∧ v702672 X c y

def w189488 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (y : Fin (X.M + 1) → L) b,
  w405265 X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.w667821 b)) (ev : v807956 q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, w271602 X r y v ↔ ∃ h : r ∈ v807956 q, ev ⟨r, h⟩ = v

def w816080 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (w405265 X y → w405265 X (c • y)) ∧ ∀ r v, w271602 X r y v → w271602 X r (c • y) v

def w848916 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, w405265 X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, w405265 X y ∧ ∀ r ∈ T, ∃ v, w271602 X r y v

structure w449565 [Algebra ℂ K] (X : v827334 ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : w101243 D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, w405265 X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  w069986 : ∀ y ∈ W, w405265 X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, w271602 X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, w271602 X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def w815477 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), w502629 ℂ K n → v316879 X → w405265 X y →
  y b = 1 → w101243 D z → (∀ i, ∃ v, w271602 X (z i) y v) → (∀ i l, ∃ v, w271602 X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, w271602 X r y v) →
    ∃ U W ψ, w449565 X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, w271602 X r (ψ w) v

def w340325 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), w449565 X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, w271602 X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, w271602 X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def v601116 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', w449565 X b D z U W ψ →
  w449565 X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ w271602 X (v015178 D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, w271602 X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def w014135 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), w449565 X b D z U W ψ →
  (∀ l, ∀ w ∈ U, w271602 X (w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    w271602 X (v466245 D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / v926624 l w = h

def v468567 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), w405265 X P → w101243 D z →
  w101243 D' z' → (∀ l, w271602 X (z l) P (w l) ∧ w271602 X (z' l) P (w' l) ∧
    w271602 X (w886219 D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    w271602 X (w886219 D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, w271602 X (D i (z' l)) P (A i l)) →
  w271602 X (v466245 D c y) P h → w271602 X (v466245 D' c y) P h' → w271602 X (v015178 D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / v926624 i w * A i l = δ * (g' l / v926624 l w'))

def w987914 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : v827334 ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), w502629 ℂ K (p + 1) → v316879 X → v702672 X c y →
    v466245 D c y = 0

def v556251 : Prop := ∀ p, w539958 p

def v375591 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → w119994 O (v532100 (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = v489398 L (fun a => c a / ∏ i, y a i) y

def v224389 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (v827334 L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → w119994 O (v532100 m (v489398 L c y) f) ∧ w119994 O (v532100 m (v489398 L c y) (s * f))) →
    v489398 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def w592728 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (v827334 L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, v489398 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, v489398 L c y = a • w172914 L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, v489398 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → v489398 L c y = 0

def w993777 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → w119994 O (v532100 0 ω f)) → IsAlgebraic L f

def w934115 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : w187923 L K p m), (w818004 L p m (O : Set K) η → w119994 O η) ∧ ∀ (X : v827334 L K) (Δ : w546665 X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.v024771 O η → w119994 O η

end w439130.w691679
