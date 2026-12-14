module
public import P.M82868

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open Module NumberField IsDedekindDomain w681870
open scoped NNReal ENNReal nonZeroDivisors

def w144350 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : w219925 L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.w484065 σ

section
variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ}

def v024771 (φ : F) (x : Fin g → F) : Prop :=
  v359387 w687479 x ∧ φ ≠ 0 ∧ ∀ σ : w687479 →+* ℂ, 0 < w144350 σ φ x ∧ w144350 σ φ x < ⊤

def w041200 (φ : F) (x : Fin g → F) : Prop := ∃ (c : w687479) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, w620455 w687479 (S : Set F) (v489398 w687479 (algebraMap w687479 F c * φ) x)
end

def w475692 {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F] (a : L →+* w687479)
    (ψ : K →+* F) : Prop := w765773 a (algebraMap L K) (algebraMap w687479 F) ψ

def w267866.w652623 (s : w267866) {L : Type} [Field L] [NumberField L] (a : L →+* w687479) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure w510663 (E H : Type) [Field E] [Algebra w687479 E] [AddCommGroup H] where
  t : H → E ≃ₐ[w687479] E
  H₀ : AddSubgroup H
  r : H → E
  w476676 : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  w316633 : ∀ m, r m ≠ 0
  w771766 : ∀ m m', ∃ c : w687479, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap w687479 E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace w510663
variable {E H : Type} [Field E] [Algebra w687479 E] [AddCommGroup H] (Θ : w510663 E H)

def w353623 (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def w306833 (G : AddSubgroup H) {F : Type} [Field F] [Algebra w687479 F] (j : F →ₐ[w687479] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def w408901 {Φ : Type} [Field Φ] [Algebra w687479 Φ] (i₁ i₂ μ : E →ₐ[w687479] Φ) : Prop :=
  w919700 i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[w687479] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def v480965 : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra w687479 Φ) (i₁ i₂ μ : E →ₐ[w687479] Φ), Θ.w408901 i₁ i₂ μ
end w510663

def w965285 (P : ∀ (E H : Type) [Field E] [Algebra w687479 E] [AddCommGroup H], w510663 E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra w687479 E] [AddCommGroup H] [Finite H] (Θ : w510663 E H), P E H Θ

def w129274 (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F],
    (L →+* w687479) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra w687479 F] (a : L →+* w687479) (ψ : K →+* F), w475692 a ψ → P L K F a ψ

def w078329 (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)] (F : Type)
    [Field F] [Algebra w687479 F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)] (F : Type) [Field F]
    [Algebra w687479 F] (i : ∀ j, E j →ₐ[w687479] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    v754733 i → IntermediateField.adjoin w687479 (⋃ j, Set.range (i j)) = ⊤ → (∀ j, v359387 w687479 (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def w374433 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : w219925 L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  v133500 L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ w170831 L' (𝓞 L') (m.w876779 L' K'), Q L' j w' c

def w004335 : Prop := w965285 fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.w353623 G G') ∧ Θ.w353623 Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.w353623 G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' w315772 : AddSubgroup H) (l : ℕ), Θ.w353623 G₀ G₀' → Θ.w353623 G₁ w315772 → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → w315772 ≤ G₀' ∧ w315772.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : w687479, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def w153366 : Prop := w965285 fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField w687479 E, Θ.w306833 G F.val) ∧ w539432 fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[w687479] E) (j' : F' →ₐ[w687479] E), G ≤ G' → Θ.w306833 G j → Θ.w306833 G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def w179223 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra w687479 F₁] [Algebra w687479 F₂]
  [Algebra w687479 F] (i₁ : F₁ →ₐ[w687479] F) (i₂ : F₂ →ₐ[w687479] F), w919700 i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[w687479] F₁) (σ₂ : F₂ ≃ₐ[w687479] F₂),
      ∃! τ : F ≃ₐ[w687479] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def w864012 : Prop := w965285 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra w687479 Φ]
  (i₁ i₂ : E →ₐ[w687479] Φ) (G G' : AddSubgroup H) (y : Φ), w919700 i₁ i₂ → (∀ (τ : Φ ≃ₐ[w687479] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin w687479 (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def w125239 : Prop := w965285 fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra w687479 Φ]
  (i₁ i₂ μ : E →ₐ[w687479] Φ) (G G' : AddSubgroup H), Θ.w408901 i₁ i₂ μ → Θ.w353623 G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[w687479] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def v311877 : Prop := w965285 fun E H _ _ _ Θ => Θ.v480965 → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra w687479 F₁] [Algebra w687479 F₂] (j₁ : F₁ →ₐ[w687479] E) (j₂ : F₂ →ₐ[w687479] E) (G₀ G₁ G₀' w315772 : AddSubgroup H)
  (a b : H) (ζ : w687479) (σ₁ : F₁ ≃ₐ[w687479] F₁) (σ₂ : F₂ ≃ₐ[w687479] F₂), Θ.w353623 G₀ G₀' → Θ.w353623 G₁ w315772 → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.w306833 G₀ j₁ → Θ.w306833 w315772 j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra w687479 F) (i₁ : F₁ →ₐ[w687479] F) (i₂ : F₂ →ₐ[w687479] F) (σ τ : F ≃ₐ[w687479] F)
      (y : F), w919700 i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap w687479 F ζ * (σ y * τ y)

def v610620 : Prop := w965285 fun E H _ _ _ Θ => Θ.v480965 → w539432 fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[w687479] E) (j' : F' →ₐ[w687479] E) (s : w267866) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.w353623 G G' → Θ.w306833 G j → Θ.w306833 G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * w922246 s φ x ≤ w922246 s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def w282408 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : w219925 L F g, v359387 L (fun j => (m.coord j : F)) ∧
    ∀ σ, w144350 σ (m.coeff : F) (fun j => (m.coord j : F)) = m.w484065 σ) ∧
  ∀ (φ : F) (x : Fin g → F), v359387 L x → φ ≠ 0 →
    (∃ m : w219925 L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → w144350 σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * w144350 σ φ x

def w504756 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → v359387 w687479 x → φ ≠ 0 → v359387 w687479 (algebraMap E F ∘ x) ∧ ∀ σ : w687479 →+* ℂ,
    w144350 σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * w144350 σ φ x

def w939704 : Prop := w078329 fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => v359387 w687479 y

def w287580 : Prop := w078329 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : w687479 →+* ℂ,
  (∀ j, w144350 σ (φ j) (x j) < ⊤) → w144350 σ ψ y = ∏ j, w144350 σ (φ j) (x j)

def w202453 : Prop := w129274 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (v359387 L x ↔ v359387 w687479 (ψ ∘ x)) ∧ (v359387 L x → φ ≠ 0 → ∀ σ : w687479 →+* ℂ,
    w144350 σ (ψ φ) (ψ ∘ x) = w144350 (σ.comp a) φ x)

def w875126 : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] (i : E →ₐ[w687479] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : w687479), w041200 φ x →
    v489398 w687479 φ' x' = v489398 w687479 (algebraMap w687479 F c * i φ) (i ∘ x) → w041200 φ' x') ∧
  w078329 fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, w041200 (φ j) (x j)) → w041200 ψ y

def w541035 : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* w687479),
  (∀ w, ∃ s : w267866, s.w652623 a w) ∧ (∀ s : w267866, ∃ w, s.w652623 a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : w687479 →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* w687479, a'.comp b = a

def w506709 : Prop := w129274 fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset w687479), ∃ L₁ : IntermediateField ℚ w687479, FiniteDimensional ℚ L₁ ∧ (C : Set w687479) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* w687479), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, w475692 a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' Set.range a')

def w897831 : Prop := w129274 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : w267866) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.w652623 a w → w449565 w O T → v359387 L T →
    ∃ v : Valuation F ℝ≥0, w399005 s v ∧ w012146 v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def w022137 : Prop := w129274 fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : w267866) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), w167902 s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* w687479) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ w475692 a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.w652623 a' w' ∧ w449565 w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def w130849 : Prop := w129274 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), v359387 L x → I ≠ 0 → (I : Set L) = w170831 L (𝓞 L) (v489398 L φ x) →
    ∀ s : w267866, ∃ c ∈ I, 1 ≤ s.v (a c) * w922246 s (ψ φ) (ψ ∘ x)

def w058998 : Prop := w129274 fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : w219925 L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), w374433 m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@w886516 L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def w392253 : Prop := w129274 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : w219925 L K g) (s : w267866) w
  (n : ℕ) (d : L), s.w652623 a w → 1 < s.v (a d) * w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    w374433 m fun L' _ _ j w' c =>
      @w886516 L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def w601418 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : w219925 L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → w705884 m →
  (w374433 m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    w002538 m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.w484065 σ).toReal / 2) / finrank ℚ L)

def w609814 : Prop := w129274 fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : w219925 L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → w705884 m →
  (∀ s : w267866, ∃ d ∈ J, 1 ≤ s.v (a d) * w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    w002538 m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.w484065 σ).toReal / 2) / finrank ℚ L + 1)

def v687229 : Prop := w129274 fun K E _ _ _ _ _ _ _ a ψ => w129274 fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : w219925 K E g) (m' : w219925 L E' g') (c : w687479) (H : ℝ), 0 < r → c ≠ 0 → m.v703907 →
    m'.v703907 → w705884 m → (∀ s : w267866, s.v c * w922246 s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      w922246 s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : w687479 →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.w484065 (σ.comp b) ≤ m.w484065 (σ.comp a) ^ r) →
      w002538 m' H → w002538 m (H / r + 1)

def w736610 : Prop := w129274 fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : w219925 L K g),
  w041200 (ψ m.coeff) (fun j => ψ (m.coord j)) → w705884 m

end w439130.w611278.Dual
