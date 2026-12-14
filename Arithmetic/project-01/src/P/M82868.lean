module
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open Module Polynomial IntermediateField
open scoped NNReal ENNReal

abbrev w687479 : Type := AlgebraicClosure ℚ

structure w267866 where
  v : Valuation w687479 ℝ≥0
  p : ℕ
  prime : p.Prime
  lt : v p < 1

section Base
variable (L : Type) {F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

def v489398 (φ : F) (x : Fin g → F) : ⋀[F]^g Ω[F⁄L] :=
  φ • exteriorPower.ιMulti F g fun i => KaehlerDifferential.D L F (x i)

def v359387 (x : Fin g → F) : Prop := AlgebraicIndependent L x ∧ FiniteDimensional (adjoin L (Set.range x)) F

def w940079 (v : Valuation F ℝ≥0) (y : F) : Prop := IsIntegral L y ∧ L⟮y⟯ = ⊤ ∧
  (∀ i, v (algebraMap L F ((minpoly L y).coeff i)) ≤ 1) ∧ v (aeval y (derivative (minpoly L y))) = 1

variable {L}
def w549286 (u : Valuation L ℝ≥0) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop :=
  ∀ P : MvPolynomial (Fin g) L, v (MvPolynomial.aeval T P) = P.support.sup fun d => u (P.coeff d)

def w903725 (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop := ∀ x, v x ≤ 1 → ∃ q : F[X],
  (∀ i, q.coeff i ∈ Subfield.closure (Set.range T) ∧ v (q.coeff i) ≤ 1) ∧ v (q.eval x) < 1 ∧
    v (q.derivative.eval x) = 1
end Base

variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ}

structure w399005 (s : w267866) (v : Valuation F ℝ≥0) : Prop where
  const : ∀ c, v (algebraMap w687479 F c) = s.v c
  level : ∀ S : Finset F, ∃ (K : Subfield F) (π : w687479), (S : Set F) ⊆ K ∧ algebraMap w687479 F π ∈ K ∧ π ≠ 0 ∧
    s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

structure w012146 (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  basis : v359387 w687479 T
  mem : ∀ i, v (T i) ≤ 1
  span : ∀ f, v f ≤ 1 → ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D w687479 F f = ∑ i, a i • KaehlerDifferential.D w687479 F (T i)

structure w167902 (s : w267866) (v : Valuation F ℝ≥0) (T : Fin g → F) : Prop where
  place : w399005 s v
  frame : w012146 v T
  w290733 : w549286 s.v v T
  w346957 : w903725 v T
  etale : ∃ y, w940079 (adjoin w687479 (Set.range T)) v y

def w596148 (s : w267866) (v : Valuation F ℝ≥0) (ω : ⋀[F]^g Ω[F⁄w687479]) (t : ℝ≥0) : Prop :=
  w399005 s v ∧ ∃ T ψ, w012146 v T ∧ ω = v489398 w687479 ψ T ∧ v ψ = t

def w922246 (s : w267866) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨆ (v : Valuation F ℝ≥0) (t : ℝ≥0) (_ : w596148 s v (v489398 w687479 φ x) t), t

def w919700 {F₁ F₂ : Type} [Field F₁] [Field F₂] [Algebra w687479 F₁] [Algebra w687479 F₂] (i₁ : F₁ →ₐ[w687479] F)
    (i₂ : F₂ →ₐ[w687479] F) : Prop := w765773 (algebraMap w687479 F₂) (algebraMap w687479 F₁) (i₂ : F₂ →+* F) (i₁ : F₁ →+* F)

def v754733 {J : Type} {E : J → Type} [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)] (i : ∀ j, E j →ₐ[w687479] F) :
    Prop := ∀ j (n : ℕ) (x : Fin n → E j), LinearIndependent w687479 x →
      LinearIndependent (adjoin w687479 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))) (i j ∘ x)

def w837202 (P : ∀ (F : Type) [Field F] [Algebra w687479 F], w267866 → Valuation F ℝ≥0 → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra w687479 F] s v, P F s v

def w539432 (P : ∀ (E F : Type) [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] [Algebra E F]
    [IsScalarTower w687479 E F], Prop) : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] [Algebra E F] [IsScalarTower w687479 E F], P E F

def w340221 : Prop := ∀ (L F L' F' : Type) [Field L] [Field F] [Algebra L F] [Field L'] [Field F'] [Algebra L' F']
  [CharZero L] (a : L →+* L') (ψ : F →+* F') (g n : ℕ) (φ : Fin n → F) (x : Fin n → Fin g → F),
  ψ.comp (algebraMap L F) = (algebraMap L' F').comp a →
    (∑ j, v489398 L (φ j) (x j) = 0 → ∑ j, v489398 L' (ψ (φ j)) (ψ ∘ x j) = 0) ∧
    ((letI := a.toAlgebra; Algebra.IsAlgebraic L L') → (∃ T : Fin g → F, v359387 L T) →
      ∑ j, v489398 L' (ψ (φ j)) (ψ ∘ x j) = 0 → ∑ j, v489398 L (φ j) (x j) = 0)

def w135282 : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] [CharZero L] (g : ℕ) (T : Fin g → F),
  (∀ (φ : F) (f : Fin g → F) (a : Matrix (Fin g) (Fin g) F), (∀ i, KaehlerDifferential.D L F (f i) =
    ∑ j, a i j • KaehlerDifferential.D L F (T j)) → v489398 L φ f = v489398 L (φ * a.det) T) ∧
  (AlgebraicIndependent L T ↔ v489398 L 1 T ≠ 0) ∧
  (v359387 L T → (∀ ω : ⋀[F]^g Ω[F⁄L], ∃! ψ, ω = v489398 L ψ T) ∧
    (∀ T' : Fin g → F, AlgebraicIndependent L T' → v359387 L T') ∧
    ∃ D : Fin g → Derivation L F F, ∀ f, KaehlerDifferential.D L F f = ∑ j, D j f • KaehlerDifferential.D L F (T j))

def w016076 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)]
  (F : Type) [Field F] [Algebra w687479 F] (i : ∀ j, E j →ₐ[w687479] F) (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (φ ψ : ∀ j, E j) (x f : ∀ j, Fin g → E j), (∀ j, v359387 w687479 (x j)) →
  (∀ j, v489398 w687479 (φ j) (x j) = v489398 w687479 (ψ j) (f j)) →
    v489398 w687479 (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) =
      v489398 w687479 (∏ j, i j (ψ j)) fun n => i _ (f (e n).1 (e n).2)

def w727714 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [Algebra.IsAlgebraic E F]
  (u : Valuation E ℝ≥0), ∃ v : Valuation F ℝ≥0, ∀ x, v (algebraMap E F x) = u x

def w361027 : Prop := ∀ (K L E F : Type) [Field K] [Field L] [Field E] [Field F] (a : K →+* L) (b : K →+* E)
  (c : L →+* F) (ψ : E →+* F) (u : Valuation L ℝ≥0) (w : Valuation E ℝ≥0), w765773 a b c ψ →
  (letI := a.toAlgebra; Algebra.IsAlgebraic K L) → (∀ x, u (a x) = w (b x)) →
    ∃ v : Valuation F ℝ≥0, (∀ x, v (c x) = u x) ∧ ∀ x, v (ψ x) = w x

def w599392 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (g : ℕ) (T : Fin g → F)
  (u : Valuation E ℝ≥0), AlgebraicIndependent E T → adjoin E (Set.range T) = ⊤ → ∃ v, w549286 u v T

def w061316 : Prop := ∀ s : w267866, w399005 s s.v ∧
  (∀ c, s.v c ≤ 1 → ∃ n : ℕ, 0 < n ∧ s.v (c ^ s.p ^ n - c) < 1) ∧
  (∀ t : ℝ≥0, t < 1 → ∃ c, t < s.v c ∧ s.v c < 1) ∧
  ∀ (l : ℕ) (ζ : w687479), l.Prime → IsPrimitiveRoot ζ l → s.v (ζ - 1) ^ (l - 1) = s.v l ∧ (l ≠ s.p → s.v l = 1)

def w665521 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (T : Fin g → F) s (u : Valuation E ℝ≥0)
  (v : Valuation F ℝ≥0), w399005 s u → adjoin E (Set.range T) = ⊤ → w549286 u v T → w399005 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : MvPolynomial (Fin g) E, (∀ d, u (a.coeff d) ≤ 1 ∧ u (b.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T b) = 1 ∧ x * MvPolynomial.aeval T b = MvPolynomial.aeval T a

def w322384 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F),
  w399005 s (v.comap (algebraMap E F)) → w940079 E v y → w399005 s v ∧
    ∀ x, v x ≤ 1 → ∃ a b : E[X], (∀ i, v (algebraMap E F (a.coeff i)) ≤ 1 ∧ v (algebraMap E F (b.coeff i)) ≤ 1) ∧
      v (aeval y b) = 1 ∧ x * aeval y b = aeval y a

def w290235 : Prop := (w539432 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (y : F) (g : ℕ) (T : Fin g → E),
  w399005 s (v.comap (algebraMap E F)) → w940079 E v y → w012146 (v.comap (algebraMap E F)) T →
    w012146 v (algebraMap E F ∘ T)) ∧ w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
      adjoin w687479 (Set.range T) = ⊤ → w549286 s.v v T → w012146 v T

def w366615 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  w399005 s v → w012146 v T → w549286 s.v v T

def w209940 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  v359387 w687479 T → w549286 s.v v T → ∃ T' : Fin g → F, v359387 w687479 T' ∧ w549286 s.v v T' ∧ w903725 v T'

def w611532 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F),
  w399005 s v → v359387 w687479 T → w903725 v T → ∃ y, w940079 (adjoin w687479 (Set.range T)) v y

def w815477 : Prop := w837202 fun F _ _ s v => ∀ g : ℕ,
  (∀ T : Fin g → F, w399005 s v → v359387 w687479 T → w549286 s.v v T → ∃ T' : Fin g → F, w167902 s v T') ∧
  ∀ (ω : ⋀[F]^g Ω[F⁄w687479]) t, w596148 s v ω t → (∃ T ψ, w167902 s v T ∧ ω = v489398 w687479 ψ T ∧ v ψ = t) ∧
    ∀ (f : Fin g → F) φ, (∀ i, v (f i) ≤ 1) → ω = v489398 w687479 φ f → t ≤ v φ

def w338746 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (S : Finset F) (c : w687479),
  w167902 s v T → (∀ r ∈ S, v r ≤ 1) → c ≠ 0 → s.v c < 1 → ∃ (v' : Valuation F ℝ≥0) (t : Fin g → w687479),
    w399005 s v' ∧ w012146 v' (fun i => (T i - algebraMap w687479 F (t i)) / algebraMap w687479 F c) ∧
      ∀ r ∈ S, ∃ a, s.v a ≤ 1 ∧ v' (r - algebraMap w687479 F a) ≤ s.v c

def v873289 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (f : F) (ζ : w687479) (R : ℝ≥0),
  w399005 s v → w903725 v T → v f = 1 → IsPrimitiveRoot ζ s.p → s.v (ζ - 1) ^ s.p < R → ∃ h, v h = 1 ∧
    (v (f / h ^ s.p - 1) ≤ R ∨ ∃ (c : w687479) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧
      f / h ^ s.p = 1 + algebraMap w687479 F c ^ s.p * u ∧ ∀ t, 1 ≤ v (u - t ^ s.p))

def w703637 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F) (u : F), w167902 s v T →
  v u ≤ 1 → (∀ t, 1 ≤ v (u - t ^ s.p)) → ∃ i, w012146 v (Function.update T i u)

def w965863 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ s (v : Valuation F ℝ≥0) (g : ℕ) (T : Fin g → E) (i : Fin g)
  (z : F) (ζ c : w687479) (σ : F ≃ₐ[E] F), finrank E F = s.p → w399005 s (v.comap (algebraMap E F)) →
  w012146 (v.comap (algebraMap E F)) T → (∀ t : E, 1 ≤ v (algebraMap E F (T i - t ^ s.p))) → IsPrimitiveRoot ζ s.p →
  s.v (ζ - 1) < s.v c → s.v c ≤ 1 → v z = 1 → z ^ s.p = 1 + algebraMap w687479 F c ^ s.p * algebraMap E F (T i) →
  σ z = algebraMap w687479 F ζ * z → w399005 s v ∧
    w012146 v (Function.update (algebraMap E F ∘ T) i ((z - 1) / algebraMap w687479 F c)) ∧
    ∀ x, v (σ x - x) * s.v c ≤ s.v (ζ - 1) * v x

def Lift : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ s (l g : ℕ) (φ : E) (x : Fin g → E) (σ : F ≃ₐ[E] F) (t : ℝ≥0),
  l.Prime → finrank E F = l → σ ≠ 1 → t < w922246 s φ x → ∃ (v : Valuation F ℝ≥0) (t' ρ : ℝ≥0),
    w596148 s v (v489398 w687479 (algebraMap E F φ) (algebraMap E F ∘ x)) t' ∧ t * ρ ^ (l - 1) ≤ t' ∧
      s.v l ≤ ρ ^ (l - 1) ∧ (ρ = 1 ∨ ρ < 1 ∧ ∀ y, v (σ y - y) ≤ ρ * v y)

def w707955 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra w687479 F₁] [Algebra w687479 F₂]
  [Algebra w687479 F] (i₁ : F₁ →ₐ[w687479] F) (i₂ : F₂ →ₐ[w687479] F) s (v₁ : Valuation F₁ ℝ≥0) (v₂ : Valuation F₂ ℝ≥0) (g : ℕ)
  (T : Fin g → F₂), w919700 i₁ i₂ → w399005 s v₁ → w167902 s v₂ T → ∃ v : Valuation F ℝ≥0, w399005 s v ∧
    (∀ x, v (i₁ x) = v₁ x) ∧ (∀ x, v (i₂ x) = v₂ x) ∧ ∀ x, v x ≤ 1 →
      ∃ a ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}),
      ∃ b ∈ Subring.closure (i₁ '' {y | v₁ y ≤ 1} ∪ i₂ '' {y | v₂ y ≤ 1}), v b = 1 ∧ x * b = a

def w970425 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (s : w267866) (l g : ℕ) (φ : E) (x : Fin g → E)
  (σ : F ≃ₐ[E] F), l.Prime → finrank E F = l → σ ≠ 1 →
    s.v l * w922246 s φ x ≤ w922246 s (algebraMap E F φ) (algebraMap E F ∘ x)

def w699284 : Prop := w539432 fun E₁ F₁ _ _ _ _ _ _ => w539432 fun E₂ F₂ _ _ _ _ _ _ =>
  ∀ (F : Type) [Field F] [Algebra w687479 F] (i₁ : F₁ →ₐ[w687479] F) (i₂ : F₂ →ₐ[w687479] F) (s : w267866) (l g : ℕ) (φ₁ : E₁)
  (x₁ : Fin g → E₁) (φ₂ : E₂) (x₂ : Fin g → E₂) (σ₁ : F₁ ≃ₐ[E₁] F₁) (σ₂ : F₂ ≃ₐ[E₂] F₂) (σ τ : F ≃ₐ[w687479] F) (y : F)
  (ζ : w687479), l.Prime → finrank E₁ F₁ = l → finrank E₂ F₂ = l → w919700 i₁ i₂ → (∀ a, σ (i₁ a) = i₁ (σ₁ a)) →
  (∀ a, σ (i₂ a) = i₂ a) → (∀ a, τ (i₁ a) = i₁ a) → (∀ a, τ (i₂ a) = i₂ (σ₂ a)) → y ≠ 0 → IsPrimitiveRoot ζ l →
  σ (τ y) * y = algebraMap w687479 F ζ * (σ y * τ y) → s.v l * (w922246 s φ₁ x₁ * w922246 s φ₂ x₂) ≤
    w922246 s (algebraMap E₁ F₁ φ₁) (algebraMap E₁ F₁ ∘ x₁) * w922246 s (algebraMap E₂ F₂ φ₂) (algebraMap E₂ F₂ ∘ x₂)

def w690830 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (s : w267866) (v : Valuation F ℝ≥0) (g G : ℕ) (x : Fin g → E)
  (T : Fin G → F), v359387 w687479 x → v359387 w687479 T → w549286 s.v v T →
    ∃ T' : Fin g → E, v359387 w687479 T' ∧ w549286 s.v (v.comap (algebraMap E F)) T'

def w686629 : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra w687479 (E j)]
  (F : Type) [Field F] [Algebra w687479 F] (i : ∀ j, E j →ₐ[w687479] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (s : w267866)
  (φ : ∀ j, E j) (x : ∀ j, Fin g → E j), (∀ j, v359387 w687479 (x j)) →
    w922246 s (∏ j, i j (φ j)) (fun n => i _ (x (e n).1 (e n).2)) ≤ ∏ j, w922246 s (φ j) (x j)

def w241710 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra w687479 E] [Algebra w687479 F] (s : w267866) (g : ℕ) (φ : E)
  (x : Fin g → E), (∀ c : w687479, c ≠ 0 → w922246 s (algebraMap w687479 E c * φ) x = s.v c * w922246 s φ x) ∧
    ∀ j : E ≃ₐ[w687479] F, w922246 s (j φ) (j ∘ x) = w922246 s φ x

end w439130.w611278.Dual
