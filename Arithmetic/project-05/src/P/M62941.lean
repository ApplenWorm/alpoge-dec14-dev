module
public import P.M77528
public import P.M41487
public import P.M35514

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Module Polynomial w351061 w439130.V.w618655 w533159

def w750752 (Γ : Set ℂ) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = w900622 a b c) ∨
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def w998668 (b : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ) : Prop :=
  w166672 b S p ∨ ∃ Γ, w750752 Γ ∧ (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧
    w166672 b (S \ Γ) p

def w689432 {K : Type} [Field K] (α β γ δ z w : K) : K := α * (z * w) + β * z + γ * w + δ

def w583034 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℚ[X]), f.Separable → f.natDegree = 6 → (∀ k, w684569 g (f.coeff k)) →
    ∀ x y : ℚ, f.eval x = y ^ 2 → w684569 (G g) x

def w745541 : Prop :=
  ∀ G G', Lift G G' → w133961 → w379277 → w615954 G → w583034 G'

def w769024 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), w209991 S → 0 ∈ S → 1 ∈ S → ∀ w : Fin 5 → ℂ,
    Function.Injective w → (∀ j, w j ∈ S ∧ (w j).im ≠ 0 ∧ w024773 g (w j) 0 ∧
      w024773 g (w j) 1) → ∀ z ∈ S, z.im = 0 → w024773 (G g) z 0 ∧ w024773 (G g) z 1

def w521176 : Prop := ∀ G G', Lift G G' → w583034 G → w769024 G'

def w154865 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (u₀ u₁ z o : ℂ), u₀ ≠ u₁ → w024773 g u₀ u₁ → w024773 g z u₀ →
    w024773 g z u₁ → w024773 g o u₀ → w024773 g o u₁ → (∃ t : ℚ, dist z o = t) →
      w024773 (G g) z o

def w184508 : Prop := ∀ G G', Lift G G' → w154865 G'

def w047073 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), w209991 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    w506169 2 g (G g) S (w900622 a b c)

def w149098 : Prop := ∀ G G', Lift G G' → w769024 G → w047073 G'

def w026869 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ), w209991 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    w506169 3 g (G g) S (Metric.sphere c r)

def w196385 : Prop :=
  ∀ G G', Lift G G' → w154865 G → w047073 G → w026869 G'

def w157102 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (x : ι → F),
    Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i)

open scoped Classical in
def w676839 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (M : ℕ) (p : Fin M → F)
    (A B : F[X]), M ≤ g → (∀ i, ht (p i) ≤ g) → w499515 g A → w499515 g B →
      (∀ i, w826430 A B (p i) (τ (p i)) = 0) → ∀ z : F,
        (∀ i, ∃ q : ℚ, (z - p i) * τ (z - p i) = (q : F) ^ 2) → z ∉ w558453 τ p →
          w826430 A B z (τ z) ≠ 0 →
          w757555 (w558453 τ p) z ≤ ht z + ht (τ z) +
            ((∑ i, ht (z - p i)) + ht (w826430 A B z (τ z))) / 2 +
              ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, ht (z - ρ) + G g

def w300338 : Prop := ∀ G G', Lift G G' → w276216 → w676839 G'

def w842035 (G : ℕ → ℕ) : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), n ≤ g → A.natDegree ≤ n →
    B.natDegree ≤ n → w499515 g A → w499515 g B → ∀ z w : F,
      ht (w826430 A B z w) ≤ ht z + n * ht w + G g

def w986881 : Prop :=
  ∀ G G', Lift G G' → w157102 → w957452 → w842035 G'

def w029234 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], w436496 g F → w429915 F G g

def w582614 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F)
    (A B : F[X]), w436496 g F → w239507 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → A.natDegree ≤ 10 → B.natDegree ≤ 10 → w499515 g A →
      w499515 g B → (∀ i, w826430 A B (p i) (τ (p i)) = 0) →
        ∀ z ∈ T, w826430 A B z (τ z) ≠ 0 → ht z ≤ G g

def w439482 : Prop :=
  ∀ G G', Lift G G' → w029234 G → w676839 G → w842035 G →
    w582614 G'

def w538935 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x y : Fin 20 → F), (∀ i, ht (x i) ≤ g) →
    (∀ i, ht (y i) ≤ g) → ∃ A B : F[X], (A ≠ 0 ∨ B ≠ 0) ∧ A.natDegree ≤ 10 ∧ B.natDegree ≤ 10 ∧
      w499515 (G g) A ∧ w499515 (G g) B ∧ ∀ i, w826430 A B (x i) (y i) = 0

def w430384 : Prop := ∀ G G', Lift G G' → w657313 → w538935 G'

def w845404 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), w499515 g A →
    w499515 g B → IsCoprime A B → ∀ w : F, A.eval w ≠ 0 →
      (max A.natDegree B.natDegree : ℕ) * ht w ≤ ht (B.eval w / A.eval w) + G g

def w435353 : Prop :=
  ∀ G G', Lift G G' → w957452 → w819450 G → w845404 G'

def w061645 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (T : Set F) (p : Fin 20 → F),
    w436496 g F → w239507 τ T → Function.Injective p → (∀ i, p i ∈ T) →
      (∀ i, ht (p i) ≤ g) → (∀ z ∈ T, ht z ≤ G g) ∨ ∃ α β γ δ : F,
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) ∧
        (∃ e : Fin 3 ↪ Fin 20, ∀ k, w689432 α β γ δ (p (e k)) (τ (p (e k))) = 0) ∧
          ∀ z ∈ T, w689432 α β γ δ z (τ z) ≠ 0 → ht z ≤ G g

def w749800 : Prop :=
  ∀ G G', Lift G G' → w133961 → w538935 G → w582614 G →
    w845404 G → w878810 G → w995485 G → w061645 G'

def w590457 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (w : ℂ), w209991 S → 0 ∈ S → 1 ∈ S → w ∈ S →
    w.im ≠ 0 → w024773 g w 0 → w024773 g w 1 →
      ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
        w436496 (G g) F ∧ (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ S ⊆ Set.range φ ∧
          ∀ x, w024773 g (φ x) 0 → w024773 g (φ x) 1 → ht x ≤ G g

def w078527 : Prop := ∀ G G', Lift G G' → w379277 → w590457 G'

def w051332 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
    (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) → ∀ (b : ℕ) (x y : F), ht x ≤ b → ht y ≤ b →
      (∃ t : ℚ, dist (φ x) (φ y) = t) → w024773 (3 ^ (2 * b + 1)) (φ x) (φ y)

def w562013 : Prop := w379277 → w051332

def w140000 : Prop :=
  ∀ α β γ δ u₀ u₁ : ℂ, (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 ∨ δ ≠ 0) → u₀ ≠ u₁ →
    w689432 α β γ δ u₀ (starRingEnd ℂ u₀) = 0 → w689432 α β γ δ u₁ (starRingEnd ℂ u₁) = 0 →
      ∃ Γ, w750752 Γ ∧ ∀ u, w689432 α β γ δ u (starRingEnd ℂ u) = 0 → u ∈ Γ

def w258663 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), w209991 S → w118625 g S p →
    p 0 = 0 → p 1 = 1 → (p 2).im ≠ 0 → w998668 (G g) S p

def w677483 : Prop :=
  ∀ G G', Lift G G' → w051332 → w140000 → w590457 G →
    w061645 G → w258663 G'

def w257888 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), w209991 S → w118625 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} → w998668 (G g) S p

def w616306 : Prop := ∀ G G', Lift G G' → w258663 G → w257888 G'

def w815226 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), w209991 S → w118625 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, w750752 Γ ∧ (S \ Γ).encard ≤ 4) ∨ w166672 (G g) S p

def w391921 : Prop :=
  ∀ G G', Lift G G' → w154865 G → w047073 G → w026869 G →
    w257888 G → w815226 G'

def w903102 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set ℂ) (p : Fin 20 → ℂ), w209991 S → w118625 g S p →
    ¬ Collinear ℝ {p 0, p 1, p 2} →
      (∃ Γ, w750752 Γ ∧ (S \ Γ).encard ≤ 4 ∧ w166672 (G g) (S \ Γ) p) ∨
        w166672 (G g) S p

def w133719 : Prop :=
  ∀ G G', Lift G G' → w154865 G → w047073 G → w026869 G →
    w257888 G → w903102 G'

def w787996 : Prop := ∀ G, w903102 G → w733564 G

def w879492 : Prop :=
  ∀ G, (w047073 G → w246719 G) ∧ (w026869 G → w189150 G)

def w528626 : Prop :=
  ∀ G, (w257888 G → w314192 G) ∧
    (w815226 G → w740339 G)

def w848604 : Prop := ∀ G G', Lift G G' → w740339 G → w448471 G'

def w156741 : Prop :=
  ∀ G G', Lift G G' → w448471 G → w713028 G'

def w981022 : Prop :=
  ∀ G G', Lift G G' → w448471 G → w652593 G'

end w387988.w206840
