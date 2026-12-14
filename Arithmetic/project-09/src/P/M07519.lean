import P.M64548

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop)
def v556251 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def w989219 (W : Set A) : Prop :=
  v556251 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def v043199 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, w989219 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (v043199 X 𝓕 W)
def w316019 (W : Set A) : ℤ := (sInf {n | ∃ S, w060384 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def w061664 (V W : Set A) : Prop := w989219 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', w989219 X 𝓕 W' → W ⊂ W' → W' ⊆ V → w316019 X 𝓕 w060384 W < w316019 X 𝓕 w060384 W'
def w018698 (S V W : Set A) : Prop :=
  ∃ T, w060384 T ∧ T ⊆ S ∧ Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def w485932 : Prop := ∀ V, w989219 X 𝓕 V → {W | w061664 X 𝓕 w060384 V W}.Finite
def w912452 : Prop :=
  ∀ S V, w060384 S → w989219 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, w018698 X 𝓕 w060384 S V Q) ∧ ∀ W, w018698 X 𝓕 w060384 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def w755641 : Prop := (∀ S, w060384 S → w989219 X 𝓕 S) ∧
  ∀ W, w989219 X 𝓕 W → ∃ S, IsLeast {S | w060384 S ∧ W ⊆ S} S
structure w937705 : Prop where
  empty : v556251 X 𝓕 ∅
  union : ∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → v556251 X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, v556251 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (v043199 X 𝓕 X)
structure w003027 (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def w373349 (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def v609327 {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def w704162 (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev w357546 : Set (A → ℂ) := w704162 θ Set.univ
structure v827334 (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  w344779 : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, w478944 (θ τ) x
def v343061 (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def w255389 (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (v343061 θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def v246913 (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def v807956 (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ w704162 θ K, f p = 0 → f τ = 0}
def w174506 (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def v089376 (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ w478944 (fun i => σ (θ p i)) (θ p')
def v383889 (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, w989219 X (w357546 θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (w357546 θ) W ∧ ∀ τ ∈ W, dim X (w357546 θ) (sp τ) ≤ dim X (w357546 θ) (sp p) + dim X (w357546 θ) W
end
def w340002 : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def w047238 {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def w810372 {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def w348426 {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, w810372 P j}
def w071643 {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (w060384 : Set A → Prop) (sp : A → Set A) (w632472 : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : w060384 X
  sub : ∀ S, w060384 S → w989219 X (w357546 θ) S ∧ w174506 θ w340002 S
  least : ∀ p ∈ X, IsLeast {S | w060384 S ∧ p ∈ S} (sp p)
  w670872 : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', v089376 X θ σ p p' ∧ dim X (w357546 θ) (sp p') = dim X (w357546 θ) (sp p)
  fin : ∀ N, {S | w060384 S ∧ w632472 S N}.Finite
def w488888 (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, w047238 E d (θ p) → ∃ N ≤ c * d ^ k, w632472 (sp p) N
def v347552 : Prop := ∀ V, v556251 X (w357546 θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (w357546 θ) (sp p) = r ∧ ∃ N ≤ T, w632472 (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, w478944 (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, v383889 X θ sp V p
end

theorem w185112 (𝓕 : Set (w300491 g → ℂ)) : w810138.v556251 𝓕 = v556251 (w499241 g) 𝓕 := rfl
theorem w747855 (𝓕 : Set (w300491 g → ℂ)) : w810138.w989219 𝓕 = w989219 (w499241 g) 𝓕 := rfl
theorem w357818 (𝓕 : Set (w300491 g → ℂ)) : w810138.v043199 𝓕 = v043199 (w499241 g) 𝓕 := rfl
theorem v896824 (𝓕 : Set (w300491 g → ℂ)) : w810138.dim 𝓕 = dim (w499241 g) 𝓕 := rfl
theorem w957091 (𝓕 : Set (w300491 g → ℂ)) (Γ : Subgroup (w467740 g)) :
    w810138.w485932 𝓕 Γ = w485932 (w499241 g) 𝓕 (w733592 Γ) := rfl
theorem w932452 (𝓕 : Set (w300491 g → ℂ)) (Γ : Subgroup (w467740 g)) :
    w810138.w912452 𝓕 Γ = w912452 (w499241 g) 𝓕 (w733592 Γ) := rfl
theorem w847646 (M : ℕ) : (w500648 M : Set (w300491 g → ℂ)) = w357546 (w814753 M) := rfl
theorem w341202 (Γ : Subgroup (w467740 g)) : w059429 Γ = v609327 (fun γ : w467740 g => v089970 γ.1) Γ := rfl
theorem w973330 (E : Subfield ℂ) (M d : ℕ) (τ : w300491 g) : w810138.w047238 E M d τ = w047238 E d (w814753 M τ) := rfl

def w701412 : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def v575289 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ w348426 P ↔ ∃ j : Fin r → κ, w810372 P j) ∧ w348426 P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → w348426 P' < w348426 P) ∧
  ∀ h ∉ P, ∀ r, w348426 P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ w348426 P' = r
def w047994 : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (w071643 K x).IsPrime) ∧
  (∀ Q ∈ w071643 K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), w810372 (w071643 K x) j ↔ AlgebraicIndependent K (x ∘ j)
def w781405 : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def w410957 : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, w047238 E d fun c => σ i (x c)) ∧
      w047238 E d x ∧ ∀ i i', w478944 (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def w579015 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def w061655 : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → w047238 (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ w340002) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (w071643 w340002 x), eval x' G ≠ 0 ∧ w047238 ⊥ (e * d) x'

def w966260 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), w937705 X 𝓕 →
  (∀ Y Z, v556251 X 𝓕 Y → v556251 X 𝓕 Z → v556251 X 𝓕 (Y ∩ Z)) ∧
  (∀ W, v556251 X 𝓕 W → {Y | Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => w989219 X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, v556251 X 𝓕 Y) → v556251 X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, w989219 X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, w989219 X 𝓕 W → IsGreatest (v043199 X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', w989219 X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def v461021 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop),
  w937705 X 𝓕 → w755641 X 𝓕 w060384 → w485932 X 𝓕 w060384 → w912452 X 𝓕 w060384
def w975152 : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), w003027 X 𝓕 R →
  w003027 X 𝓕 (flip R) ∧ ∀ W, v556251 X 𝓕 W → v556251 X 𝓕 (w373349 R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ w373349 R W)) ∧
    w373349 (flip R) (w373349 R W) = W ∧ (w989219 X 𝓕 W → w989219 X 𝓕 (w373349 R W)) ∧
    v043199 X 𝓕 (w373349 R W) = v043199 X 𝓕 W
def w537396 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (w060384 w203621 : Set A → Prop), w937705 X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, v556251 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, v556251 X 𝓕 (a γ '' W)) →
  (∀ W, v556251 X 𝓕' W ↔ v556251 X 𝓕 W ∧ v609327 a Γ W = W) →
  (∀ S, w060384 S → ∀ γ ∈ Γ, w060384 (a γ '' S)) → (∀ S', w203621 S' ↔ ∃ S, w060384 S ∧ S' = v609327 a Γ S) → w755641 X 𝓕 w060384 →
  w937705 X 𝓕' ∧ (∀ W, w989219 X 𝓕 W → w989219 X 𝓕' (v609327 a Γ W)) ∧ v043199 X 𝓕' X = v043199 X 𝓕 X ∧
    w755641 X 𝓕' w203621 ∧ (w485932 X 𝓕 w060384 → w485932 X 𝓕' w203621)

def v952115 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, v827334 X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ w357546 θ, ∀ f' ∈ w357546 θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    w989219 X (w357546 θ) {τ ∈ X | ∀ f ∈ w357546 θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, w989219 X (w357546 θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (w255389 θ c₀ W).IsPrime ∧ v246913 X θ (w255389 θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ w255389 θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), w255389 θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ v246913 X θ P, θ τ c₀ ≠ 0 ∧ v343061 θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      w989219 X (w357546 θ) (v246913 X θ P) ∧ w255389 θ c₀ (v246913 X θ P) = P)
def w738794 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, v827334 X θ 𝒯 → w937705 X (w357546 θ) ∧
  ∀ W c₀, w989219 X (w357546 θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (w357546 θ) W = w348426 (w255389 θ c₀ W)
def w513889 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, v556251 X (w357546 θ) W → (∃ s : Finset ℂ, v556251 X (w704162 θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, w174506 θ K W → v556251 X (w704162 θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ w357546 θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, v343061 θ c₀ τ c ∈ K) →
    (∀ f ∈ w357546 θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → w174506 θ K W
def w260135 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, v827334 X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), w989219 X (w357546 θ) W → K.Countable → ∃ p ∈ W, W ⊆ v807956 X θ K p) ∧
  (w174506 θ w340002 X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, w989219 X (w357546 θ) (v807956 X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → w255389 θ c₀ (v807956 X θ K p) = w071643 K (v343061 θ c₀ p) ∧
      ∀ r, r ≤ dim X (w357546 θ) (v807956 X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (v343061 θ c₀ p ∘ j))
def w645496 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ,
  v827334 X θ 𝒯 → Spec X θ w060384 sp w632472 ζ → w755641 X (w357546 θ) w060384 ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, v807956 X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ v807956 X θ K p →
    w316019 X (w357546 θ) w060384 W = dim X (w357546 θ) (sp p) - dim X (w357546 θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → w003027 X (w357546 θ) (v089376 X θ σ) ∧ ∀ p p', v089376 X θ σ p p' →
    dim X (w357546 θ) (sp p') = dim X (w357546 θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      v807956 X θ K p' = v807956 X θ K p ∧ ∀ V, v556251 X (w704162 θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (v383889 X θ sp V p' → v383889 X θ sp V p)
def w239012 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ,
  v827334 X θ 𝒯 → Spec X θ w060384 sp w632472 ζ → w488888 X θ sp w632472 ⊥ →
    ∀ s : Finset ℂ, w488888 X θ sp w632472 (Subfield.closure (s : Set ℂ))
def w210908 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ,
  v827334 X θ 𝒯 → Spec X θ w060384 sp w632472 ζ → v347552 X θ sp w632472 → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  w488888 X θ sp w632472 E → ∀ V, v556251 X (w704162 θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (v343061 θ c₀ p c)) ∧ ¬ v383889 X θ sp V p ∧ S = sp p}.Finite
def w881752 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ,
  v827334 X θ 𝒯 → Spec X θ w060384 sp w632472 ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, v556251 X (w704162 θ K) V → ∀ p ∈ X, w061664 X (w357546 θ) w060384 V (v807956 X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (w357546 θ) (v807956 X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (v343061 θ c₀ p ∘ j) →
    ¬ v383889 X θ sp {τ ∈ V | ∀ i, θ τ (j i) = v343061 θ c₀ p (j i) * θ τ c₀} p
def w099475 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 w060384 sp w632472 ζ,
  v827334 X θ 𝒯 → Spec X θ w060384 sp w632472 ζ → w488888 X θ sp w632472 ⊥ → v347552 X θ sp w632472 → w485932 X (w357546 θ) w060384
end F

end w810138
