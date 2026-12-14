import P.M58304
import P.M17130
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w731722 : Prop := ∀ m : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  v827334 S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, w418758 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def w714730 : Prop := ∀ g M m : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → M ^ (2 * g) ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : v167553 g M m) t, v827334 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def w682842 : Prop := ∀ n q : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → n ≤ R₀ → q ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ w357067 T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ w250134.v957260 T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : w468798.w273579 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    w418758 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = w965520 (v132272 J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : w377109 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      w468798.w634623 (Q.P k) (w364621 fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[v436134 T] L) k, σ (b k) ≠ b k → ∃ x ∈ w377109 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * w059768 T J) ^ i
def w017449 : Prop := ∀ g M m n, v080436 g M → ∀ R₀ : ℕ, w299695.w524132 R₀ → w299695.w534818 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, w704127 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    w310941 I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = w364621 (fun i => val ev (T i)) ∧ v379739 p.2 = τ ∧ v405800 p.2 = τ' ∧ p.2.2 = S
def w721227 : Prop := ∀ g M m n, v080436 g M → ∀ R₀ : ℕ, w299695.w524132 R₀ → w299695.w534818 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 5 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → w310941 I c₀ T ξ Y J 𝒮 Γ ρ → w864335 c Y 𝒮
def w969687 : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → M ≤ R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : v893965 g L), v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.v364617 I c₀ l ξ →
  (∀ k, G.ζ k ∈ w455416 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ w455416 T ∧ 2 ^ g * N * G.U' a ∈ w455416 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (v436134 T) (Set.range x) ∧ ∀ i, w357067 T (x i) (X ^ c) (2 ^ X ^ c)
def w455825 : Prop := ∀ g M m n, v080436 g M → ∀ R₀ : ℕ, w299695.w524132 R₀ → w299695.w534818 g M R₀ → m ≤ R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : v167553 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : v893965 g L), v827334 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.v364617 I c₀ l ξ →
  FiniteDimensional (v436134 T) (G.K T ξ) ∧ Module.finrank (v436134 T) (G.K T ξ) ≤ (X + l) ^ c

end w810138.w527224
