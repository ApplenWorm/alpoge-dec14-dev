import P.M58304
import P.M45247
set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open MvPolynomial

def w088562 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ w299695.E 3 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
  2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
    (ev : w377109 T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ v827334 S X (X ^ C) T ξ ev N
def w770768 : Prop := ∀ m C : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → m ≤ R₀ → C ≤ R₀ → ∃ C' : ℕ, C' ≤ w299695.E 5 R₀ ∧
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (i₀ : Fin m)
  (P : ℕ), S i₀ ≠ 0 → 2 ≤ P →
  (∃ (G : ℤ) (Q : MvPolynomial (Fin m) ℤ), G ≠ 0 ∧ |G| ≤ 2 ^ P ^ C' ∧ (G : F) = S i₀ * aeval S Q) ∨
  ∃ (n X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
    (ev : w377109 T →+* F) (N : ℕ), n < m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ v827334 S X (X ^ C) T ξ ev N ∧
    ∃ Q : MvPolynomial (Fin m) ℤ, w418758 Q X (2 ^ X) ∧ T 0 = ξ i₀ * aeval ξ Q
def w104907 : Prop := ∀ R₀ : ℕ, w299695.w524132 R₀ → ∃ c : ℕ, c ≤ w299695.E 0 R₀ ∧
  ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (δ : Derivation ℤ L L) (i₀ : σ), δ (T i₀) = T i₀ → (∀ i, i ≠ i₀ → δ (T i) = 0) →
  ∀ (u : L) (X : ℕ) (q : MvPolynomial (Option σ) ℤ) (Λ : Finset (ℕ × ℕ)), 2 ≤ X → w357067 T u X (2 ^ X) → v957260 T u ≤ X →
    w418758 q X (2 ^ X) → Λ.card ≤ X → (∀ p ∈ Λ, p.1 ≤ X ∧ p.2 ≤ X) →
    w357067 T (w301269 T u ^ (2 * Λ.card) * w026565 δ Λ (aeval (fun o : Option σ => o.elim u T) q)) (X ^ c) (2 ^ X ^ c)
def w383571 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (x : κ → L) (X₂ C D₀ M N₀ : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ) (O : ValuationSubring L)
    (w216463 : IntermediateField (v436134 T) L) (B : Finset (w216463 →ₐ[v436134 T] L)),
    w216463 = IntermediateField.adjoin (v436134 T) (Set.range x) → Module.finrank (v436134 T) w216463 = N₀ → Fintype.card κ ≤ 2 ^ X₂ →
    (∀ i, w357067 T (x i) X₂ (2 ^ X₂)) → ¬ X 0 ∣ J → J.totalDegree ≤ C →
    v405171 T w216463 (T 0 * aeval T J) → Over (w059768 T) (X 0) O → v795985 O B →
    M * B.card * ((n + 1) * D₀ + 2 * N₀ * X₂ + (C + 1) * M + 1) ^ n < N₀ * D₀ ^ (n + 1) →
    ∃ ψ : w216463, ψ ≠ 0 ∧ w357067 T (ψ : L) ((n + 1) * D₀ + 2 * N₀ * X₂) (2 ^ (X₂ + N₀ + D₀ + M + 2) ^ c) ∧
      ∀ ι ∈ B, O.valuation (ι ψ) ≤ O.valuation (T 0) ^ M

end w810138.w250134
