import P.M40889

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def la (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := v132842 D a i j / (a i * a j)

def w003916 (D : Derivation K F F) (a : Fin 4 → F) (w450000 : K) (w456816 : Fin 4 → K) (w : Valuation F Γ) : Prop :=
  ∀ i j, w (a i) = n746359 w a → w (a j) = n746359 w a →
    w (la D a i j / algebraMap K F w450000 - algebraMap K F (w456816 j - w456816 i)) < 1
end

def w956795.v132881 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ), w 2 < 1 → w376741.w897359 D b → w376741.e721402 w b < 1 →
  (w376741.e721402 w b * f670928 D w b) ^ 2 ≤ X → w376741.w153357 D w b * f670928 D w b ≤ X → w376741.w130820 D w δ b < X →
  w376741.w544947 D w δ b 2 ^ 2 < X ∧ w376741.w153357 D w b * f670928 D w b < X

def w956795.w047994 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → w376741.w897359 D a →
  w376741.v426013 D w δ a ζ X → (∀ q, ¬ w376741.e721402 w (w376741.v157470 a ζ q) < 1) ∧ f670928 D w a ^ 2 ≤ X

def w956795.w260135 : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (X : Γ), w 2 < 1 → ζ ^ 8 = -1 → w376741.w897359 D a →
  w376741.v426013 D w δ a ζ X → (∀ i, w (a i) = n746359 w a) →
  w376741.w874362 D w δ a ≤ f670928 D w a ∧ f670928 D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X

def w956795.w767388 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : v895175 2 K F D) (G : Finset F), (0 : F) ∉ G → Nonempty S.Dir →
  ∃ d, ∀ g ∈ G, w875373 (S.w d g) = 0

def w956795.w254876 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (w450000 : K),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → w376741.w897359 D a → w376741.w103961 K a → v468383 K S.w579066 → Nonempty S.Dir →
  (∀ d, w376741.v426013 D (S.w d) (S.δ d) a (algebraMap K F ζ) X) → S.w579066 (algebraMap K F w450000) ^ 2 = X →
  ∃ w456816 : Fin 4 → K, w456816 3 = 0 ∧ w456816 0 = w456816 1 + w456816 2 ∧ (∀ i, ‖w456816 i‖ ≤ 1) ∧
    w003916 D a w450000 w456816 S.w579066 ∧ ∀ d, w003916 D a w450000 w456816 (S.w d)

def w956795.w741896 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : K) (X : Γ) (w450000 : K)
  (w456816 : Fin 4 → K), ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → w376741.w897359 D a → w376741.w103961 K a → v468383 K S.w579066 →
  Nonempty S.Dir → (∀ d, w376741.v426013 D (S.w d) (S.δ d) a (algebraMap K F ζ) X) →
  S.w579066 (algebraMap K F w450000) ^ 2 = X → w456816 3 = 0 → w456816 0 = w456816 1 + w456816 2 → (∀ i, ‖w456816 i‖ ≤ 1) →
  w003916 D a w450000 w456816 S.w579066 → (∀ d, w003916 D a w450000 w456816 (S.w d)) →
  (∃ w ∈ v878938 K (a 1 / a 3), S.w579066.IsEquiv w) →
  ‖w456816 1‖ = 1 ∧ (∀ i, S.w579066 (a i) = n746359 S.w579066 a) ∧
  (∀ i j, S.w579066 (v132842 D a i j / a 3 ^ 2) ≤ S.w579066 (algebraMap K F (w450000 * w456816 1))) ∧
  S.w579066 (v132842 D a 2 0 / (a 3 ^ 2 * algebraMap K F (w450000 * w456816 1)) - a 0 / a 3 * (a 2 / a 3)) < 1 ∧
  ∀ v : K, v ^ 8 = w456816 2 / w456816 1 → ‖v‖ = 1 ∧ ‖v - 1‖ = 1 ∧
    S.w579066 (a 2 / a 3 - 1 - algebraMap K F v * (1 + a 1 / a 3)) < 1 ∧
    S.w579066 (a 0 / a 3 - a 1 / a 3 - algebraMap K F v * (1 + a 1 / a 3)) < 1

end w439130.w208215
