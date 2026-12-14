module
public import P.M11539
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module Finset w439130.V.w618655

structure v100803 (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) where
  V : (M → ℤ) → ℝ → ℕ → Set R
  mono : ∀ α ρ ρ' l l', ρ ≤ ρ' → l ≤ l' → V α ρ l ⊆ V α ρ' l'
  zero_mem : ∀ α ρ l, 0 ∈ V α ρ l
  one_mem : 1 ∈ V 0 0 0
  neg_mem : ∀ α ρ l a, a ∈ V α ρ l → -a ∈ V α ρ l
  add_mem : ∀ α ρ l a b, a ∈ V α ρ l → b ∈ V α ρ l → a + b ∈ V α ρ (l + 1)
  mul_mem : ∀ α β ρ ρ' l l' a b, a ∈ V α ρ l → b ∈ V β ρ' l' → a * b ∈ V (α + β) (ρ + ρ') (l + l')
  inv_mem : ∀ j : ℕ, j ≤ L → algebraMap ℚ R (j : ℚ)⁻¹ ∈ V 0 0 1

def w759989 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) (S : v100803 R M L),
  (∀ (ι : Type) (s : Finset ι) (f : ι → R) α ρ l k, s.card ≤ 2 ^ k → (∀ i ∈ s, f i ∈ S.V α ρ l) →
    ∑ i ∈ s, f i ∈ S.V α ρ (l + k)) ∧ (∀ (m : ℤ) k, m.natAbs ≤ 2 ^ k → (m : R) ∈ S.V 0 0 k) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ) (l : ℕ),
    (∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j) l) →
      Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i)) (Fintype.card ι * (l + Fintype.card ι))

def w444302 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) (S : v100803 R M L)
  (J : Type) (wt : J → M → ℤ) (w364621 : J → ℝ), ∃ S' : v100803 (MvPolynomial J R) M L,
    (∀ α ρ l a, a ∈ S.V α ρ l → MvPolynomial.C a ∈ S'.V α ρ l) ∧
    (∀ j, MvPolynomial.X j ∈ S'.V (-wt j) (-w364621 j) 0) ∧
    (∀ α ρ l n H, (∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) (ρ + β.sum fun j k => k * w364621 j) l) →
      H.support.card ≤ 2 ^ n → H ∈ S'.V α ρ (l + n)) ∧
    ∀ α ρ l H, H ∈ S'.V α ρ l →
      ∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j k => k • wt j) (ρ + β.sum fun j k => k * w364621 j) l

def w686181 (G : ℕ → ℕ) : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [Fintype M] [DecidableEq M] (g n : ℕ)
  (S : v100803 R M (2 * n)) (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R)
  (s : ℕ), 0 < s → Fintype.card M + n ≤ g → w909978 c A κ γ χ → (∀ i, c i ∈ S.V (Pi.single i (-1)) 0 0) →
  (∀ (l : M) (k : ℕ) (i : M) (j : ℕ), k < n → j < n → A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) 6 g) →
    ∃ (θ : PowerSeries R) (δ : M → ℕ → PowerSeries R), PowerSeries.constantCoeff θ = 1 ∧
      (∀ m : ℕ, m < n → PowerSeries.coeff m θ ∈ S.V 0 (36 * Fintype.card M * s + m / s) (G g)) ∧ ∀ (l : M) (k : ℕ), k < n →
        (∀ m : ℕ, m < n → PowerSeries.coeff m (δ l k) ∈
          S.V (Pi.single l (-(k + 1) : ℤ)) (36 * Fintype.card M * s + m / s) (G g)) ∧
          PowerSeries.X ^ n ∣ θ * γ l k - κ * δ l k

def w015956 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (L : ℕ) (S : v100803 R M L) (D l : ℕ) (ρ : ℝ)
  (f P Q : PowerSeries R), PowerSeries.constantCoeff Q = 1 → PowerSeries.X ^ (2 * D) ∣ Q * f - P →
  (∀ m < 2 * D, PowerSeries.coeff m P ∈ S.V 0 ρ l ∧ PowerSeries.coeff m Q ∈ S.V 0 ρ l) →
    w167561 (fun m => PowerSeries.coeff m f) D ∈ S.V 0 (2 * D * ρ) (2 * D * (l + 2 * D))

def w953679 : Prop := ∀ (L : Type) [Field L] (f : PowerSeries L) (D₀ D₁ : ℕ), D₀ ≤ D₁ →
  (∀ D, D₀ ≤ D → D ≤ D₁ → (Matrix.of fun i j : Fin D => PowerSeries.coeff (i + j + 1) f).det = 0) →
    ∃ P Q : Polynomial L, Q.coeff 0 = 1 ∧ P.natDegree ≤ D₀ ∧ Q.natDegree ≤ D₀ ∧
      PowerSeries.X ^ D₁ ∣ (Q : PowerSeries L) * f - (P : PowerSeries L)

def w462909 (G : ℕ → ℕ) : Prop := ∀ (F A : Type) [Field F] [CharZero F] [Fintype A] [DecidableEq A] (n g : ℕ)
  (ℋ : Finset (MvPolynomial A F)) (v : Basis A F (A → F)) (a : A), 0 < n → w528823 ⊥ n ℋ →
  n + ℋ.card + Fintype.card A ≤ g → ∃ (c : F) (m : ℕ) (e : A → ℕ), c ≠ 0 ∧ 0 < m ∧
    (∀ b, e b ≤ 2 ^ Fintype.card A * m) ∧ ∀ (M J : Type) [Fintype J] (L : ℕ) (S : v100803 F M L) (wt : J → M → ℤ)
      (u : J → A → F) (j : A → J) (η : ℝ), 0 ≤ η → Fintype.card J ≤ g → (∀ b, u (j b) = v b) →
        (∀ H ∈ ℋ, ∀ β : J →₀ ℕ, (w578634 u H).coeff β ∈ S.V (β.sum fun i k => k • wt i) (η * n) g) →
          ∀ i, c * v.repr (u i) a ^ m ∈ S.V (∑ b, e b • wt (j b) + m • wt i) (2 ^ Fintype.card A * η * m) (G g)

def w203728 : Prop := w759989 → w444302
def w189193 : Prop := w759989 → w444302 → ∀ G G' : ℕ → ℕ, Lift G G' → w686181 G'
def w796320 : Prop := w759989 → w015956
def w537077 : Prop := w648276 → w759989 → w444302 → ∀ G G' : ℕ → ℕ, v383889 1 G G' → w462909 G'

end w387988.w897473
