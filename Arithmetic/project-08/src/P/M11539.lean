module
public import P.M52362

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module w439130.V Finset

structure w645814 (R M : Type) [CommRing R] [Algebra ℚ R] where
  V : (M → ℤ) → ℝ → Submodule ℚ R
  mono : ∀ α ρ ρ', ρ ≤ ρ' → V α ρ ≤ V α ρ'
  one_mem : 1 ∈ V 0 0
  mul_mem : ∀ α β ρ ρ' a b, a ∈ V α ρ → b ∈ V β ρ' → a * b ∈ V (α + β) (ρ + ρ')

section Defs
variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : w645814 R M)

def w645814.Poly {J : Type} (wt : J → M → ℤ) (H : MvPolynomial J R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ β : J →₀ ℕ, H.coeff β ∈ S.V (α + β.sum fun j n => n • wt j) ρ

def w645814.v754175 (s : ℕ) (f : PowerSeries R) (α : M → ℤ) (ρ : ℝ) : Prop :=
  ∀ m : ℕ, PowerSeries.coeff m f ∈ S.V α (ρ + m / s)

def w578634 {A J : Type} [Fintype J] (v : J → A → R) (H : MvPolynomial A R) : MvPolynomial J R :=
  MvPolynomial.aeval (fun a => ∑ j, MvPolynomial.C (v j a) * MvPolynomial.X j) H

def w167561 (a : ℕ → R) (D : ℕ) : R := (Matrix.of fun i j : Fin D => a (i + j + 1)).det

def w968657 (a : R) : PowerSeries R := PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • a ^ m

def w827274 (a : R) (n : ℕ) : PowerSeries R := PowerSeries.monomial n (((n.factorial : ℚ)⁻¹) • a ^ n)

structure w909978 [Fintype M] (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R)
    (γ χ : M → ℕ → PowerSeries R) : Prop where
  const : PowerSeries.constantCoeff κ = 1
  principal : ∀ n i k, PowerSeries.X ^ n ∣ γ i k - ∑ j ∈ range n, χ i j * w827274 (c i) (k + 1 + j)
  regular : ∀ n i j, PowerSeries.X ^ n ∣ (if j = 0 then κ else 0) +
    ∑ l, ∑ k ∈ range n, γ l k * PowerSeries.C (A l k i j) - ∑ e ∈ range n, χ i (j + e) * w827274 (c i) e
end Defs

structure w528823 {L A : Type} [Field L] (W : Submodule L (A → L)) (n : ℕ) (ℋ : Finset (MvPolynomial A L)) : Prop where
  homogeneous : ∀ H ∈ ℋ, H.IsHomogeneous n
  invariant : ∀ H ∈ ℋ, ∀ w ∈ W, MvPolynomial.aeval (fun a => MvPolynomial.X a + MvPolynomial.C (w a)) H = H
  zeros : ∀ y : A → AlgebraicClosure L, (∀ H ∈ ℋ, MvPolynomial.aeval y H = 0) →
    y ∈ Submodule.span (AlgebraicClosure L) ((fun w a => algebraMap L (AlgebraicClosure L) (w a)) '' (W : Set (A → L)))

def w709938 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : w645814 R M) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ),
  (∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j)) → Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i))

def w849874 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : w645814 R M) (J : Type) (wt : J → M → ℤ),
  ∃ S' : w645814 (MvPolynomial J R) M, ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ

def w835728 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : w645814 R M) (s : ℕ),
  ∃ S' : w645814 (PowerSeries R) M, ∀ α ρ f, f ∈ S'.V α ρ ↔ S.v754175 s f α ρ

def v873513 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] [Fintype M] [DecidableEq M] (S : w645814 R M)
  (c : M → R) (A : M → ℕ → M → ℕ → R) (κ : PowerSeries R) (γ χ : M → ℕ → PowerSeries R) (ρ s n : ℕ), 0 < s →
  w909978 c A κ γ χ → (∀ i, c i ∈ S.V (Pi.single i (-1)) 0) →
  (∀ (l : M) (k : ℕ) (i : M) (j : ℕ), A l k i j ∈ S.V (Pi.single l (k + 1 : ℤ) + Pi.single i (j : ℤ)) ρ) →
    ∃ (θ : PowerSeries R) (δ : M → ℕ → PowerSeries R), PowerSeries.constantCoeff θ = 1 ∧
      S.v754175 s θ 0 (Fintype.card M * ρ ^ 2 * s) ∧ ∀ (l : M) (k : ℕ), k < n →
        S.v754175 s (δ l k) (Pi.single l (-(k + 1) : ℤ)) (Fintype.card M * ρ ^ 2 * s) ∧
          PowerSeries.X ^ n ∣ θ * γ l k - κ * δ l k

def w243077 : Prop := ∀ (R M : Type) [CommRing R] [Algebra ℚ R] (S : w645814 R M) (s D : ℕ) (ρ : ℝ)
  (f P Q : PowerSeries R), PowerSeries.constantCoeff Q = 1 → PowerSeries.X ^ (2 * D) ∣ Q * f - P →
  S.v754175 s P 0 ρ → S.v754175 s Q 0 ρ →
    w167561 (fun m => PowerSeries.coeff m f) D ∈ S.V 0 (2 * D * (ρ + 2 * D / s))

def v957773 : Prop := ∀ (L : Type) [Field L] (f : PowerSeries L) (D₀ : ℕ),
  (∀ D, D₀ ≤ D → (Matrix.of fun i j : Fin D => PowerSeries.coeff (i + j + 1) f).det = 0) →
    ∃ P Q : Polynomial L, Q ≠ 0 ∧ (Q : PowerSeries L) * f = P

def w989958 : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (D : Derivation ℚ R R) (ι : Type) [Fintype ι]
  [DecidableEq ι] (Y Z : Matrix ι ι R), Z.map D = Y * Z → D Z.det = Y.trace * Z.det

def w939783 : Prop := ∀ (L A J : Type) [Field L] [Fintype A] (H : J → MvPolynomial A L) (e : J → ℕ),
  (∀ j, 0 < e j ∧ (H j).IsHomogeneous (e j)) →
  (∀ y : A → AlgebraicClosure L, (∀ j, MvPolynomial.aeval y (H j) = 0) → y = 0) →
    ∃ (n : ℕ) (ℋ : Finset (MvPolynomial A L)), 0 < n ∧ w528823 ⊥ n ℋ ∧ ∀ G ∈ ℋ, ∃ j a, e j * a = n ∧ G = H j ^ a

def w506806 : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] (W : Submodule L (A → L)) (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : A → L), w528823 W n ℋ → v ∉ W →
    ∃ w245713, w528823 (W ⊔ Submodule.span L {v}) (n ^ 2) w245713 ∧
      ∀ (M J : Type) [Fintype J] (S : w645814 L M) (wt : J → M → ℤ) (u : J → A → L) (j : J) (α : M → ℤ) (ρ : ℝ),
        u j = v → (∀ H ∈ ℋ, S.Poly wt (w578634 u H) α ρ) →
          ∀ H ∈ w245713, S.Poly wt (w578634 u H) ((2 * n) • α + n ^ 2 • wt j) (2 * n * ρ)

def w530654 : Prop := ∀ (L A : Type) [Field L] [CharZero L] [Fintype A] [DecidableEq A] (n : ℕ)
  (ℋ : Finset (MvPolynomial A L)) (v : Basis A L (A → L)) (a : A), 0 < n → w528823 ⊥ n ℋ →
    ∃ (c : L) (m : ℕ) (e : A → ℕ), c ≠ 0 ∧ 0 < m ∧ (∀ b, e b ≤ 2 ^ Fintype.card A * m) ∧
      ∀ (M J : Type) [Fintype J] (S : w645814 L M) (wt : J → M → ℤ) (u : J → A → L) (j : A → J) (η : ℝ),
        0 ≤ η → (∀ b, u (j b) = v b) → (∀ H ∈ ℋ, S.Poly wt (w578634 u H) 0 (η * n)) →
          ∀ i, c * v.repr (u i) a ^ m ∈ S.V (∑ b, e b • wt (j b) + m • wt i) (2 ^ Fintype.card A * η * m)

def w264127 : Prop := ∀ (L M : Type) [Field L] [CharZero L] [Fintype M] (𝒢 : Set (L × (M → ℤ) × ℝ)) (y : L)
  (α : M → ℤ) (ρ : ℝ), (∀ S : w645814 L M, (∀ g ∈ 𝒢, g.1 ∈ S.V g.2.1 g.2.2) → y ∈ S.V α ρ) →
    ∃ (w862875 : Finset (L × (M → ℤ) × ℝ)) (Γ : Finset L) (N : ℕ), ↑w862875 ⊆ 𝒢 ∧ 0 < N ∧
      ∀ (F : Type) [Field F] (z : v294081 L F), (∀ g ∈ Γ, g ∈ z.A) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν : ℝ),
        (∀ i, 0 < μ i) → 1 ≤ ν → (∀ g ∈ w862875, w (z.val g.1) ≤ (∏ i, μ i ^ g.2.1 i) * ν ^ g.2.2) →
          w (N * z.val y) ≤ N ^ 2 * ((∏ i, μ i ^ α i) * ν ^ ρ) ∧
            (IsNonarchimedean w → w (N * z.val y) ≤ (∏ i, μ i ^ α i) * ν ^ ρ)

def w795146 : Prop := w709938 → w835728 → v873513
def w233222 : Prop := w709938 → w243077
def w882396 : Prop := w709938 → w849874 → w506806
def w749123 : Prop := w506806 → w530654

end w387988.w897473
