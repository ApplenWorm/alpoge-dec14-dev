module
public import P.M48323
public import P.M58228

@[expose] public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial

def w200254 : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, v732650 ρ z (y j)) →
    ∀ j, v732650 ρ z (∑ k, G j k • y k + c j • z)

def w413161 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : v329938 ρ), s.w504273 g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ w524712 F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, v732650 ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → w078202 z y ≠ 0 →
        ∃ w996693 : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (w459914 τ fun k => w153806 (w043340 s z y b) (w352313 z y) (w996693 k).1 (w996693 k).2).det ≠ 0

def w053367 : Prop :=
  w613989 → w301606 → w193435 → w777601 → w666986 → w713189 → w076309 →
    w413161

def w360828 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : v329938 ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    w524712 F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (w996693 : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, v732650 ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → w078202 z y ≠ 0 →
      v (w459914 τ fun k => w153806 (w043340 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * w438239 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (w078202 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (w459914 τ fun k => w153806 (w043340 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (w438239 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (w078202 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def w713184 : Prop :=
  w199437 → w200254 → w492136 → w193435 → w777601 → w122972 → w680961 →
    w269102 → w360828

def w769771 : Prop :=
  w413161 → w360828 → w206330 → w705463 → w355689

end w439130.w408040.w064542
