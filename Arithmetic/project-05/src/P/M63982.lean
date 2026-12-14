import P.M68923

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module Height w408040.w064542

def w360828 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : v329938 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (w996693 : w420116 q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.w895947 ρ z → (∀ j, v864413 ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (w996708 fun k => w153806 (w563317 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).det
    let R := Fintype.card (w420116 q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (w544777 Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def w901996 : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : v329938 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.w895947 ρ z → (∀ j, v864413 ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ w836256 Λ z y +
        q * a / (N₀ + a * s.m) * (w913095 s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def w744216 : Prop :=
  w897731 → w319688 → w873072 → w835178 → w666986 → w259326 → w360828 →
    w739761 → w901996

def w209910 : Prop := w707857 → w901996 → v786994 → w913195 → v861911.w063824

end w439130.v861911.w063824
