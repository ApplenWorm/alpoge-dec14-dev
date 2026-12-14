module
public import P.M25666

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

noncomputable def w807012 (p : ℕ) (Λ : PeriodPair) (v : Fin 2 → ZMod p) : ℂ :=
  (((v 0).val : ℂ) * Λ.ω₂ - ((v 1).val : ℂ) * Λ.ω₁) / p

private noncomputable def w934171 (L L' : PeriodPair) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨a * l, (h _).2 (by rw [inv_mul_cancel_left₀ ha]; exact l.2)⟩
  invFun l := ⟨a⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ ha _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ ha _)

private lemma w199813 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (n : ℕ) :
    L'.G n = (a ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (w934171 L L' ha h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((a * l : ℂ) ^ n)⁻¹ = (a ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma w992072 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (a * z) = (a ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (w934171 L L' ha h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (a * z - a * l) ^ 2 - 1 / (a * l) ^ 2 = (a ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma w931065 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.1 Λ.indep 0 1 (by simp [h])
  exact one_ne_zero this.2

private lemma w903935 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (z : ℂ) : z ∈ Λ.lattice ↔ Λ.ω₂⁻¹ * z ∈ (w177084 τ).lattice := by
  have ha := w931065 Λ
  have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
  simp only [PeriodPair.mem_lattice, w177084, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hω]
    field_simp
    ring
  · rintro ⟨m, n, hmn⟩
    refine ⟨n, m, ?_⟩
    rw [hω, ← mul_inv_cancel_left₀ ha z, ← hmn]
    ring

private lemma w661844 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.g₂ = (Λ.ω₂ ^ 4)⁻¹ * (w177084 τ).g₂ ∧ Λ.g₃ = (Λ.ω₂ ^ 6)⁻¹ * (w177084 τ).g₃ := by
  have ha := w931065 Λ
  have h := w903935 hτ
  constructor
  · rw [PeriodPair.g₂, PeriodPair.g₂, w199813 ha h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, w199813 ha h]
    ring

private lemma w637221 {X Y X' Y' c : ℂ} (hc : c ≠ 0) (hX : X' = c * X)
    (hY : Y' = c * Y) : X / Y = X' / Y' := by
  rw [hX, hY, mul_div_mul_left _ _ hc]

theorem w811322 (p : ℕ) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (v : Fin 2 → ZMod p) :
    w709496 0 p v τ = 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP (w807012 p Λ v) /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      w709496 1 p v τ = (12 * Λ.g₂) ^ 2 * Λ.weierstrassP (w807012 p Λ v) ^ 2 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      w709496 2 p v τ = 216 * Λ.g₃ * Λ.weierstrassP (w807012 p Λ v) ^ 3 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have ha := w931065 Λ
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  obtain ⟨h₂, h₃⟩ := w661844 hτ
  have hx : Λ.weierstrassP (w807012 p Λ v) = (Λ.ω₂ ^ 2)⁻¹ * w102959 p v τ := by
    have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
    have hP : w807012 p Λ v = Λ.ω₂ * w030968 p v τ := by
      rw [w807012, w030968, hω]
      ring
    rw [hP, w992072 ha (w903935 hτ)]
    rfl
  rw [h₂, h₃, hx]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine w637221 hc ?_ ?_ <;>
    simp only [w062041, w235363, w325411] <;>
    ring

theorem w068197 (w513829 : w207341) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    w949631 τ = (12 * Λ.g₂) ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (w931065 Λ))
  obtain ⟨h₂, h₃⟩ := w661844 hτ
  rw [← w513829 τ, w383786, w062041, w235363, w325411, h₂, h₃]
  refine w637221 hc ?_ ?_ <;> ring

end w387988
