module
public import P.M46543
public import P.M58566
public import P.M25666
public import P.M73365
public import P.M02613
public import P.M92487
public import P.M45006
public import P.M46087
public import P.M26661

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w197110 {p : ℕ} (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private lemma w690618 {p : ℕ} {ε : ZMod p} (hε : ε = 1 ∨ ε = -1)
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det = 1) : (ε • M)⁻¹ = ε • M⁻¹ := by
  have hu : IsUnit M.det := by rw [hM]; exact isUnit_one
  have w243958 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, w243958, one_smul, Matrix.nonsing_inv_mul _ hu]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem w200950
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : w478571 F L W₁ p ι ζ)
    (P₂ : w478571 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0)
    (h₁ : 0 < -w698702 v (w420111 W₁) ∧ -w698702 v (w420111 W₁) < p)
    (h₂ : 0 < -w698702 v (w420111 W₂) ∧ -w698702 v (w420111 W₂) < p)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((w698702 w y : ℝ) : WithTop ℝ))
    (κ : w012249 p →+* L) (hκ : ∀ z, ι (κ z) = z) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ (x₁ x₂ : Ω) (g₁ g₂ : SL(2, ℤ)),
      ν x₁ = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₁) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      ν x₂ = (((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₂) : ℤ) / p : ℝ) :
        WithTop ℝ) →
      w087859 P₁.e ν κ x₁ g₁ Λ' → w087859 P₂.e ν κ x₂ g₂ Λ' →
      ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
        ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
          w146322 ((algebraMap L Ω).comp κ) (fun a b' => ∑ i, ∑ i',
            m (g₂.1.map ((↑) : ℤ → ZMod p) * ψ * (g₁.1.map ((↑) : ℤ → ZMod p))⁻¹) i i' *
              β i a * β i' b') x₁ x₂ D) := by
  obtain ⟨c, -, hc⟩ := w543800
  obtain ⟨w542046, hB₁⟩ := w250037 w445303 w149453 hΔ₁ hp P₁ w626395 h₁.1 ν hν
    κ ((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₁) : ℤ) / p)
  obtain ⟨w220004, hB₂⟩ := w250037 w445303 w149453 w214667 hp P₂ w626395 h₂.1 ν hν
    κ ((w191320 (F := F) w : ℝ) * (-w698702 v (w420111 W₂) : ℤ) / p)
  obtain ⟨w638760, hJt⟩ := w480266 w144036 w445303 w513829 w376242 hΔ₁ w214667 hp P₁ P₂ hR ψ hψ ρ hρ hwv
    w626395 h₁ h₂ ν hν κ hκ hc (max Λ (max w542046 w220004))
  obtain ⟨Λ₁, hJ₁⟩ := w791794 w445303 w638893 w328628 w513829 hΔ₁ hp P₁ hwv w626395 h₁ ν hν κ hc w638760
  obtain ⟨Λ₂, w328581⟩ := w791794 w445303 w638893 w328628 w513829 w214667 hp P₂ hwv w626395 h₂ ν hν κ hc w638760
  refine ⟨max (max Λ₁ Λ₂) (max w542046 w220004), fun x₁ x₂ g₁ g₂ hx₁ hx₂ hm₁ hm₂ => ?_⟩
  obtain ⟨k₁, k₂, hk₁, hk₂, D₀, hD⟩ := hJt x₁ x₂ hx₁ hx₂
    (hJ₁ x₁ g₁ hx₁ (hm₁.mono (le_trans (le_max_left _ _) (le_max_left _ _))))
    (w328581 x₂ g₂ hx₂ (hm₂.mono (le_trans (le_max_right _ _) (le_max_left _ _))))
  obtain ⟨ε₁, hε₁, he₁⟩ := hB₁ x₁ g₁ k₁ hx₁
    (hm₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
    (hk₁.mono (le_trans (le_max_left _ _) (le_max_right _ _)))
  obtain ⟨ε₂, hε₂, he₂⟩ := hB₂ x₂ g₂ k₂ hx₂
    (hm₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    (hk₂.mono (le_trans (le_max_right _ _) (le_max_right _ _)))
  set G₁ := g₁.1.map ((↑) : ℤ → ZMod p) with hG₁
  set G₂ := g₂.1.map ((↑) : ℤ → ZMod p) with hG₂
  have hψ' : (G₂ * ψ * G₁⁻¹).det = t := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hG₁, hG₂, w197110,
      w197110, Ring.inverse_one, hψ, one_mul, mul_one]
  have w841431 : k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ =
      G₂ * ψ * G₁⁻¹ ∨
      k₂.1.map ((↑) : ℤ → ZMod p) * ψ * (k₁.1.map ((↑) : ℤ → ZMod p))⁻¹ = -(G₂ * ψ * G₁⁻¹) := by
    rw [he₁, he₂, w690618 (M := G₁) hε₁ (w197110 g₁)]
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left
      simp
    · right
      simp
    · right
      simp
    · left
      simp
  refine ⟨D₀, fun D w341762 => le_trans (WithTop.coe_le_coe.2 (le_max_left Λ (max w542046 w220004))) ?_⟩
  have hΛ := hD D w341762
  rcases w841431 with w841431 | w841431
  · rwa [w841431] at hΛ
  · rw [w841431] at hΛ
    simpa only [hR.w663069 hψ'] using hΛ

end w387988
