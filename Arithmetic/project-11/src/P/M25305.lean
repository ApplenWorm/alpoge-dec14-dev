import P.M05258
import P.M66992

section

noncomputable section
namespace w403962.w820376.v625783
open Polynomial NumberField IsDedekindDomain w820376.w552837

def w506582 {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L] {d s : ℕ} (x₀ : F)
    (ψ : Fin s → (F →ₐ[ℚ] L)) (u : Fin s → Fin d → ℚ) : Matrix (Fin s) (Fin s) L :=
  Matrix.of fun a a' => ψ a' (w552837.v739766 x₀ (u a))

def w502028 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) : ℝ := by
  classical exact if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
              1 then 1 - 1 / (w759676.w481559 P (q : F) : ℝ) else 1

def w535821 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (x₀ : F) (c : ℚ)
  (u u' : Fin d → ℚ), w552837.v739766 x₀ (c • u + u') = (c : F) * w552837.v739766 x₀ u + w552837.v739766 x₀ u'

def w704996 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [CharZero L] (d s : ℕ)
    (x₀ : F)
  (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ),
  (w506582 x₀ ψ (C * v)).det = (C.det : L) * (w506582 x₀ ψ v).det

def w162977 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (q s : ℕ)
  (N : Matrix (Fin s) (Fin s) L) (β : Fin s → ℝ) (ℓ : Fin s → Fin s → ℝ), w759676.v367619 w q →
      (∀ a a', 0 ≤ ℓ a a') →
  (∀ a a', N a a' ≠ 0 → β a' - ℓ a a' ≤ w759676.w397832 w q (N a a')) → N.det ≠ 0 →
    ∑ a', β a' - ∑ a, ∑ a', ℓ a a' ≤ w759676.w397832 w q N.det

def w905965 : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

def w444210 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (ψ : F →ₐ[ℚ] L)
  (w : HeightOneSpectrum (𝓞 L)) (q d : ℕ) (x₀ : F) (u : Fin d → ℚ) (γ : Fin d → PowerSeries ℚ),
  Module.finrank ℚ F = d → w759676.v367619 w q → x₀ ≠ 0 → x₀ ≠ 1 → w650034 (w759676.w913974 d
      x₀) u γ →
      w552837.v739766 x₀ u ≠ 0 →
  let 𝒮 := w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, padicNorm q (w481404 (w759676.w913974 d x₀) u f) ≤ 1) →
    w759676.w173320 (w759676.w397832 w q) (ψ x₀) - d * (padicValNat q d.factorial +
        Real.logb q (4 * d * 4 ^ d)) ≤
      w759676.w397832 w q (ψ (w552837.v739766 x₀ u)) ∧
    (d < q → w759676.w173320 (w759676.w397832 w q) (ψ x₀) ≤ w759676.w397832
        w q (ψ (w552837.v739766 x₀ u))) ∧
    (d < q → ∀ ρ : ℚ, padicNorm q ρ ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.eval (w759676.w913974 d x₀) f ≠
        0 →
      padicNorm q (w481404 (w759676.w913974 d x₀) u f - ρ * padicValRat q
      (MvPolynomial.eval (w759676.w913974 d x₀) f)) < 1) → w.valuation L (ψ x₀) = 1 → ∀ P :
        HeightOneSpectrum (𝓞 F), (∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) →
            1 / (w759676.w481559 P (q : F) : ℝ) ≤ w759676.w397832 w q (ψ (w552837.v739766
                x₀ u)))

def w145273 {F ι : Type} [Field F] [NumberField F] (d s e : ℕ) (x₀ : F)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ)
    (V : Matrix (Fin s) ι ℚ) : Prop :=
  Module.finrank ℚ F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent ℚ v.row ∧
  (∀ c : Fin s → ℚ, ∃ γ, w650034 (w759676.w913974 d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
    MvPolynomial.eval (w759676.w913974 d x₀) f ≠ 0 → ∃ l, x l =
      (d.factorial : ℚ) ^ e * MvPolynomial.eval (w759676.w913974 d x₀) f ∧ ∀ b, V b l / x l =
          w481404 (w759676.w913974 d x₀) (v b) f

def w093904 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (P : Fin s → HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (q : ℕ)
  (C : Matrix (Fin s) (Fin s) ℚ),
  w145273 d s e x₀ v x V → w759676.v367619 w q → d < q →
      (∀ a' y, (P a').valuation F y < 1 ↔ w.valuation L (ψ a' y) < 1) →
  (w506582 x₀ ψ v).det ≠ 0 → C.det ≠ 0 → (∀ a, w868657 q x ((C * V) a)) →
    ∑ a', (w759676.w173320 (w759676.w397832 w q) (ψ a' x₀) - w502028 (P a') q x₀) ≤
        w759676.w397832 w q (w506582 x₀ ψ (C * v)).det

def w872300 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) (C : Matrix (Fin s) (Fin s) ℚ),
  w145273 d s e x₀ v x V → w759676.v367619 w q → (w506582 x₀ ψ v).det ≠ 0 → C.det ≠ 0 →
    (∀ a, w868657 q x ((C * V) a)) → ∑ a', w759676.w173320 (w759676.w397832 w q) (ψ
        a' x₀) - s *
      (1 + d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))) ≤
          w759676.w397832 w q (w506582 x₀ ψ (C * v)).det

def w453223 : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    (d s e : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ) (ψ : Fin s → (F →ₐ[ℚ] L))
  (τ : L →+* ℂ)
  (C : Matrix (Fin s) (Fin s) ℚ), w145273 d s e x₀ v x V → (w506582 x₀ ψ v).det ≠ 0 →
      C.det ≠ 0 →
  (∀ a l, |(C * V) a l / x l| ≤ 1) →
    ∑ a', w759676.w173320 (fun y => -Real.log ‖τ y‖) (ψ a' x₀) -
        (s * (d * Real.log (4 * d * 4 ^ d) + 2 * Real.log 2) + Real.log s.factorial) ≤
      -Real.log ‖τ (w506582 x₀ ψ (C * v)).det‖

def w157618 : Prop := ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F]
  (σ : F →ₐ[ℚ] L) (w : Nat.Primes → HeightOneSpectrum (𝓞 L)) (τ : L →+* ℂ) (x : F)
  (S : Finset Nat.Primes),
  (∀ q : Nat.Primes, w759676.v367619 (w q) q) → x ≠ 0 → x ≠ 1 →
  (∀ q ∉ S, ∀ g : L ≃ₐ[ℚ] L, (w q).valuation L (g (σ x)) = 1 ∧
    (w q).valuation L (1 - g (σ x)) = 1) → w351061.ht x - Real.log 2 ≤
      ((∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, w759676.w173320 (w759676.w397832 (w q) q) (g (σ
          x)) * Real.log (q : ℕ)) +
        ∑ᶠ g : L ≃ₐ[ℚ] L, w759676.w173320
            (fun y => -Real.log ‖τ y‖) (g (σ x))) / Nat.card (L ≃ₐ[ℚ] L)

def w637208 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L), Nonempty (Fin d ≃ (F →ₐ[ℚ] L))

def w562111 : Prop := w637208 → w203301 → w704996 → w093904 → w872300 →
  w453223 → w157618 → w759676.w914026 → w759676.w249676 → w759676.w193275 →
      w846818

def w916756 : Prop := w635145 → w535821 → w704996 → w444210 → w162977 → w093904
def w492667 : Prop := w535821 → w704996 → w444210 → w162977 → w872300
def w576681 : Prop := w704996 → w780319 → w905965 → w453223
def w998328 : Prop := w780319 → w444210
def w321638 : Prop := w759676.w914026 → w759676.w249676 → w759676.w384596 → w157618
def w836124 : Prop := w535821 → w704996

structure w921050 : Prop where
  linear : w535821
  mul : w836124
  order : w162977
  arch : w905965
  place : w998328
  w050328 : w916756
  w598983 : w492667
  infinity : w576681
  avg : w321638
  frame : w637208
  w464261 : w562111

theorem w780524 (s : w921050) (hP : w759676.w914026) (hC : w759676.w249676) (hH :
    w759676.w384596)
    (hR : w759676.w193275) :
    w903060 := fun hB hM hL =>
  have mul := s.mul s.linear
  have place := s.place hB
  s.w464261 s.frame hM mul (s.w050328 hL s.linear mul place s.order) (s.w598983 s.linear mul place s.order)
      (s.infinity mul hB s.arch)
    (s.avg hP hC hH) hP hC hR

end w403962.w820376.v625783
