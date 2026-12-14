import P.M51731
import P.M07053

set_option autoImplicit false
noncomputable section
namespace w581521.w632733
open Matrix MvPolynomial
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473 w831040 w043453 w747304 w751762 w895720
open w964983 (v376252)

def w050716 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime → ∀ h ∉ P,
  zeroLocus ℂ P ⊆ closure {x ∈ zeroLocus ℂ P | eval x h ≠ 0}
def w696546 : Prop := ∀ (E B : Type) [TopologicalSpace E] [T2Space E] [TopologicalSpace B] [T2Space B] [LocallyConnectedSpace B]
  (p : E → B) (U : Set B) (G : Set (E → E)), Continuous p → IsOpen U → IsLocalHomeomorphOn p (p ⁻¹' U) →
  (∀ g ∈ G, Continuous g ∧ ∀ x, p (g x) = p x) →
  (∀ b ∈ U, ∃ K, IsCompact K ∧ ∀ᶠ b' in nhds b, ∀ x, p x = b' → ∃ g ∈ G, ∃ k ∈ K, x = g k) → IsCoveringMapOn p U
def w192061 : Prop := ∀ (R : Type) [CommRing R] (ι : R →+* ℂ) (d : R →+ ℂ), Function.Injective ι →
  (∀ a b, d (a * b) = ι a * d b + ι b * d a) → ∃ δ : Derivation ℚ ℂ ℂ, ∀ a, δ (ι a) = d a
def w129353 : Prop := ∀ (e r : ℕ) (Ω : Set (Fin e → ℂ)) (z : (Fin e → ℂ) → Fin r → ℂ), IsOpen Ω → DifferentiableOn ℂ z Ω →
  Dense {c : Fin e → Fin r → ℂ | ∀ v ∈ Ω, z v ≠ 0 → of c *ᵥ z v = 0 → ∀ ξ, of c *ᵥ fderiv ℂ z v ξ = 0 → ξ = 0}

section
variable (D : w063846) (β : Fin (v426578 D) → w295602 D.n ℂ)
def w131897 : Set (Fin (v426578 D) → ℂ) := {v | ∑ i, v i • β i ∈ D.co D.y₀ '' D.X}
def v749107 (v : Fin (v426578 D) → ℂ) : w295602 D.n ℝ := Function.invFunOn (D.co D.y₀) D.X (∑ i, v i • β i)
def w850611 (M w : ℕ) (s : w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ) (𝔇 : MvPolynomial (Fin (v426578 D + 1)) ℂ) (h : w295602 D.n ℝ → ℂ) : Prop := w053045 D β ∧
  (∃ m, D.w387038 M m h ∧ m + (w * (v426578 D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * v778588 D β s y
end
def w363655 : Prop := ∀ D : w063846, (∃ β, w053045 D β) ∧ Set.InjOn (D.co D.y₀) D.X ∧ ∀ β, w053045 D β → IsOpen (w131897 D β) ∧ Convex ℝ (w131897 D β) ∧
  Bornology.IsBounded (w131897 D β) ∧ ContinuousOn (v749107 D β) (w131897 D β) ∧
    ∃ cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ, ContinuousOn cd D.X ∧ ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
def w308928 : Prop := ∀ (D : w063846) β, w053045 D β → ∃ C : ℝ, ∀ φ : (Fin (v426578 D) → ℂ) → Fin (v426578 D) → ℂ,
  DifferentiableOn ℂ φ (Metric.ball 0 1) → Set.MapsTo φ (Metric.ball 0 1) (w131897 D β) →
    ‖(fderiv ℂ φ 0).det‖ ^ 2 ≤ C * v376252 D (v749107 D β (φ 0))
def w412175 : Prop := ∀ (D D' : w063846) α (N : ℕ) β β', D'.v463352 D α → (∀ i k, (α i k).den ∣ N) → 0 < N → w053045 D β → w053045 D' β' →
  Set.SurjOn (w039537 α) D'.X D.X ∧ ∃ (h : v426578 D' = v426578 D) (J : w295602 D'.n ℝ → Matrix (Fin (v426578 D')) (Fin (v426578 D')) ℂ),
    (∀ y ∈ D'.X, (J y).det ≠ 0) ∧ D'.w750543 (fun y => (J y).det) ∧ (∀ f, D.w750543 f → D'.w750543 (fun x => f (w039537 α x)) ∧ ∀ y ∈ D'.X, ∀ i,
      v592540 D' (β' i) (fun x => f (w039537 α x)) y = ∑ k, J y i k * v592540 D (β (k.cast h)) f (w039537 α y)) ∧ ∀ M k f, D.w387038 M k f →
        D'.w387038 (M * N ^ 2 * (w825663 D'.L ℤ).det.natAbs) k fun y => (J y).det ^ k * f (w039537 α y)
def w831040 : Prop := w625077 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → w156585 D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ (∃ h, w850611 D β M w s 𝔇 h) ∧
    ∃ d, d ≠ 0 ∧ w134706 ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ v441415 D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (v426578 D + 1) + 1) (fun y => d * (lam * v778588 D β s y ^ w)) s
def w926431 (S : w911996) : Prop := ∀ D₀, w926680.v782114 D₀ → ∀ n, ∃ (c : ℕ) (r : w063846 → ℕ → ℕ)
  (z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X M, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 0 < M → 3 ∣ M → M ≤ X →
  (∃ w, v200799 D M w (z D M) ((X + 2) ^ c) ∧ w381933 D M w ((S.C D).θ M) (z D M) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
    ∃ s 𝔇 β h, w289150 D (z D M) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ w850611 D β M w s 𝔇 h) ∧
  ∀ D' ι' M', v699051 D' → w748115 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
    ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) →
      ∃ j, D'.w750543 j ∧ v033979 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D M (w039537 α y)) (z D' M')
theorem w028774 (S : w911996) (h : w926431 S) : w926680.w926431 S := fun D₀ h₀ n => by
  obtain ⟨c, r, z, hz⟩ := h D₀ h₀ n
  refine ⟨c, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ w943557 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ w943557; ⟨s, 𝔇, h5⟩, h4⟩
def w683553 : Prop := w363655 → w193504
def w877642 : Prop := w363655 → w926680.w487890 → w193504 → w111948
def w765430 : Prop := w363655 → w193504 → w411425
def w198690 : Prop := w363655 → w412175 → w573373 → w365847 → w701412 → ∀ S, w275580 S
def w240612 : Prop := w006228 → w363655 → w926680.w487890 → w050716 → w696546 → w129353 → w831040
def w171460 : Prop := w006228 → w363655 → w926680.w487890 → w050716 → w192061 → w308928 → w412175 → w845065 → w395854 → w792960 → w119352 → w831040 → w957857
def w424917 : Prop := ∀ S, w363655 → w926680.w303248 → w926680.w176990 → w569026.w873392 → w926680.w486546 S → w275580 S → w111948 → w831040 → w957857 → w411425 → w926680.w999565 → w569026.w799556 → w569026.w557881 → w926431 S

end w581521.w632733
