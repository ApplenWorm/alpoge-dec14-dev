import P.M48317
import P.M71966
import P.M52151
set_option autoImplicit false

noncomputable section
namespace w249175
open w217432 w242173.K w123946 Module NumberField w595962 w595962.v274497
open w439130.w611278 (w864268 w219925)
open w439130.w611278.v274497 (v748001 w847327 w581457 v720516 v929462 w822559 w716735)
def v836415 (G : ℕ) : ℕ := 4 * (w100696 G 4).factorial
def w337352 : Prop := ∀ [Algebra Q ℂ] (K L : w186652) [NumberField K] [NumberField L] (A : w864268 K) (W ι : Type) [AddCommGroup W]
  [Fintype ι] (G δ n : ℕ), v748001 A L W ι G δ n → A.dim ≠ 0 → ∀ (m : w219925 K A.v777681 A.dim) (H : ℝ), m.v703907 →
    w439130.w611278.w681870.w002538 m H → w716735 K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n))
def w422593 : Prop := v973332 fun {K _ A _} c => ∃ (s : w329807 c) (z : w644027 (8 * A.dim) (v836415 (8 * A.dim)) s.k), z.Ω = s.W ∧
  z.i = s.e.comp (algebraMap s.k Q) ∧ ∀ (γ : v419327 K) (p : ℕ), p.Prime → ¬ p ∣ v836415 (8 * A.dim) →
    (∀ (n : ℕ) (P : w207321 A), ¬ p ∣ n → n • P = 0 → γ • P = P) → (∀ (n : ℕ) (ζ : Q), ¬ p ∣ n → ζ ^ n = 1 → γ.1 ζ = ζ) → ∀ y ∈ s.k, γ.1 y = y
def w846485 : Prop := ∀ (K L : w186652) [NumberField K] [NumberField L] (N : ℕ), K ≤ L → 0 < N →
  (∀ (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (γ : Q ≃ₐ[ℚ] Q), (N : 𝓞 K) ∉ w.asIdeal → (∀ x : K, γ x = x) →
    w864268.w432164 w γ → ∀ y ∈ L, γ y = y) →
  finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) ≤ 2 * finrank ℚ L ^ 2 * Real.log N
def w364420 : Prop := w707337 fun G _ L _ z => ∀ f, w026923 z.Ω f → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ w731930 1 G * finrank ℚ L ^ 12 * (1 + Height.logHeight z.y) ∧ w822559 (w632358 z.Ω) n ∧
    ∃ u₀ l Φ, w439130.w611278.v274497.w161533 (w632358 z.Ω) f L (w100696 G 4) n u₀ l Φ
def w849985 : Prop := w159674 fun {K _ A _ _} s => letI := s.e.toAlgebra
  ∃ (χ : V (Fin (8 * A.dim)) →ₗ[ℝ] V (Fin A.dim)) (up : A.v566686 (v929462 K) → V (Fin (8 * A.dim))), (∀ a, s.j (χ (up a)) = a) ∧
    Function.Surjective χ ∧ ∀ σ, w847327 σ s.k → (∀ b, ∃ b', w581457 (w632358 s.W) σ b b') ∧
      (∀ b b' c c', w581457 (w632358 s.W) σ b b' → w581457 (w632358 s.W) σ c c' → w581457 (w632358 s.W) σ (b - c) (b' - c')) ∧
      (∀ b b', w581457 (w632358 s.W) σ b b' → v720516 (A := A) σ (s.j (χ b)) (s.j (χ b'))) ∧
      ∀ a a', v720516 σ a a' → w581457 (w632358 s.W) σ (up a) (up a')
def w696546 : Prop := w159674 fun {_ _ A _ _} s => letI := s.e.toAlgebra
  ∀ f n, n ≠ 0 → w026923 s.W f → w439130.w611278.v274497.v834387 (w632358 s.W) (8 * A.dim) → w822559 (w632358 s.W) n →
    (∃ u₀ l Φ, w439130.w611278.v274497.w161533 (w632358 s.W) f s.k (w100696 (8 * A.dim) 4) n u₀ l Φ) →
      Nonempty (v748001 A s.k (V (Fin (8 * A.dim))) (w529675 (Fin (8 * A.dim)) 4) (8 * A.dim) (w100696 (8 * A.dim) 4) n)
def w243048 : Prop := w337352 → Poly.w551207 → Poly.w674139

end w249175
