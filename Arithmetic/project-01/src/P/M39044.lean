import P.M62511
import P.M27190

noncomputable section
namespace w439130.v274497
open Polynomial NumberField Module w439130.One w439130.w906888
open w351061 (ht w647290)

section Defs
variable (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

def w913974 (d : ℕ) (x₀ : F) : Fin d → k := fun i => (Algebra.lmul k F x₀).charpoly.coeff i

def w481695 (x₀ : F) : ℝ := ht x₀ - w647290 x₀ - w836812 F

variable {k} {d : ℕ}

def v739766 (x₀ : F) (u : Fin d → k) : F :=
  let μ := rootMultiplicity x₀ ((v622635 (w913974 k d x₀)).map (algebraMap k F)) - 1;
  -aeval x₀ (hasseDeriv μ (∑ i, C (u i) * X ^ (i : ℕ))) / aeval x₀ (derivative (hasseDeriv μ (v622635 (w913974 k d x₀))))

def w650034 (t u : Fin d → k) (γ : Fin d → PowerSeries k) : Prop :=
  (∀ l, PowerSeries.coeff 0 (γ l) = t l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧
    ∀ f ∈ w488361 γ, PowerSeries.coeff 0 f = 0 → f = 0

def w481404 (t u : Fin d → k) (f : MvPolynomial (Fin d) ℚ) : k :=
  (∑ l, MvPolynomial.aeval t (MvPolynomial.pderiv l f) * u l) / MvPolynomial.aeval t f

def w419946 {σ ι : Type} [Fintype σ] (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → k) (v : Matrix σ (Fin d) k) : Prop :=
  ∀ c : σ → k, ∃ γ : Fin d → PowerSeries k, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, MvPolynomial.aeval a (ξ i) = 0 → MvPolynomial.aeval γ (ξ i) = 0

def v367619 (P : FinitePlace F) (w : FinitePlace k) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z, P (algebraMap k F z) = w z ^ m
end Defs

def v625783 : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ w006416 d ∧
  (∀ i, V.w618655.v992012 (w006416 d) (ξ i)) ∧ ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (x₀ : F) (s : ℕ) (v : Matrix (Fin s) (Fin d) k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
    LinearIndependent k v.row → w419946 ξ (w913974 k d x₀) v →
    w360535 (fun i : {i // MvPolynomial.aeval (w913974 k d x₀) (ξ i) ≠ 0} => MvPolynomial.aeval (w913974 k d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, MvPolynomial.aeval (w913974 k d x₀) (MvPolynomial.pderiv l (ξ i)) * v b l)
      (s * w481695 x₀ - w006416 d)

def w941188 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ) (d n q : ℕ) (N : ℝ)
  (ρ : L) (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 → x ≠ 0 →
  (∀ s ∈ v446644 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (w285178 s) ≤ 1) → q.Prime → d < q → IsNonarchimedean w →
  w q < 1 → 1 < N → w ρ ≤ 1 →
  (∀ s ∈ v446644 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = N ^ (-e) ∧ w (w285178 s - ρ * e) < 1) →
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = N ^ (-(e : ℝ)) ∧ w (w285178 x - ρ * e) < 1

def w735179 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
  [CharZero L] [IsAlgClosed L] [Algebra k L] (d : ℕ) (x₀ : F) (σ : Fin d ≃ (F →ₐ[k] L)) (u : Fin d → k)
  (γ : Fin d → PowerSeries k), finrank k F = d → w650034 (w913974 k d x₀) u γ → ∃ η : Fin d → PowerSeries L,
    v622635 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)) ∧
      ∀ i, PowerSeries.coeff 0 (η i) = σ i x₀ ∧ PowerSeries.coeff 1 (η i) = σ i (v739766 x₀ u)

def w780319 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (w : AbsoluteValue F ℝ) (d : ℕ) (x₀ : F) (u : Fin d → k) (γ : Fin d → PowerSeries k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  w650034 (w913974 k d x₀) u γ → (IsNonarchimedean w ∨ ∃ τ : F →+* ℂ, ∀ z, w z = ‖τ z‖) →
  let 𝒮 := w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
  (∀ f ∈ 𝒮, w (algebraMap k F (w481404 (w913974 k d x₀) u f)) ≤ 1) →
    w (v739766 x₀ u) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : F))⁻¹) ^ d * min (w x₀) (w (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → w q < 1 → w (v739766 x₀ u) ≤ min (w x₀) (w (1 - x₀)) ∧
      ∀ (N : ℝ) (ρ : k), 1 < N → w (algebraMap k F ρ) ≤ 1 → (∀ f ∈ 𝒮, MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
        ∃ e : ℤ, w (algebraMap k F (MvPolynomial.aeval (w913974 k d x₀) f)) = N ^ (-e) ∧
          w (algebraMap k F (w481404 (w913974 k d x₀) u f - ρ * e)) < 1) → w x₀ = 1 → w (v739766 x₀ u) < 1

def w203301 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s : ℕ) (x₀ : F)
  (v : Matrix (Fin s) (Fin d) k), finrank k F = d → LinearIndependent k v.row → (∀ b, ∃ γ, w650034 (w913974 k d x₀) (v b) γ) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (ψ : Fin s → F →ₐ[k] L),
      (Matrix.of fun b a => ψ a (v739766 x₀ (v b))).det ≠ 0 ∧ ∀ C : Matrix (Fin s) (Fin s) k,
        (Matrix.of fun b a => ψ a (v739766 x₀ ((C * v) b))).det =
          algebraMap k L C.det * (Matrix.of fun b a => ψ a (v739766 x₀ (v b))).det

def w666764 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L),
  (∃ (below : FinitePlace L → FinitePlace K) (m : FinitePlace L → ℕ), (∀ W, 0 < m W ∧ ∀ z, W (ι z) = below W z ^ m W) ∧
    ∀ w, ∃ s : Finset (FinitePlace L), (∀ W, W ∈ s ↔ below W = w) ∧ finrank ℚ K * ∑ W ∈ s, m W = finrank ℚ L) ∧
  ∀ f : InfinitePlace K → ℝ, (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L, W.mult * f (W.comap ι) =
    finrank ℚ L * ∑ w : InfinitePlace K, w.mult * f w

def w246992 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  (s : Finset (FinitePlace F)) (e : FinitePlace F → ℤ),
  (∀ P ∈ s, ∃ (w : FinitePlace k) (π : k), v367619 P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P) →
    ∑ P ∈ s, ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) ≤ finrank ℚ F * w836812 F

def w119661 : Prop := ∀ (F : Type) [Field F] [NumberField F] (y : F), y ≠ 0 → y ≠ 1 →
  ∑ w : InfinitePlace F, w.mult * Real.log (min (w y) (w (1 - y))) +
    ∑ᶠ P : FinitePlace F, Real.log (min (P y) (P (1 - y))) ≤ finrank ℚ F * (2 - ht y)

def w029489 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F),
  finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → ∃ (s : Finset (FinitePlace F)) (w630835 : FinitePlace F → ℝ), (∀ P ∉ s, w630835 P = 0) ∧
    ∑ P ∈ s, w630835 P ≤ finrank ℚ F * (w647290 x₀ + w836812 F + 10 * (d + 1) ^ 3) ∧
    ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), v367619 P w →
      (∀ t : k, ∃ γ, w650034 (w913974 k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
      (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
        w (w481404 (w913974 k d x₀) u f -
          c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f)) ≤ 1) →
      P (v739766 x₀ u) ≤ Real.exp (w630835 P) * min (P x₀) (P (1 - x₀))

def w846818 : Prop := ∀ (k F ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
  (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  LinearIndependent k v.row → (∀ c : Fin s → k, ∃ γ, w650034 (w913974 k d x₀) (fun l => ∑ b, c b * v b l) γ) →
  (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f ∧
      ∀ b, V b l / x l = w481404 (w913974 k d x₀) (v b) f) →
  w360535 x V (s * w481695 x₀ - w006416 d)

def w913689 : Prop := w558153 → w951292 → w569701 → w941188
def w005691 : Prop := w874400 → w951292 → w735179
def w303314 : Prop := w874400 → w735179 → w704203 → w202056 → w941188 → w780319
def w139955 : Prop := w735179 → w203301
def w034114 : Prop := w780319 → w246992 → w029489
def w903060 : Prop := w780319 → w203301 → w666764 → w119661 → w029489 → w846818
def w039410 : Prop := w874400 → w846818 → v625783

end w439130.v274497
