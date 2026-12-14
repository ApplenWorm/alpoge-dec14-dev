import P.M39044
import P.M55297

noncomputable section
namespace w439130.v274497
open Polynomial NumberField Module w439130.One w439130.w906888
open w351061 (ht w647290)

def v354363 {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def w804520 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (v739766 x₀ (v b))).det

open Classical in
def w758209 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def w661985 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (w630835 : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), v367619 P w →
    (∀ t : k, ∃ γ, w650034 (w913974 k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
      w (w481404 (w913974 k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f)) ≤ 1) →
    P (v739766 x₀ u) ≤ Real.exp (w630835 P) * min (P x₀) (P (1 - x₀))

def w757128 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, w650034 (w913974 k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f ∧
      ∀ b, V b l / x l = w481404 (w913974 k d x₀) (v b) f

def w088899 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, v354363 ι W w) ∧ (∀ W w w', v354363 ι W w → v354363 ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def w215768 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def w031864 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def w750937 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def w076426 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def w061709 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → v367619 P w → order w π = 1 → (∀ t : k, ∃ γ, w650034 (w913974 k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (w913974 k d x₀) f ≠ 0 →
    w (w481404 (w913974 k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (w913974 k d x₀) f)) ≤ 1) →
  P (v739766 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (v739766 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (v739766 x₀ u) * P (algebraMap k F π) < 1)

def w797040 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), v367619 P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def w369564 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), w797040 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), w758209 d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def w036294 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → w797040 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), w758209 d x₀ e P ≤ finrank ℚ F * (w647290 x₀ + w836812 F)

def w460368 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → w797040 k e →
    (Function.support (w758209 d x₀ e)).Finite

def w601188 : Prop := w088899 → w215768 → w031864 → w061709 → w369564 → w036294 → w460368 →
  w029489

def w886472 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def w456658 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (w630835 : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), w757128 k d s e x₀ v x V →
  w661985 k d x₀ w630835 → v354363 (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, w868657 w x ((C * V) a)) →
    W (w804520 x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (w630835 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def w592158 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  w757128 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (w804520 x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def w439251 : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), v354363 (algebraMap k L) W w → (∀ a, w868657 w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → w360535 x V G

def w296039 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (w630835 : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, w630835 P = 0) → ∑ P ∈ S, w630835 P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (w630835 (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def w908494 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ w006416 d

def w562111 : Prop := w203301 → w666764 → w029489 → w456658 → w592158 → w439251 →
  w296039 → w908494 → w846818

def w127685 : Prop := w780319 → w215768 → w061709
def w066595 : Prop := w246992 → w036294
def w704072 : Prop := w246992 → w460368
def w305203 : Prop := w886472 → w088899 → w456658
def w251135 : Prop := w780319 → w439130.v262029.w988133.v625783.w905965 → w592158
def w447066 : Prop := w666764 → w750937 → w076426 → w439251
def w899703 : Prop := w666764 → w076426 → w119661 → w296039

end w439130.v274497
