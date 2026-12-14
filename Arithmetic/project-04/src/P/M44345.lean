import P.M39369
import P.M62750
import P.M56369

noncomputable section

open MeasureTheory Metric Set Filter Topology MvPolynomial

namespace w439130.w494928
open w772194 w772194.v795747 V.w618655

def w728498 : Prop := ∀ (N n : ℕ) (C : v795747.w109341 N n) (φ : v506607 N → ℝ) (x : v506607 N) (D : ℝ)
  (g : v506607 N ≃ₗ[ℂ] v506607 N) (c : Fin n → v506607 C.R), C.w570344 0 φ → x ∈ C.v668078 → C.toPair.v741303 0 x →
  (∀ X, C.toPair.w374000 X → X 0 = x → w189011 (g x) (g (deriv X 0)) ≤ D) → C.v359387 x c →
    v376252 (Fin.cons (g x) fun j => g (v279246 C.field x (c j)) : Fin (n + 1) → v506607 N) ≤
      w142498 (g x) ^ (n + 1) * Real.exp (D + C.w102475 0 φ x c)

def w813922 : Prop := ∀ (N n : ℕ) (C : v795747.w109341 N n) (φ : v506607 N → ℝ) (x : v506607 N) (L : ℝ)
  (P : v506607 N →L[ℂ] v506607 n) (c : Fin n → v506607 C.R), C.w570344 0 φ → x ∈ C.v668078 → C.toPair.v741303 0 x →
  0 < L → P x = 0 → (∀ X, C.toPair.w374000 X → X 0 = x → w142498 (P (deriv X 0)) ≤ L) → C.v359387 x c →
    ‖(Matrix.of fun j => P (v279246 C.field x (c j))).det‖ ^ 2 ≤ 3 * L ^ n * Real.exp (C.w102475 0 φ x c)

def w223551 : Prop := ∀ (N n : ℕ) (C : v795747.w109341 N n) (U : Set (v506607 n)) (χ : v506607 n → v506607 N)
  (c : v506607 n → Fin n → v506607 C.R) (g : v506607 n → ℂ) (w : v506607 n → ℝ), 0 < n → IsOpen U → AnalyticOnNhd ℂ χ U →
  AnalyticOnNhd ℂ c U → AnalyticOnNhd ℂ g U → (∀ t ∈ U, C.w012146 (χ t) (w926074 χ t) ∧ C.v359387 (χ t) (c t) ∧
    (∀ j, v279246 C.field (χ t) (c t j) = fderiv ℂ χ t (w984732 j)) ∧ g t ≠ 0 ∧
    w t = C.w102475 0 (C.w034933 0) (χ t) (c t) - (1 + 0) * Real.log (‖g t‖ ^ 2) ∧
    ∃ D, ∀ᶠ s in 𝓝 t, ∀ φ, C.w570344 0 φ → -D ≤ φ (χ s)) →
  ∀ t ∈ U, w897134 (Real.exp (C.w102475 0 (C.w034933 0) (χ t) (c t))) w t

def w030320 {N n : ℕ} (C : Pair N n) (η : v506607 N → v506607 n) (L : ℝ) (x : v506607 N) : Prop := AnalyticAt ℂ η x ∧
  fderiv ℂ η x x = 0 ∧ ∀ X, C.w374000 X → X 0 = x → w142498 (fderiv ℂ η x (deriv X 0)) ≤ L

def w294617 : Prop := ∀ (M n : ℕ) (C : Pair (M + 1) n) (Z : v748001 n) (u : v795747.w045503 C Z),
  0 < n → (∀ p ∈ Z.w715738, ∃ D, ∀ᶠ x in 𝓝 (Z.v455516 u.num 1 p), C.w292626 x D) →
  (∃ h : MvPolynomial (Fin n) ℂ, h ≠ 0 ∧ ∀ p ∈ Z.w715738, eval p.1 h ≠ 0 → C.v741303 0 (Z.v455516 u.num 1 p)) →
  ∃ (w : v506607 n × ℂ → ℝ) (A : ℝ), Z.w398980 w ∧ (∀ p ∈ Z.w715738, w p ≤ A + 1 * Real.log (1 + w142498 p.1) -
      ((n + 1) * (C.k + 1) + 1 : ℕ) * Real.log (w142498 (Z.v455516 u.num 1 p))) ∧
    ∀ (η : v506607 (M + 1) → v506607 n) (L : ℝ) U t, 0 < L → Z.w166675 U t →
      (∀ ξ ∈ U, w030320 C η L (Z.v455516 u.num 1 (ξ, t ξ))) → ∀ ξ ∈ U,
        w897134 ((3 * L ^ n)⁻¹ * w589159 (fun ζ => η (Z.v455516 u.num 1 (ζ, t ζ))) ξ) (fun ζ => w (ζ, t ζ)) ξ

def w235294 : Prop := ∀ (N n M e : ℕ) (C : Pair N n) (S : Set (v506607 (M + 1)))
  (a₀ : Fin (M + 1) → MvPolynomial (Fin N) ℂ) (T : Fin n → Fin (M + 1)) (c R : ℝ), 0 ∉ S →
  (∀ y ∈ S, ∀ a : ℂ, a ≠ 0 → a • y ∈ S) → v665907 S c → (∀ i, (a₀ i).IsHomogeneous e) → Function.Injective T →
  (∀ y ∈ C.v668078, ∃ a : Fin (M + 1) → MvPolynomial (Fin N) ℂ, (fun i => eval y (a i)) ∈ S ∧
    ∀ z ∈ C.w715738, ∀ i j, eval z (a i * a₀ j) = eval z (a j * a₀ i)) →
  ∀ x ∈ C.v668078, eval x (a₀ 0) ≠ 0 → w142498 (fun i => eval x (a₀ i) / eval x (a₀ 0)) ≤ R →
    w030320 C (fun y j => eval y (a₀ (T j)) / eval y (a₀ 0)) (c * R ^ 2) x

def v938478 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (u : ι → K), IsTranscendenceBasis k τ → ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧
    ∀ η : v506607 n, aeval η f ≠ 0 → ∃ z : ι → ℂ, ∀ H : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim τ u) H = 0 → aeval (Sum.elim η z) H = 0

def w255041 (G : ℕ → ℕ) : Prop := ∀ (g n N : ℕ) (H : Fin N → MvPolynomial (Option (Fin n)) ℤ), n + N ≤ g →
  (∀ b, H b ≠ 0 ∧ v992012 g (H b)) → ∃ w009972 : v506607 n, ∀ η ∈ ball w009972 (G g : ℝ)⁻¹, ∀ b (x : ℂ),
    aeval (fun o : Option (Fin n) => o.elim x η) (H b) = 0 → ‖x‖ ≤ G g

def w468042 : Prop := w566298 → w915377 → w889430 → w245994 → v795747.w527779 → v795747.w680348 → w728498
def w119835 : Prop := w915377 → w889430 → w245994 → w728498 → w813922
def w975105 : Prop := w566298 → w915377 → w889430 → v651840 → v795747.w527779 → v795747.w733850 → v795747.w399354 →
  w223551
def w578763 : Prop := w316825 → w915377 → w923637 → w245994 → v795747.w599392 → v795747.w733850 →
  v795747.w680348 → v795747.w536142 → w813922 → w223551 → w294617
def w768763 : Prop := w915377 → w235294
def w984258 : Prop := ∀ G G', Lift G G' → w255041 G'

end w439130.w494928
