import P.M17856
import P.M26075
import P.M64673
import P.M05812

section

open scoped BigOperators
noncomputable section

def w351061.w051818 : Prop := ∀ d n : ℕ,
  w725609 d (1 / (n + 1)) (w719260 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

namespace w403962.w820376.w552837
open MvPolynomial NumberField

def w011551 {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a) (i : Fin r) : ℚ :=
  S.scale * ∑ l, (S.left (.inr i) l : ℚ) * a l

def w885250 : Prop := ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : w759676.v750023 X b s r a), 2 ≤ X →
    r ≤ b →
  ∃ S' : w759676.v750023 X ((b + 2) ^ 3) s r a, S'.v812463 = S.v812463 ∧
    ∀ i, (S'.eqn i).derivative.eval₂ (aeval S'.v812463).toRingHom (w011551 S' i) ≠ 0

def w107927 : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
    (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 → ∃ η : PowerSeries L, G.eval η = 0 ∧
        PowerSeries.constantCoeff η = y

def w468889 : Prop := ∀ (X b s r : ℕ) (G : Fin r → Polynomial (MvPolynomial (Fin s) ℤ))
  (P : MvPolynomial (Fin s ⊕ Fin r) ℤ), 2 ≤ X → (∀ i, (G i).Monic ∧ w759676.w901085 X b (G i)) →
    w759676.v721114 X b P → ∃ R : Polynomial (MvPolynomial (Fin s) ℤ), R.Monic ∧
      w759676.w901085 X ((b + 2) ^ 16 ^ (r + 1)) R ∧ ∀ (A : Type) [CommRing A] (t : Fin s → A)
        (y : Fin r → A), (∀ i, (G i).eval₂ (aeval t).toRingHom (y i) = 0) →
            R.eval₂ (aeval t).toRingHom (aeval (Sum.elim t y) P) = 0

def w647826 : Prop := ∀ (X b e d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (P : MvPolynomial (Fin d) ℤ), Module.finrank ℚ F = d → 2 ≤ X → P.totalDegree ≤ e →
    w403962.w526300 P ≤ X ^ b → Height.logHeight₁ (aeval (w759676.w913974 d x₀) P) ≤
        e * d ^ 2 * (w351061.ht x₀ + 1) + b * Real.log X

def w096169 : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → ℚ)
  (V : Matrix σ ι' ℚ) (G G' : ℝ), G' ≤ G → w360535 (x ∘ f) (V.submatrix id f) G →
      w360535 x V G'

def w808791 {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a) (w : Fin s → Fin r
    → ℚ)
    (c : Fin s) (l : Fin d) : ℚ :=
  S.right l (.inl c) + ∑ i, S.right l (.inr i) * (w c i / S.scale)

def w534390 {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a) (w : Fin s → Fin r → ℚ) :
    Prop :=
  ∀ i, (S.eqn i).derivative.eval₂ (aeval S.v812463).toRingHom (w011551 S i) ≠ 0 ∧ ∀ c,
    (S.eqn i).derivative.eval₂ (aeval S.v812463).toRingHom (w011551 S i) * w c i +
      (S.eqn i).sum (fun k P => aeval S.v812463 (pderiv c P) * w011551 S i ^ k) = 0

def w094405 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : w759676.v750023 X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → w534390 S w →
    (∀ i, w759676.v721114 2 c (ξ i)) → w759676.w739731 X ((4 * (c + 1) * (b + 1)) ^ 16 ^ (d +
        1)) S.v812463 ∨
        w419946 ξ a (Matrix.of (w808791 S w))

def w679797 : Prop := ∀ (X b c s r d N : ℕ) (a : Fin d → ℚ) (S : w759676.v750023 X b s r a)
    (w : Fin s → Fin r → ℚ)
  (ξ : Fin N → MvPolynomial (Fin d) ℤ), 2 ≤ X → s + r = d → d ≤ b → w534390 S w →
      (∀ i, w759676.v721114 2 c (ξ i)) →
  (∀ i, S.v812463 i ≠ 0) → ∃ (r' : ℕ) (ρ : Fin r' → MvPolynomial (Fin s ⊕ Fin r') ℤ)
      (x : Fin s ⊕ Fin r' → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r') ℚ) (f : {i // aeval a (ξ i) ≠ 0} → Fin s ⊕ Fin r'),
        0 < r' ∧ s + r' ≤ d + N + 1 ∧
    (∀ i, w759676.v721114 X (4 * (c + 1) * (b + 1)) (ρ i) ∧ aeval x (ρ i) = 0) ∧
        aeval x (w820376.w057328.v882934 ρ) ≠ 0 ∧ (∀ l, x l ≠ 0) ∧
    v864413 ρ x V ∧ (∀ i, x (.inl i) = S.v812463 i) ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l,
        aeval a (pderiv l (ξ i)) * w808791 S w j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ c + 1 ∧ w403962.w526300 P ≤ X ^ (c + 3 * b + 1) ∧
        x l = aeval a P

def w476793 (d n L : ℕ) : ℕ := w289288 (w006416 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def v155653 : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : w759676.v750023 X (2 ^ 2 ^ L) s r (w759676.w913974 d x₀)), Module.finrank ℚ F = d → x₀ ≠
      0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → w351061.ht x₀ / (n + 2) ≤
      w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ w476793 d n L : ℕ) * Real.log X ≤ w351061.ht x₀ →
  w759676.w764877 (2 ^ 2 ^ w476793 d n L) m (w351061.ht x₀) S.v812463

def w342763 : Prop := w107927 → w468889 → w094405
def w946554 : Prop := w885250 → w094405 → w679797 → w647826 → w096169 → v625783 →
    w885023 → v155653

def v088870 (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => w759676.w218129 (2 ^ 2 ^ L)
  | s + 1, L => (4 * v088870 d n s (w476793 d n L + 6) + 2) ^ 2 ^ 2 ^ w476793 d n L

def w735854 (d n : ℕ) : ℕ := v088870 d n d (d + n + 2)

def w631774 : Prop := w759676.w393822 w759676.w393822.w888053 →
    w759676.w558775 w759676.w218129 →
  w759676.w413586 → v155653 → ∀ d n : ℕ, w351061.w725609 d (1 / (n + 1)) (w735854 d n)

def w792729 : Prop := ∀ d n : ℕ,
  w735854 d n ≤ w351061.w719260 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end w403962.w820376.w552837
