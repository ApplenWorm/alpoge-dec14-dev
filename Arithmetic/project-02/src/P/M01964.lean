import P.M26794

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def w061923 : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def w466165 (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure v088177 (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (v836415 b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (v836415 b (u a) (i, j) - v836415 b (u a) (i, l))) < 1

def v665907 (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (v836415 b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F w687479] {s r : ℕ} (b : Fin s → w687479)

structure v819083 : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  w050415 : ∀ (γ : w687479 ≃ₐ[F] w687479) i, ∃ j, γ (b i) = b j

structure w878740 (u : Fin r → Fin s → w687479) (η : ℝ) : Prop where
  w163620 : ∀ (γ : w687479 ≃ₐ[F] w687479) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : w687479 →+* ℂ, v665907 (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue w687479 ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → v088177 v b u p

end

def v265048 : Prop := ∀ d s : ℕ, ∃ D : ℕ, w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479, v819083 F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E w687479), finrank ℚ E ≤ D ∧ w231743 F ≤ w231743 E ∧
    (∀ i, w231743 E (b i)) ∧ ∀ γ : w687479 ≃ₐ[F] w687479, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def w881934 : Prop := w110534 → v265048

def w712523 : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → w687479, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ w466165 b q' ≠ 0
def w063029 : Prop := w712523

def w067722 : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def w332797 : Prop := w067722

def w523920 : Prop := ∀ (v : AbsoluteValue w687479 ℝ) (s r : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479),
  (∀ η, 0 ≤ η → v665907 v b u η → v798554 v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (v836415 b (u a) π) ≤ Real.exp η) → v798554 v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → v088177 v b u p →
    v798554 v b u r ≤ v798554 v b u 1 ∧ ∀ a π, v (p * v836415 b (u a) π) ≤ 1)
def w427577 : Prop := w523920

def w596941 : Prop := w066914 fun F _ _ _ => ∀ (P : v185051 F) (s r : ℕ) (b : Fin s → w687479)
  (u : Fin r → Fin s → w687479) (η : ℝ) (v : AbsoluteValue w687479 ℝ) (l : FinitePlace F), v819083 F b → w878740 F b u η →
    w652623 v l → w061923 v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def w322660 : Prop := w110534 → w596941

def w613673 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479,
  v819083 F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, v558972 l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, w652623 v l → w061923 v b
def w763853 : Prop := w110534 → v265048 → w613673

def w942626 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → w687479) (r : ℕ) (u : Fin r → Fin s → w687479) (η : ℝ), 0 ≤ η → v819083 F b → w878740 F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + v341924 F + 1)
def w843903 : Prop := w110534 → w596941 → w613673 → w942626

structure w922262 : Prop where
  split : v265048
  w018069 : w712523
  coords : w067722
  pole : w523920
  unit : w596941
  w757149 : w613673
  height : w942626

end w439130.w893729.v010040
