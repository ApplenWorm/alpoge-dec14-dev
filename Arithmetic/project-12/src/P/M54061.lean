import P.M44363
import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial w949381

section w479701
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def w565859 (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => w491099 (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def w339329 (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end w479701

def w101724 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : v167553 ι φ s k), 1 ≤ k →
  ∀ l, (w834666 ι κ φ n s k x).τ l ≤ 1

def w593562 : Prop := w624679 → w832637 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : v167553 ι φ s k),
    (((Q + 1) * w468242 k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ v023688 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * w468242 k : ℕ) : ℝ) * (v023688 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, v665907 k ((Q + 1) * w468242 k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → w313708 x g τ γ →
    w077423 (w834666 ι κ φ n s k x) Q J q (w565859 (s := s) (k := k) n y w ρ pl) (w339329 (s := s) (k := k) n e pl)

def w856905 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  w093809 q ((p : ℤ) ^ n) y e z →
  (∀ v, w093809 q ((p : ℤ) ^ n) (w565859 (s := s) (k := k) n y w ρ pl v) (w339329 (s := s) (k := k) n e pl v)
      (w491099 (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end w439130.E.w735106
