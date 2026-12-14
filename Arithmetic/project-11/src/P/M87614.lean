import P.M24945

section

noncomputable section

namespace w403962.w487073

open w351061 NumberField Height Real Module MvPolynomial

def w806722 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.w439130.V.w874488.v748001 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  w497879 : ℕ
  w982453 : ℕ
  w667821 : Fin w497879 → Fin (P.M + 1)
  s : Fin w497879 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin w497879 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  w848220 : 0 < den
  partition : ∀ b, ∑ t with w667821 t = b, w806722 P b (r t * s t) = den
  c : Fin w497879 → Fin N → Fin w982453 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin w497879 → Fin w982453 → Fin m → Fin P.n → P.K
  expand : ∀ t i, w806722 P (w667821 t) (s t) * (f i / P.x (w667821 t) ^ k) =
    ∑ a, w806722 P (w667821 t) (c t i a) * ∏ l, P.w965591 (u t a l)
  w432206 : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      w806722 P (w667821 t) (s t * P.g j ^ n) * u t a l i = w806722 P (w667821 t) p ∧
      w806722 P (w667821 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = w806722 P (w667821 t) p'

def _root_.w439130.V.w874488.w370835 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.w439130.V.w874488.w621167 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.w439130.V.w874488.w691286 {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (w757149 : FinitePlace F → Prop)
    (w636813 : Fin m → InfinitePlace F → B) (w348315 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (w636813 l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (w348315 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ w757149 w → ∀ l i, w (U (w348315 l w) i) = 1

def w739761 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (w757149 : FinitePlace F → Prop) (w636813 : Fin m → InfinitePlace F → B)
  (w348315 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | w757149 w}.Finite →
  w439130.V.w874488.w691286 k R y x J U w757149 w636813 w348315 →
  logHeight y ≤ k * logHeight x + ∑ l, w439130.V.w449595 J U (w636813 l) (w348315 l) +
    m * (∑ᶠ (w) (_ : w757149 w), w439130.V.w874488.w370835 w) + (m + 2) * finrank ℚ F * log R

def w919304 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.w372658 y = (∑ᶠ (w) (_ : w439130.V.w874488.w621167 P y w), w439130.V.w874488.w370835 w) /
      finrank ℚ F ∧
    0 ≤ P.w372658 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | w439130.V.w874488.w621167 P y w}.Finite)

end w403962.w487073
