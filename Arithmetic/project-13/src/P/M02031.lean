import P.M74411

section

noncomputable section
namespace w439130.V.w874488
open w351061 NumberField Height Real Module MvPolynomial

def w806722 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure v748001 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  w497879 : ℕ
  w982453 : ℕ
  w667821 : Fin w497879 → Fin (P.M + 1)
  s : Fin w497879 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin w497879 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with w667821 t = b, w806722 P b (r t * s t) = den
  c : Fin w497879 → Fin N → Fin w982453 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin w497879 → Fin w982453 → Fin m → Fin P.n → P.K
  expand : ∀ t i, w806722 P (w667821 t) (s t) * (f i / P.x (w667821 t) ^ k) =
    ∑ a, w806722 P (w667821 t) (c t i a) * ∏ l, P.w965591 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    w806722 P (w667821 t) (s t * P.g j ^ n) * u t a l i = w806722 P (w667821 t) p ∧
    w806722 P (w667821 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = w806722 P (w667821 t) p'

def w370835 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure v827334 {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  w265309 : e 0 = 0
  w734224 : ∀ b, P.x b = ι (γ b) * z (e b)
  w069986 : ∀ i, ∃ b, e b = i
  w509576 : ∀ b c, ι c ∈ P.w667821 b
  empty : ∀ j, P.g j = 1
  w630204 : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.w107538 j (z i.succ.castSucc) = if i = j then 1 else 0

end w439130.V.w874488
