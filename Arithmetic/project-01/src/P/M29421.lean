import P.M61882
import P.M34288
import P.M04686
import P.M48846

namespace w595962

open w242173.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def w902920 (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure w554664 (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → w529675 (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, w884518 M Ω (N ^ 2) (form s b)
  w800783 : ∀ b a, form 1 b a = v779970 N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def w554664.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : w554664 K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → w529675 (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure w821546 (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (w529675 (Fin g) N) (Fin m) L
  factor : ℂ
  w499241 : w421579 Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, w884518 (2 * k) Ω (N ^ 2) (form l)
  w799957 : ∀ j, v760179 (i.comp (algebraMap K L)) (z j) (form · (j • a))
  w516077 : ∀ x b, v779970 N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def w849611 (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def w179047 (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  v880516 g N (1 + ((w227343 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end w595962
