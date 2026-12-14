import P.M82343
import P.M78463
import P.M87614
import P.M51105

noncomputable section

namespace w403962.w003258

open w439130.V.w618655 w351061 _root_.NumberField Height MvPolynomial Module

def w655162 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      w439130.V.w618655.v732650 ρ x v → w536890 (e g) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
          (∀ w, w439130.V.w618655.w015344 x v (a w) ≠ 0) → (∀ w, w439130.V.w618655.w015344 x v (b w) ≠ 0) →
          w439130.V.w449595 (w439130.V.w618655.w015344 x v) (fun I s => x (I s)) a b ≤
            (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
              C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w622031 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    w536890 (e g) x ∨
      logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
        (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          w439130.V.w874488.w370835 w) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w375924 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ v992012 (e g) H ∧
        eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (w856042 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def w014837 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N →
    v992012 g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
      aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ v992012 (e g) H ∧
          aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w634124 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : w439130.V.w874488.v748001 P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    w439130.V.w618655.w260337 g P T → w439130.V.w618655.w855163 g 𝒞 → (∀ i, v992012 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
      w536890 (e g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end w403962.w003258
