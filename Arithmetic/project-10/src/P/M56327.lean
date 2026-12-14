module
public import P.M55102

@[expose] public section

namespace w387988

open w351061 Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def w868479 : ℕ := 35

def w346819 (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def w107744 (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def w118682 : ℕ := w107744 w868479 (w346819 w796319)

noncomputable def w997091 (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def w040656 (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def w001400 (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def w200174 (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def w890315 : ℕ → ℕ → ℕ :=
  w200174 w118682 w040656 (w001400 w124985)

def w313439 : ℕ := 2 ^ 26

def w834170 (r n : ℕ) : ℕ := 3 * w890315 r n

def w219795 (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def w692309 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a →
    w041862 a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def w140452 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → w669086 f a →
    w041862 a → w682200 a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def w916710 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ w997091 A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def w917257 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → w669086 f a →
    w041862 a → w682200 a G → w917580 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def w466499 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    w669086 f a → a 1 = 1 → w041862 a → w682200 a G → v732368 f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def w920270 (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def w017442 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), w868674 W L f →
    w682200 (W.baseChange ℚ).LFunction G → v732368 f G θ → ∀ Ω : ℝ,
      (Ω = w822358 (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def w127813 : Prop := w219795 w868479

def w705234 : Prop :=
  ∀ P : ℕ → ℕ, w127040 → w254099 → w629803 → w934460 P →
    w692309 (w346819 P)

def w312838 : Prop :=
  ∀ g c : ℕ, w713818 → w692309 c → w219795 g →
    w140452 (w107744 g c)

def w193084 : Prop := w916710 w040656

def w702093 : Prop :=
  ∀ D : ℕ → ℕ, w713818 → w990293 D → w219795 w868479 →
    w917257 (w001400 D)

def w650237 : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), w140452 A → w916710 L →
    w917257 V → w466499 (w200174 A L V)

def w711403 : Prop := w920270 w313439

def w787645 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, w224247 → w679609 → w466499 C → w516861 →
    w023566 → w017442 (fun r n => 3 * C r n)

def w380284 : Prop :=
  Computable₂ w040656 ∧ Computable₂ w890315 ∧ Computable₂ w834170

end w387988
