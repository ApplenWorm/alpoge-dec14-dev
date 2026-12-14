module
public import P.M62182
public import P.M26446
public import P.M91306

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

def w124985 (n : ℕ) : ℕ := (2 * (n + 1)) ^ 2 ^ (n + 1)

def w584629 (C : ℕ → ℕ) (n : ℕ) : ℕ := C (2 * n + 1) ^ 2

def w777882 (S C : ℕ → ℕ) (n : ℕ) : ℕ := 64 * S (4 * n + 3) * C (4 * n + 3)

def w796319 : ℕ → ℕ := w777882 (w584629 w124985) w124985

def w033857 : ℕ := 46176 ^ 3 + 7749120 ^ 2

def w246026 (C : ℕ) : ℕ := 2 * (Nat.log 2 C + 1) + 90

def w667882 : ℕ := 60 * (16 * w246026 w033857)

def w858726 (c : ℕ) (P : ℕ → ℕ) (n : ℕ) : ℕ := 2560 * c ^ 2 * (n + 1) ^ 2 * P (2 * n + 1)

def w361741 : ℕ → ℕ := w858726 w667882 w796319

def w990293 (C : ℕ → ℕ) : Prop :=
  ∀ n m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def w026960 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a → w041862 a →
    ∀ Y : ℝ, 0 < Y → w570503 f (v815277 1 Y) ≤ ENNReal.ofReal (C n * Y ^ (-1 - 1 / ((n : ℝ) + 1)))

def w934460 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → w669086 f a → w041862 a →
    w105180 f ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))

def w550967 (C : ℕ) : Prop :=
  ∃ (u : Fin 2 → ℂ → ℂ) (b : Fin 2 → ℕ → ℤ),
    (∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ => (b i n : ℂ) * q ^ n) (u i q)) ∧
    (∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), u i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * u i (Function.Periodic.qParam 1 τ)) ∧
    (∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖u i q‖ ≤ C / Y ^ 12) ∧
    ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u 0 q ^ (k : ℕ) * u 1 q ^ (D - k) = 0}.Countable

def w471989 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w : ℍ → ℂ), 1 ≤ M → w292935 w →
    (∀ τ : ℍ, w (w851535 M • τ) = w τ) → ∀ (m : ℕ) (γ : Fin m → SL(2, ℤ)),
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ)}.Countable →
        (m : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def w924956 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (w w' : ℍ → ℂ), 1 ≤ M → w292935 w → w292935 w' →
    (∀ τ : ℍ, w (w851535 M • τ) = w τ) → (∀ τ : ℍ, w' (w851535 M • τ) = w' τ) →
    ∀ (ι : Type) [Fintype ι] (γ : ι → SL(2, ℤ)),
      (∀ i j, i ≠ j → {τ : ℍ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)}.Countable) →
        (Fintype.card ι : ℝ) ≤ C * (M : ℝ) ^ 2 * log (2 * M)

def w213145 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M N : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → w266749 (W.map (Int.castRingHom ℂ)) L → 1 ≤ N → M ∣ N →
    w352087 W a → w669086 f a → ∀ (t : ℕ) (δ : Fin t → SL(2, ℤ)), (∀ i, δ i ∈ Gamma1 N) →
      (∀ i j, w924160 a (δ i • I) - w924160 a (δ j • I) ∈ L.lattice → i = j) →
        (t : ℝ) ≤ C * log (2 * N)

def w647721 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → w266749 (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    w352087 W a → w669086 f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ w486777 (Gamma0 M) a c L

def w700958 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    w868674 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) *
          w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 6 : ℝ)

def w349068 (C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2),
    w868674 W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ w486777 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        w822249 (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧
        (D : ℝ) ≤ C n * (M : ℝ) ^ (2 + 1 / ((n : ℝ) + 1))

def w825918 : Prop := w990293 w124985

def w817182 : Prop :=
  ∀ C : ℕ → ℕ, w127040 → w990293 C → w026960 (w584629 C)

def w419853 : Prop :=
  ∀ S C : ℕ → ℕ, w026960 S → w254099 → w018171 → w990293 C →
    w934460 (w777882 S C)

def w136691 : Prop := w550967 w033857

def w244064 : Prop :=
  ∀ C₁ : ℕ, 1 ≤ C₁ → ∀ (M m : ℕ) (Y A₀ A₁ : ℝ), 1 ≤ M →
    1 / (8 * (M : ℝ) ^ 2) ≤ Y → Y ≤ 1 / (4 * (M : ℝ) ^ 2) →
    (∀ D : ℕ, 1 ≤ D → 2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      A₀ + D * (2 * log (C₁ / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + A₁ * log (D + 1)) →
    (m : ℝ) ≤ w246026 C₁ * (M : ℝ) ^ 2 * log (2 * M)

def w177880 : Prop :=
  ∀ C : ℕ, 1 ≤ C → w093610 → w874860 → w550967 C → w715978 →
    w014623 → w244064 → w471989 (w246026 C)

def w153556 : Prop := ∀ C : ℕ, w471989 C → w924956 C

def w676053 : Prop :=
  ∀ C : ℕ, w924956 C → w793042 → w551822 → w775941 → w932428 →
    w179665 → w213145 (16 * C)

def w443065 : Prop :=
  ∀ C : ℕ, w213145 C → w632836 → w179665 → w647721 (60 * C)

def w843292 : Prop :=
  ∀ (c : ℕ) (P : ℕ → ℕ), w224247 → w679609 → w647721 c → w712928 →
    w934460 P → w735541 → w700958 (w858726 c P)

end w387988
