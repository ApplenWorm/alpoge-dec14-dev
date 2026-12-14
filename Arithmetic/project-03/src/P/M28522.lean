module
public import P.M44426
public import P.M35475

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w807487 {K : Type} [Field K] {n m : ℕ} (α : Fin n → K) (P : Fin n → Polynomial K)
    (ι : Fin m → Fin n) (k : ℕ) : Fin m → K :=
  fun l => (P (ι l)).eval (k : K) * α (ι l) ^ k

def w444006 {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (α : Fin n → K)
    (P : Fin n → Polynomial K) (k : ℕ) : ℝ :=
  w561748 e α P + e * Real.log ((k : ℝ) + 1) + Real.log ((e : ℝ) + 1)

def w678496 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ w : InfinitePlace K,
        ∃ (w254510 : InfinitePlace K → Fin m → Fin (m + 1)) (w461042 : FinitePlace K → Fin m → Fin (m + 1)),
          v249888 (w865166 m) T w254510 w461042 ∧
            (m : ℝ) * v818239 y + (w.mult : ℝ) / (Module.finrank ℚ K : ℝ) * Real.log (w467041 w y / w (∑ l, y l)) ≤
              w032363 (w865166 m) T w254510 w461042 y

open Classical in
def w855347 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ y : Fin m → K, (∀ l, y l ≠ 0) →
    ∑ l, y l ≠ 0 → ∀ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, (∃ l l', v (y l) ≠ v (y l')) → v ∈ T) → ∀ v : FinitePlace K,
        ∃ (w254510 : InfinitePlace K → Fin m → Fin (m + 1)) (w461042 : FinitePlace K → Fin m → Fin (m + 1)),
          v249888 (w865166 m) (insert v T) w254510 w461042 ∧
            (m : ℝ) * v818239 y + Real.log (w369295 v y / v (∑ l, y l)) / (Module.finrank ℚ K : ℝ) ≤
              w032363 (w865166 m) (insert v T) w254510 w461042 y ∧
            Real.log (w285502 (insert v T)) ≤
              Real.log (w285502 T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def w769352 (R : ℕ → ℕ → ℕ → ℕ) (n e d : ℕ) : ℕ := (Finset.range (n + 1)).sup fun n' => R n' e d

def w646801 : Prop :=
  ∀ R : ℕ → ℕ → ℕ → ℕ, w955737 R →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), w792472 α →
        (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
          ((w769352 R n e d : ℝ) + 1) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) ≤ k →
          (∃ i, (P i).eval (k : K) ≠ 0) →
          ∃ (m : ℕ) (ι : Fin m → Fin n), Function.Injective ι ∧ (∀ l, (P (ι l)).eval (k : K) ≠ 0) ∧
            (∀ i, (P i).eval (k : K) ≠ 0 → ∃ l, ι l = i) ∧
            ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, w807487 α P ι k l ∧
            (∀ l, w807487 α P ι k l ≠ 0) ∧ ∑ l, w807487 α P ι k l ≠ 0 ∧
            w820413 (Fin.cons (-(∑ l, w807487 α P ι k l)) (w807487 α P ι k) : Fin (m + 1) → K)

def w218162 : Prop :=
  ∀ w809109 : ℕ → ℕ, w059143 w809109 →
    ∀ (K : Type) [Field K] [NumberField K] (n e d : ℕ), Module.finrank ℚ K = d → 2 ≤ n →
      ∀ (α : Fin n → K) (P : Fin n → Polynomial K), w792472 α →
        (∀ i, (P i).natDegree ≤ e) → ∀ (k m : ℕ) (ι : Fin m → Fin n), Function.Injective ι →
          (∀ l, (P (ι l)).eval (k : K) ≠ 0) →
          1 ≤ (w809109 d : ℝ) * v818239 α ∧
          v818239 (w807487 α P ι k) ≤ k * v818239 α + m * w444006 e α P k ∧
          (2 ≤ m → (k : ℝ) ≤ w809109 d * (v818239 (w807487 α P ι k) + 2 * w444006 e α P k)) ∧
          (∃ T : Finset (FinitePlace K),
            (∀ v : FinitePlace K, (∃ l l', v (w807487 α P ι k l) ≠ v (w807487 α P ι k l')) → v ∈ T) ∧
              Real.log (w285502 T) ≤ 4 * d * m * w444006 e α P k) ∧
          (∀ (w : InfinitePlace K) (l : Fin m),
            Real.exp (-(d * w444006 e α P k)) ≤ w ((P (ι l)).eval (k : K))) ∧
          (∀ (v : FinitePlace K) (l : Fin m),
            Real.exp (-(d * w444006 e α P k)) ≤ v ((P (ι l)).eval (k : K))) ∧
          0 ≤ w444006 e α P k ∧
          w444006 e α P k ≤
            (1 + e) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) + e * Real.log ((k : ℝ) + 1)

def w357055 (s c n e d t : ℕ) : ℕ :=
  (2 * (6 * c * (t + 1) * d * n ^ 3 * (1 + e)) + (6 * c * (t + 1) * d * n ^ 3 * e) ^ 2 + 1) +
    (2 * (c * s + 2 * c * (1 + e)) + (2 * c * e) ^ 2 + 1)

def w755536 : Prop :=
  ∀ (a s c n e d t m : ℕ) (k X E Y ha hy N : ℝ), w357055 s c n e d t ≤ a → (a : ℝ) * X ≤ k →
    1 ≤ d → 1 ≤ m → m ≤ n → 1 ≤ X → 0 ≤ E → 0 ≤ Y → E + Y ≤ (1 + e) * X + e * Real.log (k + 1) →
    1 ≤ (c : ℝ) * ha → hy ≤ k * ha + m * E → (2 ≤ m → k ≤ c * (hy + 2 * E)) → N ≤ 4 * d * m * (E + Y) →
      (2 ≤ m → (s : ℝ) * X < hy) ∧
        d * E + d * hy / (((4 * d * (t + 1) : ℕ) : ℝ) + 1) + (m.choose 2 : ℝ) * N ≤ 1 / ((t : ℝ) + 1) * k * ha

def w458515 (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun m => A m d (4 * d * (t + 1))

def w795934 (A R : ℕ → ℕ → ℕ → ℕ) (w809109 : ℕ → ℕ) (n e d t : ℕ) : ℕ :=
  w357055 (w458515 A n d t) (w809109 d) n e d t + w769352 R n e d + 1

end w439130.v447140.v804606
