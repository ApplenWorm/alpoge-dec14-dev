module
public import P.M47247

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w767044 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := 1 + w224273 L + Real.log |(discr K : ℝ)|

def w032363 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

def w235086 (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → v818239 y ≤ A * w767044 L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * w767044 L < v818239 x →
      ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R),
        v249888 L T w254510 w461042 →
        w032363 L T w254510 w461042 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * v818239 x +
          (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ))

def w100287 : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, w235086 n R d t A
def w790070 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → w235086 n R d t (A n R d t)
def w263690 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ w790070 fun n R d t => A (n, R, d, t)

def w726717 (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → v818239 y ≤ B * (1 + w224273 L) → y ⬝ᵥ x ≠ 0) → (A : ℝ) * w767044 L < v818239 x →
      ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R),
        v249888 L T w254510 w461042 →
        w032363 L T w254510 w461042 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * v818239 x +
          (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ))

def w054504 : Prop := ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, w726717 n R d t A (B n)
def w748405 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → w726717 n R d t (A n R d t) (B n)
def w563053 : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    w748405 (fun n R d t => A (n, R, d, t)) B

def w655385 (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def w820413 (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def w865166 (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

def w668280 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → w820413 x →
      (A : ℝ) * w767044 (w865166 (K := K) n) < v818239 (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (w254510 : InfinitePlace K → Fin n → Fin (n + 1))
        (w461042 : FinitePlace K → Fin n → Fin (n + 1)), v249888 (w865166 n) T w254510 w461042 →
        w032363 (w865166 n) T w254510 w461042 (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * v818239 (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ))

def w788290 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, w668280 n d t A
def w634511 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → w668280 n d t (A n d t)
def w153412 : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w634511 fun n d t => A (n, d, t)

def w260685 {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def w306717 {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (w369295 v x * w369295 v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

def w593686 (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, w260685 L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → v818239 y ≤ A * w767044 L → y ⬝ᵥ x ≠ 0) → (A : ℝ) * w767044 L < v818239 x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * v818239 x ≤ w306717 L x

def w875747 : Prop := ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, w593686 n q d t A
def w006829 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n q d t : ℕ, 2 ≤ n → w593686 n q d t (A n q d t)
def w049802 : Prop := ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ w006829 fun n q d t => A (n, q, d, t)

def w716406 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → w820413 x →
      v818239 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * w655385 x + A * (1 + Real.log |(discr K : ℝ)|)

def w493421 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, w716406 n d t A
def w518217 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → w716406 n d t (A n d t)
def w343276 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w518217 fun n d t => A (n, d, t)

end w439130.v447140.v804606
