module
public import P.M47247
public import P.M41196

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w802410 (α : Fin n → K) : ℝ := 1 + w819823 α + Real.log |(discr K : ℝ)|

def w222283 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : Fin n → F)
    (x : Fin n → ℤ), ∑ i, σ (α i) * (x i : ℂ) ≠ 0 →
      Real.exp (-((A : ℝ) * w802410 α)) * w646365 x ^ (-((n : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖∑ i, σ (α i) * (x i : ℂ)‖

def w790407 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, w222283 n d t A
def w607082 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, w222283 n d t (A n d t)
def w006445 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w607082 fun n d t => A (n, d, t)

def w155093 (r : ℝ) : ℝ := |r - round r|

def w483028 (n d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℝ) (α : Fin n → F),
    LinearIndependent ℚ (Fin.cons 1 α : Fin (n + 1) → F) → ∀ q : ℤ, q ≠ 0 →
      Real.exp (-((A : ℝ) * w802410 α)) ≤
        |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, w155093 (q * σ (α i))

def w843754 : Prop := ∀ n d t : ℕ, ∃ A : ℕ, w483028 n d t A
def w431137 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, w483028 n d t (A n d t)
def w205257 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w431137 fun n d t => A (n, d, t)

def w367128 (k d t A : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ (σ : F →+* ℂ) (α : F)
    (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ β : ℂ, Polynomial.aeval β P = 0 → β ≠ σ α →
      Real.exp (-((A : ℝ) * w802410 ![α])) *
          (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤
        ‖σ α - β‖

def w540142 : Prop := ∀ k d t : ℕ, ∃ A : ℕ, w367128 k d t A
def w478865 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ k d t : ℕ, w367128 k d t (A k d t)
def w875651 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w478865 fun k d t => A (k, d, t)

def w610528 (T : Finset (FinitePlace K)) (x : K) : Prop := x ≠ 0 ∧ ∀ v : FinitePlace K, v ∉ T → v x = 1

def w429921 (n d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (T : Finset (FinitePlace K))
    (a x : Fin n → K), (∀ i, w610528 T (x i)) → ∑ i, a i * x i = 1 →
      (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      w819823 x ≤ A * (1 + w819823 a + Real.log |(discr K : ℝ)| + Real.log (w285502 T))

def w296925 : Prop := ∀ n d : ℕ, ∃ A : ℕ, w429921 n d A
def w576968 (A : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, w429921 n d (A n d)
def w939630 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ w576968 fun n d => A (n, d)

def w182909 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def w519746 (n A : ℕ) : Prop :=
  ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, a i ≠ 0) →
      ∀ i, |(a i : ℝ)| ≤ (2 * (w182909 (∏ j, (a j).natAbs) : ℝ)) ^ A

def w117711 : Prop := ∀ n : ℕ, ∃ A : ℕ, w519746 n A
def w780637 (A : ℕ → ℕ) : Prop := ∀ n : ℕ, w519746 n (A n)
def w793161 : Prop := ∃ A : ℕ → ℕ, Computable A ∧ w780637 A

def w105030 {r : ℕ} (μ : Fin r → K) : Prop :=
  ∀ (L : IntermediateField ℚ K) (c : K), c ≠ 0 → (∀ l ∈ L, c * l ∈ Submodule.span ℚ (Set.range μ)) →
    L = ⊥ ∨ (Module.finrank ℚ L = 2 ∧ ∀ φ : L →+* ℂ, ∃ l : L, φ l ≠ starRingEnd ℂ (φ l))

def w238632 (r d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ μ : Fin r → 𝓞 K,
    LinearIndependent ℚ (fun j => (μ j : K)) → w105030 (fun j => (μ j : K)) →
    ∀ (z : Fin r → ℤ) (m : ℤ), m ≠ 0 → Algebra.norm ℚ (∑ j, (z j : K) * μ j) = m →
      Real.log (w646365 z) ≤
        A * (1 + w819823 (fun j => (μ j : K)) + Real.log |(discr K : ℝ)| + Real.log |(m : ℝ)|)

def w543138 : Prop := ∀ r d : ℕ, ∃ A : ℕ, w238632 r d A
def w157823 (A : ℕ → ℕ → ℕ) : Prop := ∀ r d : ℕ, w238632 r d (A r d)
def w673729 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ w157823 fun r d => A (r, d)

def w561748 (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : ℝ :=
  w819823 α + ∑ i, w819823 (fun j : Fin (e + 1) => (P i).coeff j)

def w792472 (α : Fin n → K) : Prop :=
  (∀ i, α i ≠ 0) ∧ ∀ i j, i ≠ j → ∀ m : ℕ, 0 < m → (α i / α j) ^ m ≠ 1

def w339044 (n e d A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    w792472 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℤ,
      ∑ i, (P i).eval (k : K) * α i ^ k = 0 → (∃ i, (P i).eval (k : K) ≠ 0) →
      (|k| : ℝ) ≤ A * (1 + w561748 e α P + Real.log |(discr K : ℝ)|)

def w544365 : Prop := ∀ n e d : ℕ, ∃ A : ℕ, w339044 n e d A
def w955737 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d : ℕ, w339044 n e d (A n e d)
def w282513 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w955737 fun n e d => A (n, e, d)

def w308392 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    w792472 α → (∀ i, (P i).natDegree ≤ e) → ∀ k : ℕ,
      (A : ℝ) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) ≤ k → ∀ (w : InfinitePlace K) (i : Fin n),
      (P i).eval (k : K) ≠ 0 →
      w (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * v818239 α) ≤ w (∑ j, (P j).eval (k : K) * α j ^ k)

def w033315 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, w308392 n e d t A
def w283715 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n e d t : ℕ, 2 ≤ n → w308392 n e d t (A n e d t)
def w797821 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ w283715 fun n e d t => A (n, e, d, t)

def w405192 (n e d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d → ∀ (α : Fin n → K) (P : Fin n → Polynomial K),
    w792472 α → (∀ i, (P i).natDegree ≤ e) → ∀ (v : FinitePlace K) (k : ℕ),
      (A : ℝ) * (1 + w561748 e α P + Real.log |(discr K : ℝ)| +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤ k → ∀ i : Fin n,
      (P i).eval (k : K) ≠ 0 →
      v (α i) ^ k * Real.exp (-(1 / ((t : ℝ) + 1)) * k * v818239 α) ≤ v (∑ j, (P j).eval (k : K) * α j ^ k)

def w970167 : Prop := ∀ n e d t : ℕ, 2 ≤ n → ∃ A : ℕ, w405192 n e d t A
def w146938 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n e d t : ℕ, 2 ≤ n → w405192 n e d t (A n e d t)
def w404594 : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ w146938 fun n e d t => A (n, e, d, t)

def w267443 (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ a x : Fin (n + 1) → K, (∀ i, a i ≠ 0) → ∑ i, a i * x i = 0 →
      w820413 (fun i => a i * x i) →
      v818239 x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * w655385 (fun i => a i * x i) +
        A * (1 + Real.log |(discr K : ℝ)| + v818239 a)

def w397018 : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, w267443 n d t A
def w988311 (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → w267443 n d t (A n d t)
def w430800 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ w988311 fun n d t => A (n, d, t)

def w548476 (n d C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ α : Fin n → F,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ → Real.log |(discr F : ℝ)| ≤ C * (1 + w819823 α)

def w043365 : Prop := ∀ n d : ℕ, ∃ C : ℕ, w548476 n d C
def w937905 (C : ℕ → ℕ → ℕ) : Prop := ∀ n d : ℕ, w548476 n d (C n d)
def w569268 : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ w937905 fun n d => C (n, d)

end w439130.v447140.v804606
