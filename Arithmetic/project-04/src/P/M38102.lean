import P.M95767
set_option autoImplicit false

namespace w930540
open E291425

def v074912 (σ : ℕ) (a : w687479) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure v999155 (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, w201436 1 (d i)
  x : ι → Fin 2 → w687479
  W : Set (MvPolynomial (ι × Fin 2) w687479)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, v074912 σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, v074912 σ (x i j)
  w382262 : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, v074912 σ (A.coeff m)

def v999155.w238640 {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : v999155 σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).v718188 (D.x p.1) (n p.1) p.2) A = 0}

def v265048 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : v999155 σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.w238640 ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.w238640)

def w850933 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : v999155 σ ι), ∀ n ∈ D.w238640,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ w744256.v439092 n₀ V ∧ w744256.v439092 n₀ V ⊆ D.w238640

end w930540
