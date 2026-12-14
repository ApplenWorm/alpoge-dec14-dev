module
public import P.M40951

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Polynomial

def w619953 (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ w905459 (w449845 N c u0) (P N) (B N M)

def w513910 : Prop := ∃ B : ℕ → ℕ → ℕ, w859300 B

def w809945 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  w955737 A → w937905 C → w619953 w558593 (w315025 A C)

def w091193 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  w955737 A → w937905 C → w859300 (w692589 A C)

def w725907 : Prop := w282513 → w569268 → w012189

def w743403 : Prop := w282513 → w569268 → w903774

def w999529 : Prop := w282513 → w569268 → w328611

def w591090 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, w321188 α P k = 0) → ∀ i, P i = 0

def w458593 : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (w127038 N c).map (Int.castRingHom F) →
    ∀ j < m, w038387 N c (fun k => (k : F) ^ j * a ^ k)

def w990847 : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, w449845 N c u0 k = u0 k) ∧ w038387 N c (w449845 N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      w038387 N c s → w038387 N c t → (∀ k < N, s k = t k) → s = t

def w976328 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (w127038 N c) = 0 → w091271 (M + 1) x

def w637714 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, w091271 (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ w091271 (w620534 N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, w091271 (w620534 N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = w321188 α P k

def w565012 : Prop := w591090 → w637714

def w657961 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((w127038 (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, w091271 (M + 1) (α i)) ∧
      (∀ x : K, aeval x (w127038 (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      w091271 (w620534 (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, w091271 (w620534 (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (w449845 (N + 1) c u0 k : K) = w321188 α P k

def w948317 : Prop :=
  w458593 → w990847 → w976328 → w637714 → w657961

def w160102 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, w091271 R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def w115898 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, w091271 R (x j)) → w819823 x ≤ Real.log R

def w525530 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, w091271 (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, w091271 R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ w792472 β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, w091271 (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, w091271 (w103718 N M L R) ((Q s).coeff j)) ∧
      ∀ m, w321188 α P (L * m + r) = w321188 β Q m

def w713967 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, w091271 (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, w091271 (w620534 N M) ((P i).coeff j)) →
    ∀ r m, r < w558593 N → w822122 A C N M < m →
      w321188 α P (w558593 N * m + r) = 0 →
      ∀ m', w321188 α P (w558593 N * m' + r) = 0

def w852687 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), w160102 → w115898 →
    w525530 → w955737 A → w937905 C → w713967 A C

def w069125 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    w905459 (w449845 (N + 1) c u0) (w558593 (N + 1))
      (w558593 (N + 1) * (w822122 A C (N + 1) M + 1))

def w729227 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), w657961 → w713967 A C →
    w069125 A C

def w313933 : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    w449845 (N + 1) c u0 (k + 1) = w449845 N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def w231388 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), w313933 → w069125 A C →
    w619953 w558593 (w315025 A C)

def w176810 : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), w619953 P B → w859300 fun N M => B N M + P N

def w644945 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable w558593 ∧ Computable₂ (w315025 A C) ∧
      Computable₂ (w692589 A C)

def w092997 : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => w242764 q.1.1 q.1.2 q.2

def w376756 : Prop :=
  w092997 → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → w859300 B → w903774

def w934514 : Prop :=
  w092997 → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    w619953 P B → w328611

end w439130.v447140.v804606
