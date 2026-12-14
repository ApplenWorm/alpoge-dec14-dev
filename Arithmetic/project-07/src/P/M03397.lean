module
public import P.M88359

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

def w965632 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (v : Fin (𝓑.m + 1) → K),
    (∀ l l', v l * 𝓑.ω l' + 𝓑.ω l * v l' = ∑ a, aeval 𝓑.t (𝓑.table l l' a) * v a) → v = 0

def w944836 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K),
  (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 ∧ ∀ l',
    aeval 𝓑.t (Matrix.of fun l l' => 𝓑.table l l' 0).det * 𝓑.dual l' =
      ∑ c, aeval 𝓑.t (C ((𝓑.m + 1 : k)⁻¹) * (Matrix.of fun l l' => 𝓑.table l l' 0).adjugate c l') * 𝓑.ω c

def w100361 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r e : ℕ) (A : Matrix (Fin r) (Fin r) F[X])
  (H : ℝ), 0 ≤ H → (∀ i j, (A i j).natDegree ≤ e) → (∀ i j n, ht ((A i j).coeff n) ≤ H) →
    A.det.natDegree ≤ r * e ∧ (∀ n, ht (A.det.coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)) ∧
      ∀ i j, (A.adjugate i j).natDegree ≤ r * e ∧ ∀ n, ht ((A.adjugate i j).coeff n) ≤ (r + e + 2) ^ 4 * (1 + H)

def w950902 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p p' : F[X]) (e e' : ℕ) (H H' : ℝ), 0 ≤ H →
  0 ≤ H' → p.natDegree ≤ e → p'.natDegree ≤ e' → (∀ n, ht (p.coeff n) ≤ H) → (∀ n, ht (p'.coeff n) ≤ H') →
    ∀ n, ht ((p * p').coeff n) ≤ (e + e' + 2) ^ 2 * (1 + H + H')

def w219004 (n : ℕ) : ℕ := (n + 2) ^ 12

def w313944 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ w219004 n ∧ (∀ j, ht (q.coeff j) ≤ w219004 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ w219004 n ∧ ∀ j, ht ((c l b).coeff j) ≤ w219004 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.D (𝓑.ω l) = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def w629321 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (n : ℕ) (H : ℝ), 0 ≤ H → 𝓑.m ≤ n → (∀ l, 𝓑.d l ≤ n) →
    (∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) → ∃ (q : F[X]) (c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X]),
      q ≠ 0 ∧ q.natDegree ≤ w219004 n ∧ (∀ j, ht (q.coeff j) ≤ w219004 n * (1 + H)) ∧
      (∀ l b, (c l b).natDegree ≤ w219004 n ∧ ∀ j, ht ((c l b).coeff j) ≤ w219004 n * (1 + H)) ∧
      ∀ l, aeval 𝓑.t q * 𝓑.dual l = ∑ b, aeval 𝓑.t (c l b) * 𝓑.ω b

def w253205 : Prop := w965632 → w100361 → w313944

def w966475 : Prop := w944836 → w100361 → w629321

def w915016 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K),
  ∃ (w457693 : v354052 k K) (e : Fin (w457693.m + 1) ≃ Fin (𝓑.m + 1)), w457693.t = 𝓑.t⁻¹ ∧
    (∀ l, w457693.ω l = 𝓑.ω (e l) / 𝓑.t ^ 𝓑.d (e l)) ∧ (∀ l, w457693.d l = 𝓑.d (e l)) ∧
    (∀ f, w457693.D f = -(𝓑.t ^ 2 * 𝓑.D f)) ∧ (∀ l, w457693.dual l = 𝓑.t ^ 𝓑.d (e l) * 𝓑.dual (e l)) ∧
    ∀ l l' a j, ∃ j', (w457693.table l l' a).coeff j = (𝓑.table (e l) (e l') (e a)).coeff j'

def w818930 : Prop := w965632 → w944836 → w100361 →
  w950902 → w253205 → w966475 → w915016 → w555677

end w387988.w897473
