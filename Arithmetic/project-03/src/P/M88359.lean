module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v354052.w792852 (𝓑 : v354052 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def v354052.w135738 (𝓑 : v354052 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def w849192 {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def v354052.v615937 (𝓑 : v354052 k K) (a b : 𝓑.v185394) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section w976575
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def v354052.w158538 (𝓑 : v354052 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def v354052.w520522 (𝓑 : v354052 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end w976575

def w364483 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), w030724 k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  v024771 k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def w813435 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), w030724 k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  v024771 k t s → v024771 k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        w849192 (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def w995275 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), v686540 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.w158538 n H' 𝓑.w792852 (𝓑.s a)) ∧
    (∃ n H', 𝓑.w520522 n H' 𝓑.w135738 (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.w158538 n H' (w849192 𝓑.w792852) (𝓑.v615937 a b)) ∧
    ∃ n H', 𝓑.w520522 n H' (w849192 𝓑.w135738) (𝓑.t ^ 6 * 𝓑.v615937 a b)

def w545693 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def w770918 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), v686540 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.w158538 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.w792852 i) ∧
        𝓑.w520522 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.w135738 i)) ∧
      ∀ a, 𝓑.w158538 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.w520522 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def w483119 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), v686540 𝓑 P y g H → ∀ a b,
    𝓑.w158538 (G g) (G g * (1 + H)) 𝓑.w792852 (𝓑.s a) ∧
    𝓑.w520522 (G g) (G g * (1 + H)) 𝓑.w135738 (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.w158538 (G g) (G g * (1 + H)) (w849192 𝓑.w792852) (𝓑.v615937 a b) ∧
    𝓑.w520522 (G g) (G g * (1 + H)) (w849192 𝓑.w135738) (𝓑.t ^ 6 * 𝓑.v615937 a b)

def w833478 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), v686540 𝓑 P y g H → ∀ (O : v566686 F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (v080867 O 𝓑.t) ≤ 1 → ∀ l, w326854 w (G g) (v080867 O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (v080867 O 𝓑.t) → ∀ l, w326854 w (G g) (v080867 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def w570404 : Prop := w364483 → w813435 → w995275

def w555677 : Prop := w648276 → ∀ G, w767388 G → w770918 G^[3]

def w826472 : Prop := w648276 → w995275 → w545693 → ∀ G, w767388 G →
  w770918 G → w483119 G^[3]

def w709158 : Prop := w648276 → w189488 → ∀ G, w767388 G → w833478 G^[3]

def w788579 : Prop := w648276 → w189488 → w389901 → ∀ G G', Lift G G' → w592678 G →
  w483119 G^[9] → w833478 G^[3] → w431695 G'

def w960686 : Prop := w364483 → w813435 → w570404 → w545693 →
  w555677 → w826472 → w709158 → w788579 → w648276 → w633369

end w387988.w897473
