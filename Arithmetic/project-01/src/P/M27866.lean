import P.M46917
import P.M89907
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)

def w445496 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ w456828.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)), 2 ≤ T → w943908 S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι w687479)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (z : ι → Ω), Top S z → w001567 w687479 z ∈ Ps) ∧ ∀ a : ι → w687479, w662836 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ w001567 w687479 z ≤ w001567 w687479 a
def w387708 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ w456828.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ v658437 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ w687479, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def w744897 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ w456828.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω), 2 ≤ T → w943908 S T → Top S z → ∃ r : MvPolynomial ι w687479, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → w687479, w662836 S a → eval a r ≠ 0 → w001567 w687479 z ≤ w001567 w687479 a
def w460285 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ w456828.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z →
  (∀ i, w851393 w687479 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ w687479, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, w357067 w687479 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      w357067 w687479 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def w928044 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 20 N, ∀ (T : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  w943908 S T → v658437 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, w851393 w687479 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def w032255 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 20 N, ∀ (T : ℕ) (S : Set (w260135 N)), 2 ≤ T → w943908 S T → ∃ q q' : w047994 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → w687479, w662836 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), v658437 ξ ∧ v658437 η ∧
      w662836 S (Sum.elim ξ η) ∧ w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b)
def w455825 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 20 N, ∀ (T : ℕ) (S : Set (w260135 N)) (Φ : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField w687479 Ω), 2 ≤ T → w943908 S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (v089970 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, w851393 w687479 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin w687479 (Set.range (v089970 Φ η))) → (∃ l, ¬ w851393 w687479 ξ (v089970 Φ η l)) → Φ.d ≤ T ^ c
def w230396 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 20 N, ∀ (T : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  w943908 S T → Top S (Sum.elim ξ η) → v658437 ξ → (∀ l, w851393 w687479 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank w687479 (w720778 w687479 ξ η p a) ∧
      finrank w687479 (w720778 w687479 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def w463976 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def w806081 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 40 N, ∀ E p₀ D θ (μ : w693077 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → w687479) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → v658437 ξ → w043594 E R ψ B → aeval η B ≠ 0 →
  w582796 ξ η (Φ.d ^ c) (fun a b => w943200 Φ H a ∧ w943200 Φ' H b ∧ μ.v641011 cc ψ a b ≤ β₀) → ∃ q : w260135 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      w943200 Φ H a → w943200 Φ' H b → μ.v641011 cc ψ a b ≤ β₀ + 1 / R
def w275243 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 40 N, ∀ (S : Set (w260135 N)) (Φ Φ' : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → w943908 S R → Top S (Sum.elim ξ η) →
  v658437 ξ → (∀ l, w851393 w687479 ξ (η l)) →
  w582796 ξ η (Φ.d ^ c) (fun a b => w193074 Φ U a ∧ w193074 Φ' U b ∧ v679732 (v089970 Φ a) ≤ U ∧ ∀ l, v154339 (v089970 Φ' b l) ≤ h₀) →
  ∃ q : w260135 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → w193074 Φ U a → w193074 Φ' U b →
      ∀ l, v154339 (v089970 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + v679732 (v089970 Φ a))
def w968230 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : v838904 K N e) (X Y : Set (v954643 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.v006515 X Y → w135607 U X → w135607 U Y → v893965 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * v679732 a ≤ v679732 (v089970 g a) + e ^ c * U
def w418566 : Prop := ∀ N, ∃ c ≤ w456828.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : v838904 K N e) (X Y : Set (v954643 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.v006515 X Y → w135607 U X → w135607 U Y → v893965 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      v405171 g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • v080706 a ∈ X → ∀ i,
        v154339 (w514042 g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def w443455 : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ w456828.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : w875043 N L W c₀ (W ^ k), ∃ (q q' : w047994 N) (G : Fin N → w047994 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end w901613.K
