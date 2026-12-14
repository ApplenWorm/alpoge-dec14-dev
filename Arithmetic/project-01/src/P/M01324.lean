import P.M39456
import P.M98392
import P.M41518
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)

section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {N : ℕ}
def v080706 {R : Type} [One R] (a : Fin N → R) : Fin (N + 1) → R := Fin.cons 1 a
def den (f : E291425.v838904 k N) (a : Fin N → Ω) : Ω := f.v987712 (v080706 a) 0
def v089970 (f : E291425.v838904 k N) (a : Fin N → Ω) : Fin N → Ω := fun l => f.v987712 (v080706 a) l.succ / den f a
variable (k) in
def v857391 (z : ι → Ω) : ℕ∞ := (AlgebraicIndependent.matroid k Ω).eRk (Set.range z)
variable (k) in
def w851393 (z : ι → Ω) (a : Ω) : Prop := IsAlgebraic (Algebra.adjoin k (Set.range z)) a
def w662836 (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := ∀ q ∈ S, aeval z q = 0
def w943908 (S : Set (MvPolynomial ι k)) (T : ℕ) : Prop := ∀ q ∈ S, q.totalDegree ≤ T
def Top (S : Set (MvPolynomial ι k)) (z : ι → Ω) : Prop := w662836 S z ∧ ∀ (Ω' : Type) [Field Ω'] [Algebra k Ω'] [IsAlgClosed Ω']
  (z' : ι → Ω'), w662836 S z' → w001567 k z' ≤ w001567 k z → v857391 k z' ≤ v857391 k z
variable (k) in
def w357067 [Fintype ι] (z : ι → Ω) (D : ℕ) (a : Ω) : Prop :=
  ∀ O : ValuationSubring Ω, Over k O → O.valuation a ≤ max 1 (w874281 O z) ^ D
variable (k) in
def w720778 (ξ η : Fin N → Ω) (p q : ℕ) : Submodule k Ω := Submodule.span k
  {a | ∃ A B : MvPolynomial (Fin N) k, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ a = aeval ξ A * aeval η B}
end
abbrev w047994 (N : ℕ) := MvPolynomial (Fin N) w687479
abbrev w260135 (N : ℕ) := MvPolynomial (Fin N ⊕ Fin N) w687479
abbrev v658437 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] (ξ : ι → Ω) : Prop := AlgebraicIndependent w687479 ξ
def w878349 {ι : Type} (E : IntermediateField ℚ w687479) (A : MvPolynomial ι w687479) : Prop := ∀ m, A.coeff m ∈ E

def w792351 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)), 2 ≤ T → w943908 S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι w687479)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (z : ι → Ω), Top S z → w001567 w687479 z ∈ Ps) ∧ ∀ a : ι → w687479, w662836 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ w001567 w687479 z ≤ w001567 w687479 a
def v511044 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ v658437 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ w687479, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def w979360 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω), 2 ≤ T → w943908 S T → Top S z → ∃ r : MvPolynomial ι w687479, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → w687479, w662836 S a → eval a r ≠ 0 → w001567 w687479 z ≤ w001567 w687479 a
def w299484 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c : ℕ, ∀ (T : ℕ) (S : Set (MvPolynomial ι w687479)) (Ω : Type) [Field Ω]
  [Algebra w687479 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι w687479), 2 ≤ T → w943908 S T → Top S z →
  (∀ i, w851393 w687479 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ w687479, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, w357067 w687479 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      w357067 w687479 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def w008321 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  w943908 S T → v658437 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, w851393 w687479 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def w245507 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)), 2 ≤ T → w943908 S T → ∃ q q' : w047994 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → w687479, w662836 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), v658437 ξ ∧ v658437 η ∧
      w662836 S (Sum.elim ξ η) ∧ w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim a b)
def w390190 : Prop := ∀ N (Φ : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (η : Fin N → Ω),
  den Φ η ≠ 0 → ∀ l, w851393 w687479 (v089970 Φ η) (η l)
def w969794 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)) (Φ : E291425.v838904 w687479 N) (Ω : Type) [Field Ω] [Algebra w687479 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField w687479 Ω), 2 ≤ T → w943908 S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (v089970 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, w851393 w687479 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin w687479 (Set.range (v089970 Φ η))) → (∃ l, ¬ w851393 w687479 ξ (v089970 Φ η l)) → Φ.d ≤ T ^ c
def w719271 : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (a : Ω), IsAlgebraic F a →
  (∀ g : Ω ≃ₐ[F] Ω, g a = a) → a ∈ (algebraMap F Ω).range
def w164138 : Prop := ∀ N (E : IntermediateField ℚ w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] (η : Fin N → Ω)
  (s : Ω) (A B : w047994 N) (T : ℕ), v658437 η → B ≠ 0 → A.totalDegree ≤ T → B.totalDegree ≤ T → aeval η B * s = aeval η A →
  (∀ g : Ω ≃+* Ω, (∀ c ∈ E, g (algebraMap w687479 Ω c) = algebraMap w687479 Ω c) → (∀ l, g (η l) = η l) → g s = s) →
    ∃ A' B' : w047994 N, w878349 E A' ∧ w878349 E B' ∧ B' ≠ 0 ∧ A'.totalDegree ≤ T ∧ B'.totalDegree ≤ T ∧ aeval η B' * s = aeval η A'
def w303248 : Prop := ∀ N (Ω Ω' : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra w687479 Ω'] (ξ : Fin N → Ω)
  (w005195 η' : Fin N → Ω'), v658437 ξ → v658437 w005195 → (∀ l, w851393 w687479 w005195 (η' l)) →
    ∃ η : Fin N → Ω, w001567 w687479 (Sum.elim ξ η) = w001567 w687479 (Sum.elim w005195 η')
def w942768 : Prop := ∀ N, ∃ c : ℕ, ∀ (T : ℕ) (S : Set (w260135 N)) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  w943908 S T → Top S (Sum.elim ξ η) → v658437 ξ → (∀ l, w851393 w687479 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank w687479 (w720778 w687479 ξ η p a) ∧
      finrank w687479 (w720778 w687479 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def w681911 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

end w901613.K
