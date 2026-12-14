import P.M58522
import P.M63038
import P.M00897
import P.M27893

set_option autoImplicit false
noncomputable section
namespace w258468.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open w803620 (w558999 w046856 w170348 w988133 v021549 v810589 v775441)
open w803620.v893965 (v468098 v566686)
open w258468.W (w199358)
open w258468.S (w390524 w022064)
open w756626 (v071449 w179820 w997872 U)
open w955610 (w001567)
open Fintype (card)
open w848704 (w687479 w508020)
def w850611 (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ w199358 k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra w687479 K]
def v795964 (T : Set (MvPolynomial (ι ⊕ ν) w687479)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def w751243 (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) w687479, v071449 n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def w817750 (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra w687479 K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) w687479) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra w687479 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, v071449 s A) → p K ι N T κ
def v805736 : Prop := w850611 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, w077334.w618655.w854558 g (x ∘ T) (x b)) → w909576 ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → w001567 ℚ x ≤ w001567 ℚ y →
    w077334.w618655.w536890 C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def w380013 : Prop := w850611 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra w687479 K] [Fintype σ] (w : σ → K), w179820 g w → w909576 w687479 (adjoin w687479 (range w)) → adjoin w687479 (range w) ≠ ⊥ →
  ∃ P ∉ w001567 w687479 w, v071449 C P ∧ ∀ y : σ → w687479, (∀ i, y i ∈ w930540.w036667 g) → w001567 w687479 w ≤ w001567 w687479 y → eval y P = 0
def w273120 : Prop := ∀ (K ι : Type) [Field K] [Algebra w687479 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, w179820 n ξ ∧ w997872 (G n) (w001567 w687479 ξ) t
def w642896 : Prop := w988133 fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → w001567 k η ≤ w001567 k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ w390524 F' w' → w909576 F' L' → w909576 F L
def w232692 : Prop := w872511.w380666 → w850611 7 3 fun s C => w817750 s fun K ι _ _ _ _ T κ => ∀ η : ι → K, w179820 s η → w997872 C (w001567 w687479 η) κ → (∃ e, w803620.v893965.w685947 e (v795964 T κ)) → ∃ e, w803620.v893965.w685947 e (v795964 T η)
def w056011 : Prop := w558999 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => w022064 β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ w390524 k (w p)}
  v021549 k L → w508020 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, w909576 k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def w681509 : Prop := w850611 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra w687479 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → w756626.w673381 s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ w001567 K p ∧ ∀ l, w751243 C κ (p l)
def w639525 : Prop := w872511.w380666 → w850611 7 4 fun s C => w817750 s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ v795964 T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), w909576 K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, w751243 C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def w564082 : Prop := w850611 7 2 fun s C => w988133 fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → v775441 Ω R → v810589 F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.w117227 k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → w909576 F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ w909576 Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def w348284 : Prop := w872511.w380666 → w069932 → w850611 8 1 fun s C => w817750 s fun K _ _ _ _ N T η => w179820 s η → (∃ e, w803620.v893965.w685947 e (v795964 T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ v795964 T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ v795964 T η) → w001567 w687479 (Sum.elim η ξ) ≤ w001567 w687479 (Sum.elim η x)) ∧
    ∃ W ≤ adjoin w687479 (range (Sum.elim η ξ)), W ≠ ⊥ ∧ w909576 w687479 W
def w218252 : Prop := w872511.w380666 → w069932 → w850611 19 3 fun s C => w817750 s fun K ι _ _ _ N T η => w179820 s η → (∃ e, w803620.v893965.w685947 e (v795964 T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) w687479, v071449 C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ v795964 T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), w001567 w687479 η ≤ w001567 w687479 (fun i => (κ i : w687479)) →
    (∀ i, (fun l => (x (i, l) : w687479)) ∈ v795964 T fun i => (κ i : w687479)) → eval (fun o => ((Sum.elim κ x o : ℚ) : w687479)) P = 0
def w317678 (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := w850611 k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def w182884 : Prop := w872511.w380666 → w069932 → w317678 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, w803620.v893965.w685947 e X) → v820467 C Ω X
def w472418 : Prop := w850611 7 3 fun s C => w558999 fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), v468098 s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, v468098 C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def w696546 : Prop := w872511.w380666 → w069932 → w317678 21 1 fun s C Ω X => v468098 s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ v566686 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v468098 C Z ∧ ∀ e, ¬ w803620.v893965.w685947 e Z
def w090124 : Prop := w872511.w380666 → w069932 → v819083.v419420 ∧ v819083.w805659 ∧ v819083.v028199
end w258468.Y
