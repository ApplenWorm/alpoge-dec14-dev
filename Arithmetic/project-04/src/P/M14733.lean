import P.M01751
import P.M83913
import P.M65803

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w541206
open Cone

variable {g : ℕ}

def w569116.v812463 {R : Type} [CommRing R] {N : ℕ} (C : w569116 R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def w569116.w232148 {R : Type} [CommRing R] (C : w569116 R g) (S : Finset ℕ) : Prop :=
  C.v225906 ∧ C.v307400 ∧ C.v645707 ∧ C.w658876 = S

structure w012522 (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = w740608 g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.w739387 ↔ co p ∈ w767092 g
  w849280 : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | w147810 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : w569116 L g, C.w232148 S₀ ∧ C.v812463 co = x
  w382262 : ∀ (L : Type) [Field L] [CharZero L] (C : w569116 L g), C.w232148 S₀ → ∀ z,
    z ∈ Q.w382262 (C.v812463 co) ↔ ∃ b D, C.w869807 (cell z.1) b D ∧ D.v812463 co = z.2
  w199536 : ∀ (L : Type) [Field L] [CharZero L] (C : w569116 L g) S b, C.w232148 S₀ → Q.w869807 (C.v812463 co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.v812463 co) b) (pderiv (Sum.inr l) (Q.w333840 S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : w569116 R g) S, IsUnit (small g : R) → D.v225906 → D.v645707 → D.w658876 = cell S →
    D.w184541 fun l => aeval (D.v812463 co) (Q.δ S l)

def v636811 : Prop := ∀ G G', v383889 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → w147810 g S₀ →
  ∃ Q co cell, w012522 g S₀ Q co cell ∧ Q.v074912 (G' g)

def w717738 (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → w012522 g S₀ Q co cell → P Q

def w163708 (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.w884527 (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.v149832 (ρ ∘ x) →
      (∀ a, Q.w098372 (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.w767388 (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def w209592 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.v602443 → Q.w884527 x → Q.v149832 (algebraMap K L ∘ x) → (Q.w382262 (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      w163708 Q x' w (Q.v538031 c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def v668546 {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (w772194.w142498 fun l => ρ x (w l))

def w436393 : Prop := ∀ g S₀ Q co cell, 0 < g → w012522 g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : w569116 R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : w166840 X n) (ρ : X → R →+* ℂ), C.w232148 S₀ → 0 < m → w163708 Q (C.v812463 co) w m → U.w169128 →
  (∀ a, U.w418478 fun x => ρ x a) → w013670 U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (v668546 ρ (w 0) - v668546 ρ (w 1))) (v668546 ρ (w 2) - v668546 ρ (w 3))

def w569116.v296260 (C : w569116 ℂ g) : ℝ := ∑ p ∈ w740608 g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def v755423 : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (C : X → w569116 ℂ g)
  (ψ : X → ℝ), 0 < g → U.w712291 → U.w021741 ψ → (∀ j w, U.w418478 fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).w232148 S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.w650034 σ → ∃ N e C', w887255 (C ∘ σ) N e C' ∧ w253765 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.w618655 ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).v296260) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def w746099 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, w147810 g S₀ → ∃ Q co cell, w012522 g S₀ Q co cell ∧ Q.w834680 r ε B) →
    w803467 g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def w892881 : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → w803467 g s (1 / (s + 1)) (ack 19 (s + 5))

end w439130.w705092.w541206
