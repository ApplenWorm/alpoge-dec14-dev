import P.M39457
import P.M50898
import P.M53518
import P.M36082

noncomputable section

open MvPolynomial Metric w439130 w439130.V.w052580 w439130.w772194

namespace w341306

def w740875 : Prop := ∀ (n d N s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (x : Fin N → K)
  (g : Fin s → MvPolynomial (Fin N) k) (F : MvPolynomial (Fin n) K), 3 ≤ d → x ≠ 0 → (∀ l, (g l).IsHomogeneous e) →
  F.IsHomogeneous d → w209013 F → (∀ O : ValuationSubring K, Over k O → v795747.w193029 g e x O → v379426 O F) →
    (∃ h : GL (Fin n) (AlgebraicClosure K), ∀ α,
      IsAlgebraic k ((subst h.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      w816067 k p m (fun i => w733592.v440608 k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), Over k O → v795747.w311490 g e x O (w733592.v440608 k m τ (f i))

def w799124 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K) (f : K),
  (AlgebraicIndependent k τ → f ≠ 0 → w816067 k p m fun i => w733592.v440608 k m τ (f * v122109 τ i)) ∧
  ∀ (O : ValuationSubring K) (Z : Set K) (ρ : K), Over k O → Frame k O Z τ ρ → f * ρ ^ m ∈ O →
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧ (∀ a e i, z a e i ≠ 0 ∧ z a e i ∈ Z) ∧
      w733592.v440608 k m τ f =
        ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => w172914 k p (z a e) : w187923 k K p m)

def w023433 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∃ l, aeval x (ψ l) ≠ 0) →
  ∃ (Y : v827334 ℚ K) (Δ : w733592.w546665 Y) (j : Fin Δ.count) (π : Fin (Y.M + 1) → MvPolynomial ι ℚ),
    π 0 = 1 ∧ (∀ b, Y.x b = aeval x (π b)) ∧ Δ.weight j = 0 ∧
    (∀ O : ValuationSubring K, Over ℚ O → ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) ∨
      ∃ w, Δ.w148481 O j w ∧ O.valuation w < 1) ∧
    (∀ (F : Type) [Field F] [CharZero F] (T : Finset F) (y : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.w119656 T fun b => aeval y (π b)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (N : ℕ), 0 < N →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      (∀ O : ValuationSubring F, O.valuation (N : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        Δ.w233150 (fun b => aeval y (π b)) ≤ Module.finrank ℚ F * Real.log N

def w521420 : Prop := ∀ (k E ι : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Finite ι] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (δ : Fin p → Derivation k A A) (ξ : Fin p → E) (u : ι → E),
  Nonempty (v827334 k E) → A.FG → IsTranscendenceBasis k (fun i => (τ i : E)) →
  (∀ i j, δ i (τ j) = if i = j then 1 else 0) → (∀ i, ∃ D : Derivation k E E, ∀ x : A, (δ i x : E) = D x) →
  IsTranscendenceBasis k ξ →
  ∃ (t : E) (Δ : MvPolynomial (Fin p) k) (Z : v748001 p) (R : Subalgebra k E) (h : A ≤ R) (ev : v506607 p × ℂ → R →ₐ[k] ℂ),
    w744866 ξ t Δ Z ∧ (∀ i, u i ∈ R ∧ ∃ S : Polynomial (MvPolynomial (Fin p) k), w492717 ξ t S = aeval ξ Δ * u i) ∧
    (∀ S : Polynomial (MvPolynomial (Fin p) k), ∃ hS : w492717 ξ t S ∈ R,
      ∀ q ∈ Z.w715738, ev q ⟨_, hS⟩ = w021680 (w379750 S) q) ∧
    ∀ U σ, Z.w166675 U σ → (∀ a, AnalyticOnNhd ℂ (fun y => ev (y, σ y) a) U) ∧
      ∃ V : v506607 p → Matrix (Fin p) (Fin p) ℂ, ContinuousOn V U ∧ ∀ y ∈ U, (V y).det ≠ 0 ∧ ∀ (a : A) j,
        fderiv ℂ (fun y' => ev (y', σ y') (Subalgebra.inclusion h a)) y (w984732 j) =
          ∑ i, V y j i * ev (y, σ y) (Subalgebra.inclusion h (δ i a))

def w866665 : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (v506607 p)) (Φ : v506607 p → A →ₐ[k] ℂ) (g : v506607 p → ℂ)
  (V : v506607 p → Matrix (Fin p) (Fin p) ℂ), 0 < p → w309045 δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U → ContinuousOn V U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (w984732 j) = ∑ i, V y j i * Φ y (δ i a)) →
    w668776 U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, w171915 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

def v801307 : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p M m j r : ℕ)
  (x : Fin M → E) (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : v748001 p)
  (X : Fin M → Polynomial (MvPolynomial (Fin p) k)) (S : Fin r → Polynomial (MvPolynomial (Fin p) ℂ)),
  w744866 ξ t Δ Z → (∀ b, w492717 ξ t (X b) = aeval ξ Δ * x b) → LinearIndependent ℂ S →
  (∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ, ∀ q ∈ Z.w715738,
    ‖w021680 (S i) q‖ ^ 2 * w142498 (Z.v455516 (fun b => w379750 (X b)) 1 q) ^ m ≤ B * (1 + w142498 q.1) ^ j) →
      ∃ w : Fin r → E, LinearIndependent k w ∧ ∀ a, w884518 k x ξ m j (w a)

def w098372 : Prop := ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (Y : v827334 k E)
  (ξ : Fin p → E) (t : E) (Δ : MvPolynomial (Fin p) k) (Z : v748001 p)
  (X : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin p) k)) (w : v506607 p × ℂ → ℝ) (B : ℝ), 0 < p →
  IsTranscendenceBasis k ξ → w744866 ξ t Δ Z → X 0 = Polynomial.C Δ → (∀ b, w492717 ξ t (X b) = aeval ξ Δ * Y.x b) →
  Z.w815218 w →
  (∀ q ∈ Z.w715738, w q ≤ B + Real.log (1 + w142498 q.1) - Real.log (w142498 (Z.v455516 (fun b => w379750 (X b)) 1 q))) →
    ∃ (m : ℕ) (s : E), s ≠ 0 ∧ w884518 k Y.x ξ (m + 1) m s

def w049159 : Prop := ∀ (k E J : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] [Fintype J] [Nonempty J] (p : ℕ)
  (A : Subalgebra k E) [IsFractionRing A E] (τ : Fin p → A) (κ : J → Type) [∀ j, Fintype (κ j)] (a : ∀ j, κ j → A)
  (b : J → A), A.FG → (∀ j, b j ≠ 0 ∧ ∃ β, a j β ≠ 0) →
  ∃ (q : ℕ) (z : Fin (q + 1) → A) (Y : v827334 k E) (X : Fin (Y.M + 1) → A), z 0 ≠ 0 ∧
    IntermediateField.adjoin k (Set.range fun i => (z i : E) / z 0) = ⊤ ∧ (∀ i, Y.x i = (X i : E) / X 0) ∧
    (∀ W : (A →ₐ[k] ℂ) → ℝ, (∀ φ, 0 ≤ W φ) → (∀ j, ∃ B : ℝ, ∀ φ, W φ * ‖φ (b j)‖ ^ 2 ≤ B * ∑ β, ‖φ (a j β)‖ ^ 2) →
      ∃ B : ℝ, ∀ φ, W φ * ∑ i, ‖φ (X i)‖ ^ 2 ≤ B * ∑ i, ‖φ (z i)‖ ^ 2) ∧
    ∀ (O : ValuationSubring E) (m : ℕ) (s : E), (∀ i, ∃ i', O.valuation (s * (X i : E) ^ (m + 1)) ≤
      O.valuation (z i' : E) ^ m) → ∀ i j, ∃ β,
        O.valuation (s * (z 0 : E) * (v122109 τ i : A) * (b j : E) ^ (m + 1)) ≤ O.valuation (a j β : E) ^ (m + 1)

structure w182820 : Prop where
  w952221 : w733592.v071225 → w364395
  w316949 : w733592.w583400 → w212575
  w714957 : v795747.w941595 → w752521 → w874441
  reg : w733592.v719383 → w752521 → w799124
  w467865 : w023433
  w050123 : w733592.w151512 → w799124 → w023433 → w562887
  w130779 : w823593 → w316825 → w041309 → w817885 → w752521 → w521420
  w885508 : w566298 → w866665
  w129731 : w956144 → v801307
  below : w553140 → w230924 → v801307 → w098372
  w671104 : w049159
  w279075 : w365929 → w878916 → w521420 → w866665 → w098372 → w049159 → w217964
  w170296 : w101886 → w799124 → w740875
  w297848 : w733592.w665913 → w799124 → w023433 → w838732

structure w403962 : Prop where
  compactness : w733592.v071225
  w785602 : w733592.w583400
  evaluation : w733592.v719383
  w711123 : w733592.w151512
  w514618 : v795747.w941595
  w364208 : w823593
  w126121 : w316825
  w956520 : w041309
  w724627 : w817885
  w446973 : w566298
  w579457 : w956144
  w058465 : w878916
  w756031 : w553140
  w778920 : w230924
  w425308 : w365929
  w297123 : w733592.w665913

theorem w335914 (hm : w023567) (l : w682810) (g : w916778) (x : w182820) (a : w403962) :
    (v949511 ∧ w441542 ∧ w476367 ∧ w321121 ∧ w523715) ∧ w740875 ∧ w449748 :=
  have w510753 := x.reg a.evaluation l.w643805
  have w265582 : w403563 := ⟨x.w952221 a.compactness, x.w316949 a.w785602,
    x.w050123 a.w711123 w510753 x.w467865, x.w714957 a.w514618 l.w643805,
    x.w279075 a.w425308 a.w058465
      (x.w130779 a.w364208 a.w126121 a.w956520 a.w724627 l.w643805) (x.w885508 a.w446973)
      (x.below a.w756031 a.w778920 (x.w129731 a.w579457)) x.w671104⟩
  ⟨w846923 hm l w265582, x.w170296 (w516783 hm l w265582) w510753,
    w240704 g l.w561891 l.w137592 (l.w325157 l.w137592) (w516783 hm l w265582)
      (x.w297848 a.w297123 w510753 x.w467865)⟩

end w341306
