import P.M48309
import P.M19584

noncomputable section

open Polynomial Function
open scoped Classical

namespace w439130.w811478

open w439130.V.w052580

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {e n : ℕ}

def w163534 (D : Derivation k K K) (f : K[X]) : K[X] := f.sum fun i a => monomial i (D a)
def v066965 [NeZero n] (Z : w674267 K e n) (D : Fin e → Derivation k K K) : K :=
  w994374 Z.f (fun i => w163534 (D i) Z.f) / (Z.v490912 - 1)
def w101243 (z : Fin e → K) (D : Fin e → Derivation k K K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0
structure v645707 (k : Type) [Field k] [Algebra k K] (Z : w674267 K e n) : Prop where
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  gen : IntermediateField.adjoin k (Set.range Z.x) = ⊤
  dim : w502629 k K e
def Over (Z : w674267 K e n) (Z' : w103285 (AlgebraicClosure K) e n) : Prop :=
  Z'.f = Z.f.map (algebraMap K _) ∧ ∀ a, Z'.x a = algebraMap K _ (Z.x a)
def w067722 (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e) : Prop :=
  (∀ i, z i ∈ O) ∧ z i₀ ≠ 0 ∧ O.valuation (z i₀) < 1 ∧ (∀ y : K, y ≠ 0 → ∃ m : ℤ, O.valuation y = O.valuation (z i₀) ^ m) ∧
    ∀ P : MvPolynomial {i // i ≠ i₀} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => z i.1) P) = 1
end

def w647378 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e : ℕ), 1 ≤ e → w502629 k K e →
    (⊤ : IntermediateField k K).FG → P k K e

def v342224 : Prop := w647378 fun k K _ _ _ e => ∀ O : ValuationSubring K, w556954 k e O →
  ∃ (z : Fin e → K) (i₀ : Fin e), w067722 k O z i₀
def w746031 : Prop := w647378 fun k K _ _ _ e => ∀ (O : ValuationSubring K) (z : Fin e → K) (i₀ : Fin e),
  w067722 k O z i₀ → ∃ D : Fin e → Derivation k K K, w101243 z D ∧ (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    ∀ δ : Derivation k K K, δ = ∑ i, δ (z i) • D i
def Frame : Prop := w647378 fun k K _ _ _ e => ∀ O : ValuationSubring K, w556954 k e O →
  ∃ (v : AbsoluteValue (AlgebraicClosure K) ℝ) (q : ℝ) (z : Fin e → K) (i₀ : Fin e) (D : Fin e → Derivation k K K)
    (D' : Fin e → Derivation k (AlgebraicClosure K) (AlgebraicClosure K)), w733139 v ∧ 0 < q ∧ q < 1 ∧
    (∀ y : K, y ∈ O ↔ v (algebraMap K _ y) ≤ 1) ∧ v (algebraMap K _ (z i₀)) = q ∧
    (∀ y : K, y ≠ 0 → ∃ m : ℤ, v (algebraMap K _ y) = q ^ m) ∧ (∀ i, z i ∈ O) ∧ w101243 z D ∧
    (∀ i, ∀ y ∈ O, D i y ∈ O) ∧
    (∀ i y, D' i (algebraMap K _ y) = algebraMap K _ ((if i = i₀ then z i₀ else 1) * D i y)) ∧
    ∀ i h, v (D' i h) ≤ v h
def v095650 : Prop := w647378 fun k K _ _ _ e => ∀ (ι : Type) (y : ι → K) (m : ℕ) (H : K)
  (Ω : (Fin e → Derivation k K K) → K), IntermediateField.adjoin k (Set.range y) = ⊤ → H ≠ 0 →
  (∀ (A : Matrix (Fin e) (Fin e) K) D, Ω (fun i => ∑ j, A i j • D j) = A.det * Ω D) →
  (∀ z D, w101243 z D → Ω D ≠ 0) →
  (∀ O : ValuationSubring K, w556954 k e O → ∃ z D, (∀ i, z i ∈ O) ∧ w101243 z D ∧ Ω D ^ m * H ∈ O ∧
    ∀ a, Ω D ^ m * H * y a ∈ O) → w776944 k K e

def w466041 (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n], w674267 K e n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (Z : w674267 K e n),
    v645707 k Z → P k K e n Z

def v232698 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (e n : ℕ) [NeZero n] (f : K[X]), 1 ≤ e →
  e + 2 ≤ n → w356741 k (e + 1) n f → ∃ Z : w674267 K e n, v645707 k Z
def w432956 : Prop := w466041 fun k K _ _ _ e _ _ Z => ∀ (z : Fin e → K) (D : Fin e → Derivation k K K), w101243 z D →
  w994374 Z.f (fun i => w163534 (D i) Z.f) ≠ 0
def w439798 : Prop := w466041 fun _ _ _ _ _ _ _ _ Z => Z.v490912 ≠ 1
def w597018 : Prop := w466041 fun _ _ _ _ _ _ _ _ Z => ∃ Z', Over Z Z'
def w832689 : Prop := w466041 fun k K _ _ _ e n _ Z => ∀ S, 2 ≤ e → e + 3 ≤ n → w748991 e n S →
  ∀ O : ValuationSubring K, w556954 k e O → ∃ (z : Fin e → K) (D : Fin e → Derivation k K K),
    (∀ i, z i ∈ O) ∧ w101243 z D ∧ v066965 Z D ^ (v668546 e n * (v668546 e n + 1)) * Z.v054334 S ^ (v668546 e n + 1) ∈ O ∧
    ∀ a, v066965 Z D ^ (v668546 e n * (v668546 e n + 1)) * Z.v054334 S ^ (v668546 e n + 1) * Z.x a ∈ O

def v208295 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (d n : ℕ) (f : K[X]),
  2 ≤ d → 0 < n → f.natDegree = d → IsPeriodicPt (fun z => f.eval z) n 0 → f.eval 0 = 1 →
  IntermediateField.adjoin k (Set.range f.coeff) = ⊤ → ∀ s : Fin d → K, ¬ AlgebraicIndependent k s
def w973974 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∀ u : Fin (d - 1) → Fin (d + 1), ∃ Ψ : MvPolynomial (Fin (d - 1)) F, Ψ ≠ 0 ∧ ∀ f : F[X], f.natDegree = d →
    minimalPeriod (fun z => f.eval z) 0 = n → f.eval 0 = 1 → MvPolynomial.eval (fun i => f.coeff (u i)) Ψ = 0
def w454705 : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], 3 ≤ d → d + 2 ≤ n →
  ∃ Ψ : MvPolynomial (Fin (d + 1)) F, Ψ ≠ 0 ∧ ∀ (f : F[X]) (x : F), f.natDegree = d →
    minimalPeriod (fun z => f.eval z) x = n → MvPolynomial.eval (fun i : Fin (d + 1) => f.coeff i) Ψ = 0

structure w836271 : Prop where
  w787435 : w271827
  w905669 : w271827 → w708911
  w199536 : w708911 → v722125
  w290733 : v878938
  steps : v878938 → w175802
  w965786 : v878938 → v995985 → w740555
  classes : v878938 → v995985
  dual : Dual
  w184962 : Dual → w855203
  edge : v883623
  trace : v581810
  lift : v878938 → Lift
  back : v878938 → v883623 → v581810 → Lift → w998960
  w056342 : v722125 → v878938 → v995985 → Dual → v883623 → v581810 → Lift → w676137
  below : v878938 → v995985 → Dual → v883623 → v581810 → Lift → w098372
  isometric : w740555 → w855203 → v883623 → w998960 → w676137 → w098372 → v124802
  minor : v379730
  covolume : Dual → v581810 → v124802 → v379730 → v975391
  w626861 : v975391 → w194860
  smooth : v722125 → v379730 → v374654
  count : v028199
  w333755 : v878938 → v028199 → w062611
  cases : v878938 → w175802 → v995985 → w062611 → v215992
  theta : v878938 → w175802 → w062611 → v215992 → v821188
  extra : v878938 → w175802 → w062611 → v262029
  regular : v878938 → w175802 → w062611 → v215992 → v821188 → v262029 → v703907
  w841228 : w872244
  discrete : v342224
  w990904 : w746031
  frame : v342224 → w746031 → Frame
  w122139 : v095650
  w370779 : v232698
  w973960 : w432956
  w841801 : v374654 → w432956 → w439798
  w630204 : w597018
  w041870 : v878938 → w194860 → v374654 → v703907 → Frame → w432956 → w439798 → w597018 → w832689
  w419554 : w872244 → v095650 → v232698 → w432956 → w439798 → w597018 → w832689 → w909576
  dimension : v208295
  w737553 : w610358 → w909576 → v208295 → w973974
  w368091 : w973974 → w454705
  w031708 : w351061.w034135 → w454705 → w807813
  w129731 : v801307
  w701285 : Exists
  dense : v527894

theorem w836271.w338941 (h : w836271) : w909576 ∧ v801307 ∧ Exists := by
  have hr := h.w199536 (h.w905669 h.w787435)
  have hg := h.w290733
  have hs := h.steps hg
  have hc := h.classes hg
  have hl := h.lift hg
  have hi := h.isometric (h.w965786 hg hc) (h.w184962 h.dual) h.edge (h.back hg h.edge h.trace hl)
    (h.w056342 hr hg hc h.dual h.edge h.trace hl) (h.below hg hc h.dual h.edge h.trace hl)
  have ht := h.w626861 (h.covolume h.dual h.trace hi h.minor)
  have hm := h.smooth hr h.minor
  have hra := h.w333755 hg h.count
  have hca := h.cases hg hs hc hra
  have w795422 := h.regular hg hs hra hca (h.theta hg hs hra hca) (h.extra hg hs hra)
  have w713276 := h.w841801 hm h.w973960
  exact ⟨h.w419554 h.w841228 h.w122139 h.w370779 h.w973960 w713276 h.w630204
    (h.w041870 hg ht hm w795422 (h.frame h.discrete h.w990904) h.w973960 w713276 h.w630204), h.w129731, h.w701285⟩

theorem w836271.w187683 (h : w836271) (hB : w610358) (hM : w351061.w034135) :
    w807813 ∧ v527894 :=
  ⟨h.w031708 hM (h.w368091 (h.w737553 hB h.w338941.1 h.dimension)), h.dense⟩

end w439130.w811478
