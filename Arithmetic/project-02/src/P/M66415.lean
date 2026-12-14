import P.M27564
import P.M17190
import P.M50454
import P.M86068
import P.M35625

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def w166840.comp (U : w166840 X n) (x : X) : w166840 X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def w166840.w593040 (U : w166840 X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def w166840.w090445 (U : w166840 X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.v832321 (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.w593040 (∑ i, a i • F i) x (l * μ) → a = 0

def w166840.v929462 (U : w166840 X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.v832321 ((c : ℝ) • U.α), U.w593040 f x μ → f z = 0}

def w166840.w948751 (U : w166840 X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.v832321 ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.v288850 (U.p x₀), x ≠ x₀ → f x = 0

def w616531 {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure w900437 : Prop where
  w228978 : v262492.w703683
  w421679 : v262492.w048809
  w668541 : v262492.w474839
  w118515 : v262492.w302928
  w562060 : v262492.w817057
  common : v262492.v232118
  w872865 : v262492.w612382
  w772576 : v262492.w696459
  w966067 : v262492.w106387
  w718213 : v262492.w310786
  evaluation : v262492.v719383
  w868101 : v262492.w345138
  w895571 : v262492.w397753
  w498291 : v262492.w389357
  w346223 : v262492.w599836
  dual : v262492.Dual
  lowerBound : v262492.v741303
  limit : v262492.v786994
  w938749 : v776857.w551207
  w085301 : v028199.w015050
  w134671 : v028199.w888288
  w207695 : v746865.w555688
  w072832 : v746865.w857359

def w768479 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : w166840 X n), U.w169128 → U.Δ = Δ → U.w948751 c

def v621234 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 → ∀ x ∈ U.Ω,
  (∀ f, U.w750543 f → ∃ q : MvPolynomial (Fin n) ℂ, U.w593040 (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.w593040 (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.w750543 f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.w593040 f.1 x μ

def w675827 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 → U.w948751 c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.v929462 c x μ ∩ U.v288850 ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.v832321 ((c : ℝ) • U.α) ∧ U.w593040 (g i) x μ) ∧ U.v929462 c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def w155150 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (g : Fin r → X → ℂ), U.w169128 →
  (∀ i, U.w418478 (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.w750543 (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def w498825 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : v506607 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def w579978 : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : v506607 n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : w166840 Y 1) (γ : Y → v506607 n) (i : Fin n), C.w712291 ∧ Continuous γ ∧
      (∀ l, C.w418478 fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def w027173 : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : w166840 Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (w616531 a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.v372544 (w616531 a b) d)

def w999577 : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : v298554 X) (U : w166840 X n)
  (C : w166840 Y 1) (ι : Y → X), A.w990291 U → C.w712291 → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.w418478 fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (w616531 ι (A.proj j))).Ω, N < ((C.pull (w616531 ι (A.proj j))).comp z).v957260

def w066002 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.w169128 → A.w990291 U →
  {ξ : v506607 n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.v752461 j → ℂ), (∀ i, (U.pull (A.proj j)).w418478 (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).v288850 ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).v288850 ξ, ∃ i, g i z ≠ 0

def w428741 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X n) (z : A.Z),
  U.w169128 → A.w990291 U → (∀ j, (U.pull (A.proj j)).w948751 c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).v929462 c (Quotient.mk'' z) μ).Finite

def w853353 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (g : Fin r → X → ℂ), U.w169128 →
  (∀ i, U.w418478 (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.w750543 (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def w277128 : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def w178262 : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)), U.w169128 →
  U.w948751 c → ∀ x ∈ U.Ω, (U.v929462 c x μ).Finite → U.w090445 c x μ ∧ (U.comp x).w090445 c x μ

def w015009 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X (n + 1)), U.w712291 →
  A.w990291 U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.v752461 i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).w090445 c w μ}) ≠ 0

def w847142 : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.w712291 → U.w021741 Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.w090445 c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.v832321 ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.w593040 σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.w907786 (Λ + (c / t : ℝ) • U.α)

def w703804 : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (Λ : X → ℝ), U.w712291 →
  U.w021741 Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.w090445 c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.w907786 (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.v832321 ((k : ℝ) • Λ), (∀ i, U.w593040 σ (x i) (k * μ)) → σ = 0

def w433251 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (x : Fin r → X),
  U.w712291 → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : w166840 X (n + 1)) (χ : X → ℝ),
    U.w575226 V 1 ∧ V.p = U.p ∧ V.v414791 χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.w021741 Λ → ∀ f ∈ V.v832321 (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.v832321 Λ, EqOn g f V.Ω ∧ ∀ i, U.w593040 g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.v372544 π d → U.w021741 L →
      dim ((U.pull π).v832321 (L ∘ π)) ≤ dim ((V.pull π).v832321 ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def v895175 : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X (n + 1)) (ψ : X → ℝ)
  (V : w166840 (A.v752461 i) (n + 1)) (L : A.v752461 i → ℝ), A.v475981 U ψ → V.w712291 → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.w021741 (ψ ∘ A.proj i) → V.v414791 L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.w090445 c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.w907786 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def w657308 : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X (n + 1))
  (z : A.v752461 i), U.w712291 → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.w021741 φ →
    r * ((U.pull (A.proj i)).comp z).w907786 (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).w907786 (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).v832321 (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.v791119 h)).v832321 (φ ∘ A.proj j))

def w262278 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U : w166840 X (n + 1)) (ψ L : X → ℝ),
  U.w712291 → A.v475981 U ψ → A.w990291 U → U.w021741 ψ → U.v414791 L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).v832321 (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.w907786 (L - (1 / 2 : ℝ) • ψ) + η)

def w169965 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (κ θ : X → ℝ) (m : ℝ), C.w169128 →
  C.v414791 κ → C.w021741 θ → 0 < m → (∀ σ a, C.w650034 σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    w253765 σ θ a → a = 0 ∨ a ≤ -m) → C.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.v838020 κ - 2 * C.v838020 θ / m ≤ 2 * C.w236986

def w283680 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U V : w166840 X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.w712291 → U.v414791 κ → U.v414791 θ → A.w060531 U θ →
  (∀ ε > (0 : ℝ), U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.w575226 V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in v094498 n,
      (A.N j).index * (n * V.v957260 + (V.w789529 κ - η)) ≤ 2 * ((V.pull (A.proj j)).v532100 L).w236986

def v809032 : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : v298554 X) (U V : w166840 X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.w736986 U ψ κ θ m → U.w098372 V (U.w392675 ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.v957260 + (n * V.v957260 + (V.w789529 κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.v957260 - (2 * n + 4) * k ^ n * ((n + 1) * V.w789529 U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.w907786 (κ + (k : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def w184280 : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : w166840 X (n + 1)) (Λ : X → ℝ),
  U.w712291 → U.w021741 Λ → U.v307400 Λ c → 0 < l → U.w098372 V' ((l : ℝ) • Λ) →
    ∃ V, U.w098372 V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.v957260 / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.w789529 U.α / l ^ n) ≤ V.v957260

def w279989 : Prop := v602443 → w900437 → w558446 → w768479

def w491069 : Prop := v602443 → v621234

def w882141 : Prop := v602443 → v621234 → w675827

def w261967 : Prop := v602443 → w155150

def w640533 : Prop := w900437 → w498825 → w579978

def w474759 : Prop := v602443 → w506709 → w027173 → w999577

def w289419 : Prop := v602443 → w506709 → w345582 → w579978 → w027173 → w999577 → w066002

def w422988 : Prop := v602443 → w506709 → w675827 → w155150 → w066002 → w428741

def w417523 : Prop := w155150 → w853353

def w825266 : Prop := v602443 → v621234 → w675827 → w853353 → w277128 → w178262

def w997360 : Prop := v602443 → w506709 → w768479 → w428741 → w178262 → w015009

def w275284 : Prop := v602443 → w900437 → w847142

def w933543 : Prop := v602443 → w900437 → w847142 → w703804

def w263455 : Prop := v602443 → w624524 → v621234 → w433251

def w750806 : Prop := v602443 → w900437 → w506709 → w703804 → w433251 → v895175

def w792442 : Prop := v602443 → w900437 → w506709 → w657308

def w895605 : Prop := v602443 → w900437 → w506709 → w015009 → v895175 → w657308 → w262278

def w076931 : Prop := v602443 → w900437 → w169965

def w316606 : Prop := v602443 → w624524 → w900437 → w506709 → w345582 → w169965 → w283680

def w939165 : Prop := v602443 → w624524 → w900437 → w506709 → w262278 → w283680 → v809032

def w832137 : Prop := v602443 → w900437 → w184280

def w661265 : Prop := v602443 → w900437 → v809032 → w184280 → w824210

structure w836271 : Prop where
  w078113 : w498825
  w621006 : w027173
  w355300 : w277128
  w078393 : w279989
  taylor : w491069
  w471713 : w882141
  w995279 : w261967
  w414553 : w640533
  w834323 : w474759
  uncovered : w289419
  w003109 : w422988
  primary : w417523
  w401233 : w825266
  w054922 : w997360
  w864057 : w275284
  w378514 : w933543
  w082196 : w263455
  star : w750806
  components : w792442
  deep : w895605
  w040035 : w076931
  w144795 : w316606
  between : w939165
  w693347 : w832137
  w912316 : w661265

theorem w836271.top (s : w836271) (l : v602443) (c : w624524) (p : w558446) (e : w900437) (v : w506709) (a : w345582) :
    w824210 := by
  have w078393 := s.w078393 l e p
  have taylor := s.taylor l
  have w471713 := s.w471713 l taylor
  have w995279 := s.w995279 l
  have w414553 := s.w414553 e s.w078113
  have w834323 := s.w834323 l v s.w621006
  have uncovered := s.uncovered l v a w414553 s.w621006 w834323
  have w003109 := s.w003109 l v w471713 w995279 uncovered
  have primary := s.primary w995279
  have w401233 := s.w401233 l taylor w471713 primary s.w355300
  have w054922 := s.w054922 l v w078393 w003109 w401233
  have w864057 := s.w864057 l e
  have w378514 := s.w378514 l e w864057
  have w082196 := s.w082196 l c taylor
  have star := s.star l e v w378514 w082196
  have components := s.components l e v
  have deep := s.deep l e v w054922 star components
  have w040035 := s.w040035 l e
  have w144795 := s.w144795 l c e v a w040035
  have between := s.between l c e v deep w144795
  have w693347 := s.w693347 l e
  have w912316 := s.w912316 l e between w693347
  exact w912316

end Core
end w439130.w705092
