import P.M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

def w698173 : Prop := ∀ (n : ℕ) (O : Set (v506607 n)) (h : v506607 n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : v506607 n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + w142498 ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def w551207 : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + w142498 ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + w142498 ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def w389304 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.w418478 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.w418478 f → U.w418478 g → U.w418478 (f + g) ∧ U.w418478 (f * g)) ∧
  (∀ f g, U.w418478 f → EqOn f g U.Ω → U.w418478 g) ∧
  ∀ f, U.w418478 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.v288850 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def w458000 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.w169128 → (∀ i, U.w418478 (W i)) → (∀ x ∈ U.Ω, 0 < v728589 W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * v728589 W x

def w060937 : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = v728589 f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def v047039 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (B : X → ℝ), U.w169128 →
  U.w026923 B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.w166675 (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + w142498 ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def v864631 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (h : X → ℂ), U.w712291 →
  U.w418478 h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.w418478 (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.w418478 (f i)) → U.Indep f h → U.w418478 g → U.w418478 g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def w462537 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (f : X → ℂ), U.w169128 →
  U.w418478 f → ∃ D : Fin n → X → ℂ, (∀ j, U.w418478 (D j)) ∧ ∀ O σ, U.w166675 O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def v036057 {X : Type} {n : ℕ} (U V : w166840 X n) : w166840 X n := ⟨V.Ω, U.p, U.Δ⟩

def w035688 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : w166840 X n) (J : X → ℂ), U.w712291 →
  U.w575226 V J → V.w712291 ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.v372544 π d → V.v372544 π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((v036057 U V).pull π).w750543 f ↔ (V.pull π).w750543 f) ∧
      ∀ f, (U.pull π).w418478 f → (V.pull π).w418478 f

def w869495 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : w166840 X n) (J : X → ℂ), U.w712291 →
  U.w575226 V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.v296260 g = U.v296260 fun x => ‖J x‖ₑ ^ 2 * g x

def w315042 : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (w940834 (e i) r) ∧
      ∀ s ∈ w940834 (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ w940834 (e z.1) r ∧ σ z.1 z.2 = x

def w410588 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.w169128 → C.w038698 β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.v296260 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in w940834 (e i) (r / 2), g (σ i s) * ‖deriv (w946858 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def w414430 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.w169128 → C.w038698 β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, w253765 (σ i) φ (a i)) → C.w580764 φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.v957260

def w731758 : Prop := w997902 → w879523 → w698173

def w170530 : Prop := w997902 → w879523

def w302576 : Prop := w698173 → w742713

def w731782 : Prop := w742713 → w145061

def w085682 : Prop := w742713 → w875126

def w594301 : Prop := w997902 → w698173 → w879523 → Liouville

def w796376 : Prop := w742713 → Liouville → w389304

def w071507 : Prop := w742713 → Liouville → w389304 → w458000

def w930169 : Prop := w742713 → w389304 → w458000 → w110100

def w572628 : Prop := w698173 → w742713 → w962545

def w297224 : Prop := w962545 → w726479

def w520656 : Prop := w742713 → w060937 → v693902

def w392825 : Prop := w997902 → w742713 → w551207 → w458000 → v047039

def w192534 : Prop := w997902 → w742713 → w551207 → v047039 → v688080

def w348619 : Prop := w997902 → w742713 → w234647

def w602586 : Prop := w742713 → w145061 → w110100 → v693902 → v688080 → w234647 → w722552

def w118639 : Prop := w742713 → w389304 → v864631

def w536895 : Prop := w997902 → w742713 → w551207 → w462537

def w329506 : Prop := w997902 → w698173 → w742713 → w875126 → w110100 → w035688

def w728261 : Prop := w742713 → w145061 → w035688 → w869495

def w274551 : Prop := w742713 → w145061 → w875126 → w879523 → w035688 → w869495 → w857110

def w324589 : Prop := w997902 → w742713 → w110100 → v864631 → w462537 → w923303

def w743865 : Prop := w742713 → w110100 → v864631 → w923303 → w845019

def w619298 : Prop := w315042 → w934778

def w080765 : Prop := w742713 → w145061 → w410588

def w810802 : Prop := w742713 → w414430

def w818975 : Prop := w742713 → w410588 → w414430 → w216090

def w944173 : Prop := w742713 → w875126 → w110100 → w934778 → w216090 → w359346

structure w836271 : Prop where
  w938749 : w551207
  w269266 : w060937
  w135093 : w315042
  w634787 : w731758
  w338512 : w170530
  w378954 : w302576
  w678757 : w731782
  w269093 : w085682
  liouville : w594301
  w141409 : w796376
  w627261 : w071507
  w318370 : w930169
  w043218 : w572628
  w077591 : w297224
  bernstein : w520656
  oscillation : w392825
  pointwise : w192534
  w068975 : w348619
  w329465 : w602586
  w363672 : w118639
  w945955 : w536895
  w628298 : w329506
  w187740 : w728261
  w700253 : w274551
  w456633 : w324589
  w265628 : w743865
  w727445 : w619298
  w537315 : w080765
  w065253 : w810802
  w446309 : w818975
  w179425 : w944173

theorem w836271.w727006 (s : w836271) (k : w997902) : v602443 := by
  have rem := s.w338512 k
  have w846178 := s.w634787 k rem
  have sh := s.w378954 w846178
  have w845128 := s.w678757 sh
  have co := s.w269093 sh
  have li := s.liouville k w846178 rem
  have w093127 := s.w141409 sh li
  have fl := s.w627261 sh li w093127
  have w097175 := s.w318370 sh w093127 fl
  have sl := s.w043218 w846178 sh
  have be := s.bernstein sh s.w269266
  have w857491 := s.pointwise k sh s.w938749 (s.oscillation k sh s.w938749 fl)
  have w022695 := s.w068975 k sh
  have al := s.w363672 sh w093127
  have ch := s.w628298 k w846178 sh co w097175
  have re := s.w456633 k sh w097175 al (s.w945955 k sh s.w938749)
  have en := s.w727445 s.w135093
  have el := s.w446309 sh (s.w537315 sh w845128) (s.w065253 sh)
  exact ⟨k, sh, w845128, co, sl, s.w077591 sl, rem, w097175, be, w857491, s.w329465 sh w845128 w097175 be w857491 w022695,
    s.w700253 sh w845128 co rem ch (s.w187740 sh w845128 ch), re, s.w265628 sh w097175 al re, en, el,
    s.w179425 sh co w097175 en el, w022695⟩

end w439130.w705092.v776857
