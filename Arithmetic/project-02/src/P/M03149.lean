module
public import P.M87300
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w501200
open NumberField Filter v651840 v786994

def w279827 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.w302273 Φ → X.w026923 v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.w497895 Φ (X.w628129 v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) ∧ w693344 v f ≠ 0 ∧
        X.w497895 Φ (X.w628129 v) i w = w440787 w (𝒮.𝔸.val i (X.ι (w693344 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k)) →
        w440787 w (𝒮.𝔸.val i (X.ι (w693344 v f))) ≤ X.w497895 Φ (X.w628129 v) i w) ∧
    (Function.support fun w => Real.log (X.w497895 Φ (X.w628129 v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.w497895 Φ (X.w628129 v) i w)| ≤ C * 𝒮.J i

def w184339 : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (w440787 w x)).Finite ∧
  ∑ᶠ w, Real.log (w440787 w x) = 0 ∧ ∑ᶠ w, |Real.log (w440787 w x)| ≤ 2 * w351061.ht x

def w739132 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮),
  (∀ ξ : Fin X.s → X.K, w693344 X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, w771384 X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, w850248.w101243 X.κ D t

def w947733 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → w850248.w101243 X.κ D t →
  X.w026923 v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    w771384 X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ w603589 X.κ t) →
      (w693344 D τ * w693344 v (ξ ∘ B')) ^ 2 = (Δ * w693344 X.D ξ * w693344 (E ∘ B) τ) ^ 2

open Classical in
def w156505 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → w850248.w101243 X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ w603589 X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ w693344 D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (w440787 w (𝒮.𝔸.val i (X.ι (w693344 D (τ w))))) -
      w.elim 0 fun q => if ∃ k, w440787 w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def w702722 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.w302273 Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → w850248.w101243 X.κ D t → X.w026923 v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ w603589 X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, w693344 D τ ≠ 0 ∧
      Real.log (X.w497895 Φ (X.w628129 X.D) i w) + Real.log (w440787 w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.w497895 Φ (X.w628129 v) i w) + (Real.log (w440787 w (𝒮.𝔸.val i (X.ι (w693344 D τ)))) -
          w.elim 0 fun q => if ∃ k, w440787 w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def w205380 : Prop := w189488 → w306177 → w184339 → w279827
def w212915 : Prop := w850248.w248227 → w739132
def w203980 : Prop := w306177 → w947733
def w560557 : Prop := w866641 → w283361 → w838243 → w156505
def w908092 : Prop :=
  w189488 → w577268 → w279827 → w739132 → w947733 → w980099 → w702722
def w557501 : Prop := w189488 → w279827 → w184339 → w739132 → w156505 → w702722 → w501200

theorem w025504 (dual : w850248.w248227) (w108307 : w866641) (values : w189488) (points : w577268)
    (expansion : w306177) (w204647 : w283361) (w151690 : w980099) (gate : w838243)
    (product : w184339) (volume : w205380) (w543663 : w212915) (split : w203980)
    (sub : w560557) (loc : w908092) (sum : w557501) : w501200 :=
  sum values (volume values expansion product) product (w543663 dual) (sub w108307 w204647 gate)
    (loc values points (volume values expansion product) (w543663 dual) (split expansion) w151690)

end w439130.V.w564828.w501200
