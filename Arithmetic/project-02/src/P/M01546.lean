import P.M14091
import P.M05499
import P.M62789

noncomputable section

namespace w439130.w893729.w135607

open Module w902588 NumberField w848704 v010040

def w791292 : Prop := w460624 fun _ Ω F _ _ _ _ _ _ _ C => 4 * (w236986 Ω F - 1) * C.la ≤ w236986 Ω F * C.w488808

def w208598 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (X : Frame k K), 2 ≤ w236986 k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def v185394 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (β : w267866 L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → w430315 β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    w553964 (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ v248192 (Val.v115716 β.1) (Loc.v347419 (Loc.w374760 C.X β.1) (Loc.v142819 C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra w687479 K] (g : ℕ) (v : AbsoluteValue w687479 ℝ) (X : Frame w687479 K) {s : ℕ}
  (b : Fin s → w687479) (N : ℕ)

def v778588 (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def v599322 (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def v820467 (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, v599322 X (w303889.w300491 v X b N) (a i)) →
  Real.exp y * w860467 v X b N 32 (fun i => v778588 X (a i)) ≤ 1

def w331452 (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, v599322 X (fun w φ =>
    ∀ V : ValuationSubring K, w070328 V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) w687479),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, w070328 V v → w483372 X V 32 (e j)) ∧
      (∀ i, v778588 X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def w566519 (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset w687479), LinearIndependent w687479 f ∧
  Submodule.span w687479 (.range f) = X.R w 0 ∧ w066914 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, w231743 E a) →
    T.v333875 (fun v => -Real.log (w860467 v X b N w f)) = finrank ℚ E * V

end

def w076759 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n), w236986 w687479 K = g →
  ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V₁ V₂ : ℝ) (Z : Finset w687479), w566199 C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ w566519 X b (33 * N₀ ^ 2) 1 V₁ ∧ w566519 X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ w066914 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, w231743 E a) → (∀ v ∈ S, v820467 g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def w580975 : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ w147547 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s : ℕ)
  (b : Fin s → w687479) (v : AbsoluteValue w687479 ℝ) (y : ℝ), w566199 C X b N₀ → IsNonarchimedean v → w331452 g v X y →
    v820467 g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def w092786 : Prop := w303889.w562264 fun E K _ _ _ _ _ C j => ∀ (X : Frame w687479 K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue w687479 ℝ), 2 ≤ w236986 w687479 K → X.x ∈ Set.range j → v010040.w652623 v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    w256513 C (l.maximalIdeal.valuation E).valuationSubring n →
      w331452 (w236986 w687479 K) v X (-(n * Real.log (v (up q))))

def v656840 : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  w303889.w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n) (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479)
    (V : ℝ), w236986 w687479 K = g → (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → w566199 P X b N₀ → w566519 X b N w V →
      finrank ℚ F * (V + A) ∈ w483221 C w ∧ ∀ h ∈ w483221 C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end w439130.w893729.w135607
