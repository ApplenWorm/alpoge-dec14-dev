module
public import P.M63776

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w192557
open NumberField w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.v651840 w439130.V.w564828 w439130.V.w214750 w439130.V.w214750.v518328
open Fintype (card)

def w025731 {M : Type} [Field M] [CharZero M] {s : ℕ} (D : Fin s → Derivation ℚ M M) (τ : Fin s → M) (b : Fin s)
    (f : M) : M :=
  w693344 D (Function.update τ b f) / w693344 D τ

def w391705 {M : Type} [Field M] (O : ValuationSubring M) (strict : Prop) (r f : M) : Prop :=
  O.valuation r ≤ 1 ∧ (strict → O.valuation f = 1 → O.valuation r < 1)

variable (G H : ℕ → ℕ)

def w902614 : Prop := ∀ (E : w198150) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g s : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), (∀ q : ℚ, (q : E.K) ∈ O) →
  E.w889322 g c → w693344 D τ ≠ 0 → ∀ strict : Prop,
  (∀ f ∈ gen c, w854558 (G g) E.y f → w391705 O strict (w025731 D τ b f) f) →
    ∀ x, IsAlgebraic (gen c) x → w854558 g E.y x → w391705 O strict (w025731 D τ b x) x

def w930703 : Prop := ∀ (E : w198150) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.w889322 g c → w693344 D τ ≠ 0 →
  ∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → ∀ strict : Prop,
  (∀ f ∈ gen c, w854558 (G g) E.y f →
    w391705 O strict (algebraMap E.K _ (w025731 D τ b f)) (algebraMap E.K _ f)) →
    ∀ x, IsAlgebraic (gen c) x → w854558 g E.y x →
      w391705 O strict (algebraMap E.K _ (w025731 D τ b x)) (algebraMap E.K _ x)

def w384897 : Prop := ∀ (E : w198150) (g s : ℕ) (D : Fin s → Derivation ℚ E.K E.K) (u : Fin s → E.K),
  card E.τ ≤ g → s ≤ g → (∀ a i, w854558 g E.y (D a (E.y i))) → (∀ a, w854558 g E.y (u a)) →
    w854558 (G g) E.y (w693344 D u) ∧ w854558 (G g) E.y (w693344 D u)⁻¹

def w547845 : Prop := ∀ (E : w198150) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (D : Fin s → Derivation ℚ E.K E.K)
  (τ₀ : Fin s → E.K), E.w889322 g c → s ≤ g → (∀ a i, w854558 g E.y (D a (E.y i))) →
  (∀ a, τ₀ a ∈ gen c ∧ w854558 (H g) E.y (τ₀ a)) → ∀ (F : Type) [Field F] (z : v294081 E.K F)
  (w : AbsoluteValue F ℝ), w845992 (G g) E.y z → z.val (w693344 D τ₀) ≠ 0 →
    ∃ τ : Fin s → E.K, (∀ a, τ a ∈ gen c ∧ w854558 (H g) E.y (τ a)) ∧ w693344 D τ ≠ 0 ∧
      z.val (w693344 D τ) ≠ 0 ∧ ∀ b, ∀ f ∈ gen c, w854558 (H g) E.y f →
        w (z.val (w025731 D τ b f)) ≤ 1 ∧
          (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (w025731 D τ b f)) < 1)

def w948163 : Prop := ∀ (E : w198150) (g s : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K)
  (D : Fin s → Derivation ℚ E.K E.K) (τ : Fin s → E.K) (b : Fin s), E.w889322 g c → s ≤ g →
  (∀ a i, w854558 g E.y (D a (E.y i))) → (∀ a, τ a ∈ gen c ∧ w854558 (H g) E.y (τ a)) → w693344 D τ ≠ 0 →
  ∀ (F : Type) [Field F] [CharZero F] (z : v294081 E.K F) (w : AbsoluteValue F ℝ), w845992 (G g) E.y z →
  z.val (w693344 D τ) ≠ 0 → (∀ f ∈ gen c, w854558 (H g) E.y f → w (z.val (w025731 D τ b f)) ≤ 1 ∧
    (w (z.val f) = 1 → w (z.val (τ b)) ≠ 1 → w (z.val (w025731 D τ b f)) < 1)) →
  ∀ x, IsAlgebraic (gen c) x → w854558 g E.y x →
    (∃ N : ℕ, 0 < N ∧ N ≤ G g ∧ w (N : F) * w (z.val (w025731 D τ b x)) ≤ w542240 w (G g)) ∧
      (IsNonarchimedean w → w ((G g).factorial : F) = 1 → w (z.val x) = 1 → w (z.val (τ b)) ≠ 1 →
        w (z.val (w025731 D τ b x)) < 1)

def w735583 : Prop := ∀ G, w281902 G → w902614 G
def w949828 : Prop := w995348 → ∀ G, w902614 G → w930703 G
def w410188 : Prop := ∀ G, w767388 G → v074912.v602443 G → w384897 G^[4]
def w413437 : Prop := w638840 → ∀ G, w767388 G → v074912.v602443 G → w242247 G → w384897 G^[4] → w547845 G^[12] G
def w507920 : Prop := ∀ G, w767388 G → v074912.v602443 G → w242247 G → w249398 G → w930703 G →
  w384897 G^[4] → w948163 G^[12] G

def w488217 : Prop := w735583 → w949828 → w410188 → w413437 → w507920 → w709367

end w439130.v262029.w374723.w192557
