import P.M52416

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v234420
open w357961 w357961.w075803 w903466 w439130.E.v208099

variable {A : v746865} {d : v622112 A} {n : ℕ}

def w846758 (I : Finset v642603) (g : w354531) : Prop := ∃ K : Finset v642603, Disjoint I K ∧ Renaming g.1 K

def v735472 (S : w143928 d n) (I : Finset v642603) (y : A.M.F) (e m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ (Γ : Type) (E : w131897 → Γ) (w : (A.res P).M.F), Indep E (w080701.w886509 I) ∧
    (∀ h : w354531, w205776 h E = E → h • w = w) ∧ dist (A.w420401 P y) w ≤ e

def w836350 (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → v936915) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.w953472 m fun P => ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w395727 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : w354531, (∀ α, w205776 h (E α) = E α) → h • w = w) ∧ dist (A.w420401 P y) w ≤ e

def v810589 (S : w143928 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset v642603) (F : σ → v936915)
    (g : w354531) (p m : ℝ) : Prop :=
  S.w953472 m fun P => ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w395727 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => w205776 g⁻¹ (E α) ω) (w080701.w886509 I)

structure v494048 (S : w143928 d n) (I : Finset v642603) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.w135607 y → S.w135607 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : w354531) (y : A.M.F), w846758 I g → S.w135607 y → Φ y - a' * w225675 y.w219048 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.w135607 y → Φ y ≤ a * w225675 y.w219048

end w439130.E.v234420
