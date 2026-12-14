module
public import P.M41307
public import P.M44372
public import P.M55214

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section

namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w086738

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w851299 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (hq : q = q') (h : w.v753664 ω S n a β q B e) :
    w.v753664 ω S n a β q' B e := by
  subst hq
  exact h

theorem w265815 {w : w178017 L} {ω : v052466} {S : ℝ} {n A : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (w105730 : σ ≃ Fin A × Fin A) {s : Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0}
    (hst : w263960 ω S n s) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ x, NeZero (q x)] {B e : ℝ}
    (h : w.v753664 ω S n s β (fun p => q (w105730.symm p)) B e) :
    w.v753664 ω S n (fun P x => s P (w105730 x)) β q B e := by
  intro X hX
  have hX' : w369767 (fun o (p : Fin A × Fin A) => X (w105730.symm p) o) :=
    w883580.w086738.w291244 hX (Equiv.piCongrLeft' (fun x => w778835 w.D (q x)) w105730)
  have h2 := (h (fun p => X (w105730.symm p)) hX').v182645 hst w105730.symm
  have hV : ((fun p o => w136914 (w.v072991 β) (X (w105730.symm p) o)) ∘ w105730.symm.symm) =
      fun x o => w136914 (w.v072991 β) (X x o) := by
    funext x
    have key : ∀ y, y = x → (fun o => w136914 (w.v072991 β) (X y o)) = fun o => w136914 (w.v072991 β) (X x o) := by
      rintro y rfl; rfl
    exact key _ (w105730.symm_apply_apply x)
  have ha : (fun P => s P ∘ w105730.symm.symm) = fun P x => s P (w105730 x) := by
    funext P x
    simp
  rw [hV, ha] at h2
  exact h2

theorem w790676 {w : w178017 L} {κ : ℕ} {ω : v052466} {g : w566519} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : w.w911064 κ ω g Lp m h k Y ℓ S G wd) :
    0 ≤ w883580.w086738.v859438 g Lp m (m * wd) ∧
      w883580.w086738.v859438 g Lp m (m * wd) ≤ w883580.w086738.v859438 g Lp m ((m : ℝ) ^ 2 * wd) ∧
      g.w274817 Lp / 2 * Real.exp (((w883580.w086738.v859438 g Lp m ((m : ℝ) ^ 2 * wd) : ℝ) +
        w108474 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
  exact w883580.w086738.w790676 hR.1

end w086738

end w883580.Field.v690086
