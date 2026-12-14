module

public import P.M24752
import P.M26091
import P.M68071
import P.M62551
import P.M50030
import P.M74183
import P.M65838
import P.M71103
import P.M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017)

structure w889322 (Γ : Type) [Fintype Γ] where
  Y : (w131897 → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, w369767 X → (Y X).v463997 = 0
  fix : ∀ X, w369767 X → v050344 X (Y X)

namespace w889322

variable {w}

section Aux

theorem w120774 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : v527728 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem w812984 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ × Δ} (w512847 : w369767 Z) :
    w369767 fun o => (Z o).1 :=
  w369767.v206528 (E := fun o => (Z o).1) (E' := fun o => (Z o).2) w512847

theorem w949131 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ × Δ} (w512847 : w369767 Z) :
    w369767 fun o => (Z o).2 :=
  w369767.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) w512847

theorem w959172 {Δ : Type} {Z : w131897 → Δ} {x y : w.A.M.F} (hx : v050344 Z x) (hy : v050344 Z y) :
    v050344 Z (x ⊞₂ y) := by
  intro g hg
  rw [w497732, hx g hg, hy g hg]

theorem w204713 {Δ : Type} {Z : w131897 → Δ} {x : w.A.M.F} (hx : v050344 Z x) (c : ℝ≥0) : v050344 Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem w293883 {Δ τ : Type} {Z : w131897 → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, v050344 Z (u i)) : v050344 Z (w381257 s u) := by
  intro g hg
  rw [w093033]
  exact w660159 fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def w467756 (F : ∀ α, w889322 w (Γ α)) (X : w131897 → ∀ α, Γ α) : w.A.M.F :=
  w381257 Finset.univ fun α => (F α).Y fun o => X o α

theorem w152651 (F : ∀ α, w889322 w (Γ α)) : Eqv (w467756 F) := by
  intro g X hX
  simp only [w467756]
  rw [w093033]
  exact w660159 fun α _ => (F α).eqv g _ (hX.comp (w120774 α))

theorem w077827 (F : ∀ α, w889322 w (Γ α)) (X : w131897 → ∀ α, Γ α) (hX : w369767 X) : (w467756 F X).v463997 = 0 := by
  simp only [w467756]
  rw [w883580.w586851]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (w120774 α))

theorem w185649 (F : ∀ α, w889322 w (Γ α)) (X : w131897 → ∀ α, Γ α) (hX : w369767 X) : v050344 X (w467756 F X) := by
  simp only [w467756]
  exact w293883 _ fun α _ =>
    ((F α).fix _ (hX.comp (w120774 α))).mono fun ω ω' h => congrFun h α

def v361912 (F : ∀ α, w889322 w (Γ α)) : w889322 w (∀ α, Γ α) where
  Y := w467756 F
  eqv := w152651 F
  mean := w077827 F
  fix := w185649 F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def w076975 (ξ : w889322 w Γ) (y : w889322 w Δ) (Z : w131897 → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem w830224 (ξ : w889322 w Γ) (y : w889322 w Δ) : Eqv (w076975 ξ y) := by
  intro g Z w512847
  simp only [w076975]
  rw [w497732, ξ.eqv g _ (w812984 w512847), y.eqv g _ (w949131 w512847)]
  rfl

theorem w102274 (ξ : w889322 w Γ) (y : w889322 w Δ) (Z : w131897 → Γ × Δ) (w512847 : w369767 Z) :
    (w076975 ξ y Z).v463997 = 0 := by
  simp only [w076975]
  rw [w560912.w115079, ξ.mean _ (w812984 w512847), y.mean _ (w949131 w512847), add_zero]

theorem w507280 (ξ : w889322 w Γ) (y : w889322 w Δ) (Z : w131897 → Γ × Δ) (w512847 : w369767 Z) : v050344 Z (w076975 ξ y Z) := by
  simp only [w076975]
  exact w959172 ((ξ.fix _ (w812984 w512847)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (w949131 w512847)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : w889322 w Γ) (y : w889322 w Δ) : w889322 w (Γ × Δ) where
  Y := w076975 ξ y
  eqv := w830224 ξ y
  mean := w102274 ξ y
  fix := w507280 ξ y

end Box

section w501301

variable {Γ : Type} [Fintype Γ]

theorem w097124 (c : ℝ≥0) (ξ : w889322 w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem w671203 (c : ℝ≥0) (ξ : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : (c • ξ.Y X).v463997 = 0 := by
  rw [w560912.w064075, ξ.mean X hX, mul_zero]

theorem w761993 (c : ℝ≥0) (ξ : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : v050344 X (c • ξ.Y X) := by
  exact w204713 (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : w889322 w Γ) : w889322 w Γ where
  Y X := c • ξ.Y X
  eqv := w097124 c ξ
  mean := w671203 c ξ
  fix := w761993 c ξ

theorem w208668 (c : ℝ≥0) : Eqv fun X : w131897 → Γ => c • w851296 w.A.tow058570 X := by
  intro g X hX
  rw [smul_comm, w700113 g hX.1]

theorem w187570 (c : ℝ≥0) (X : w131897 → Γ) (hX : w369767 X) : (c • w851296 w.A.tow058570 X).v463997 = 0 := by
  rw [w560912.w064075, (w386961 hX.1).v463997, mul_zero]

theorem w750315 (c : ℝ≥0) (X : w131897 → Γ) (hX : w369767 X) : v050344 X (c • w851296 w.A.tow058570 X) := by
  exact w204713 (w866599 hX.1) c

def w780036 (c : ℝ≥0) : w889322 w Γ where
  Y X := c • w851296 w.A.tow058570 X
  eqv := w208668 c
  mean := w187570 c
  fix := w750315 c

end w501301

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem w819276 (ξ : w889322 w Γ) (f : Γ' → Γ) (hf : ∀ X : w131897 → Γ', w369767 X → w369767 fun o => f (X o)) :
    Eqv fun X : w131897 → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem w013488 (ξ : w889322 w Γ) (f : Γ' → Γ) (hf : ∀ X : w131897 → Γ', w369767 X → w369767 fun o => f (X o))
    (X : w131897 → Γ') (hX : w369767 X) : (ξ.Y fun o => f (X o)).v463997 = 0 :=
  ξ.mean _ (hf X hX)

theorem w470215 (ξ : w889322 w Γ) (f : Γ' → Γ) (hf : ∀ X : w131897 → Γ', w369767 X → w369767 fun o => f (X o))
    (X : w131897 → Γ') (hX : w369767 X) : v050344 X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def v663963 (ξ : w889322 w Γ) (f : Γ' → Γ) (hf : ∀ X : w131897 → Γ', w369767 X → w369767 fun o => f (X o)) :
    w889322 w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := w819276 ξ f hf
  mean := w013488 ξ f hf
  fix := w470215 ξ f hf

end Comap

section w250184

variable {Γ : Type} [Fintype Γ]

theorem w056236 (ξ y : w889322 w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [w497732, ξ.eqv g X hX, y.eqv g X hX]

theorem w316769 (ξ y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : (ξ.Y X ⊞₂ y.Y X).v463997 = 0 := by
  rw [w560912.w115079, ξ.mean X hX, y.mean X hX, add_zero]

theorem w818601 (ξ y : w889322 w Γ) (X : w131897 → Γ) (hX : w369767 X) : v050344 X (ξ.Y X ⊞₂ y.Y X) := by
  exact w959172 (ξ.fix X hX) (y.fix X hX)

def w883630 (ξ y : w889322 w Γ) : w889322 w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := w056236 ξ y
  mean := w316769 ξ y
  fix := w818601 ξ y

end w250184

end w889322

def _root_.w883580.w178017.w223076.tow889322 {ω : v052466} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.w223076 ω q n a R B e τ ε) : w889322 w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end w920300
