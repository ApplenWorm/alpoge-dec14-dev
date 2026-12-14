module
public import P.M10878
public import P.M77223
public import P.M44795
public import P.M09290
public import P.M81169
public import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w885806
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

theorem w391302 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, w530770 (f q) z ≤ w530770 (w381257 t f) z := by
  have key : ∀ l : List σ, (l.map fun q => w530770 (f q) z).sum ≤ w530770 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := w828581 z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [w044525 z (f q), w044525 z, w044525 z] at h
      linarith
  have e : ∑ q ∈ t, w530770 (f q) z = (t.toList.map fun q => w530770 (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.w311236 t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w081025 (E₁ E₂ : w131897 → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    w704569 (w339665 E₁ E₂ v) (v908891 E₁ E₂) ∧ w704569 (w734374 E₁ E₂ v) (v908891 E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [v908891, Prod.mk.injEq] at h <;> cases v <;>
    simp [w339665, w734374, h.1, h.2]

private theorem w811294 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    v050344 E (w255659 S n a E) := by
  have h := (w761562 S ha le_rfl hE).1
  refine v050344.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem w261329 {a c : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hc : w849085 n c) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) (v : OnePoint (ZMod p)) : w521195 (w372404 S n a c E₁ E₂ v) :=
  v362312.w797064 (w005909 S ha) (w005909 S hc) (w418397 hE v).1

omit [W.IsDense] in
theorem w421787 [W.IsDense] {Γ Δ : Type} {Z₁ : w131897 → Γ} {Z₂ : w131897 → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : w521195 x) (hx₁ : v050344 Z₁ x) (hy : v050344 Z₂ y) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 := by
  have h := (w986775 hi hx w368836.w019281 (by rw [w360789]; exact hx) hx₁ (v887503.w918122 Z₁) hy
    (v887503.w918122 Z₂)).1
  rw [w360789] at h
  simpa [w225675] using h

end w883580.Cone.w885806
