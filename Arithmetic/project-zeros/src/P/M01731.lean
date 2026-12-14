module
public import P.M18455
public import P.M63814

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765.w045333

open w883580 w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w431397 {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def w102228 (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := w431397
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [w431397]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [w431397]

theorem w544806 {N : ℕ} [NeZero N] {F₁ F₂ : w131897 → σ → ZMod N} (h : w369767 fun o => (F₁ o, F₂ o)) :
    w369767 fun o => w431397 (F₁ o, F₂ o) :=
  w063112.w523873 h (w102228 N)

theorem w151404 (S : w911996 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α))
    {F₁ F₂ : w131897 → σ → ZMod (p ^ n)} (h : w369767 fun o => (F₁ o, F₂ o)) :
    Cone.v896483 S n (fun x : σ × Fin 2 => A x.1) (fun o => w431397 (F₁ o, F₂ o)) =
      Cone.v896483 S n A F₁ ⊞₂ Cone.v896483 S n A F₂ := by
  have hG := w544806 h
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun x o => w431397 (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, w255659 S n (A x.1) (fun o => w431397 (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (w883580.Cone.w616143 S (hA x.1))
  rw [Cone.v896483, w900957.w010747 hu, w883580.Cone.Order.w814369 w900957 _ _ fun a _ i _ => hu (a, i), w352282.w540025]
  simp [Cone.v896483, w431397]

def w215069 (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem w539702 (S : w911996 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α))
    {F₁ F₂ : w131897 → σ → ZMod (p ^ n)} (h : w369767 fun o => (F₁ o, F₂ o)) :
    Cone.v896483 S n A F₁ ⊞₂ Cone.v896483 S n A F₂ = Cone.v896483 S n A F₁ ⊞₂ Cone.v896483 S n A (fun o => F₁ o + F₂ o) := by
  have h' : w369767 fun o => (F₁ o, F₁ o + F₂ o) :=
    w063112.w523873 h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← w151404 S hA h, ← w151404 S hA h',
    ← v493898.w045919 S hA (w215069 (ZMod (p ^ n))) (w544806 h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [w215069, w431397, Fin.sum_univ_two]

end w920300.v468098.w990366.w027765.w045333
