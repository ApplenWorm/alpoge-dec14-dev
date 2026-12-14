module

public import P.M21139
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M13756
public import P.M39365
public import P.M94311

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v249888
open w357961 w357961.w075803 w903466 w920300.w296662
open w357961.w560388 (w623087 w287216 w816164)

namespace w721124

variable {p : ℕ} [Fact p.Prime]

def w048230 {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (w080701.w702044 p)ˣ) : Matrix σ σ (v608917 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : w080701.w702044 p) else 1

theorem w011091 {σ : Type} [DecidableEq σ] (t : σ → (w080701.w702044 p)ˣ) :
    w048230 ∅ t = 1 := by
  simp [w048230]

theorem w298888 {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (w080701.w702044 p)ˣ) :
    w048230 Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : w080701.w702044 p) := by
  simp [w048230]

theorem w364614 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (w080701.w702044 p)ˣ) : w048230 (insert β s) t = w419834 β (t β) (w048230 s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [w048230, w419834, hβ]
    · simp [w048230, w419834, Matrix.diagonal_apply_ne _ hα]
  · simp [w048230, w419834, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem w085695 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (w080701.w702044 p)ˣ) :
    w012146 (w048230 s t) := by
  let u : σ → (w080701.w702044 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (w048230 s t α l).coeff 0) = u • fun α => Pi.basisFun (w080701.w702044 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [w048230, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [w048230, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold w012146
  rw [e]
  exact (Pi.basisFun (w080701.w702044 p) σ).linearIndependent.units_smul u

theorem w666648 (lim : w521680) {M : w322504.{0} (w080701.w702044 p)} (N : w816164 M) {y z : M.F} (hy : N.w746031 y)
    (s : ℕ → (w080701.w702044 p)ˣ) (h : w775657 p (fun D => w287216 (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => w287216 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => w357961.w560388.w963078 fun a => w816164.w522434 (hy a) _
  rw [fix] at h
  have const : w775657 p (fun _ => y) y := ⟨0, .of_forall fun _ => w623087.v419109 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end w721124

open w721124 in
theorem w403599 : w721124 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (w048230 s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [w011091]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, w028350, w796801⟩ := hR.w208618 E β hE
      have h := w796801 (w048230 s t) a (t β) (w085695 s t)
      beta_reduce at h w028350
      rw [ih, ← w364614 hβ] at h
      exact w666648 lim N (w028350 a) _ h
  simpa [w298888] using key Finset.univ

end w920300.w296662.w565755.v249888
