module

public import P.M22305
public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466
variable {K : Type} [Field K] {M : w322504.{0} K}

inductive Span (S : M.F → M.F → Prop) : M.F → M.F → Prop
  | gen {x y} : S x y → Span S x y
  | zero : Span S 0 0
  | smul (c : ℝ≥0) {x y} : Span S x y → Span S (c • x) (c • y)
  | box {x y x' y'} : Span S x y → Span S x' y' → Span S (x ⊞₂ x') (y ⊞₂ y')

structure w941028 (Ξ w264715 : M.F) (ℬ : Set M.F) (S : M.F → M.F → Prop) : Prop where
  w224517 : w560912.w880964 Ξ w264715
  flat : w062227 ℬ
  w990904 : ∀ y ∈ ℬ, w560912.w746031 Ξ w264715 y
  mem : ∀ x y, S x y → y ∈ ℬ
  w305471 : ∀ x y, S x y → w623087 Ξ x y
  ge : ∀ x y x' y', S x y → S x' y' → w530770 y y' ≤ w530770 x x'

variable {Ξ w264715 : M.F} {ℬ : Set M.F} {S : M.F → M.F → Prop} {x y x' y' : M.F}

theorem Span.w381257 {σ : Type} {s : Finset σ} {u v : σ → M.F} (h : ∀ i ∈ s, Span S (u i) (v i)) :
    Span S (w381257 s u) (w381257 s v) := by
  have list : ∀ l : List σ, (∀ i ∈ l, Span S (u i) (v i)) →
      Span S ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) := fun l hl => by
    induction l with
    | nil => exact .zero
    | cons a l ih => exact .box (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem Span.w933115 {𝒦 : Set M.F} (w209780 : w848504 𝒦) (hS : ∀ x y, S x y → x ∈ 𝒦) (h : Span S x y) : x ∈ 𝒦 := by
  induction h with
  | gen h => exact hS _ _ h
  | zero => exact w209780.zero
  | smul c _ ih => exact w209780.smul c _ ih
  | box _ _ ih ih' => exact w209780.box _ ih _ ih'

namespace w941028
variable (G : w941028 Ξ w264715 ℬ S)
include G

theorem w119062 (h : Span S x y) : y ∈ ℬ := by
  induction h with
  | gen h => exact G.mem _ _ h
  | zero => exact G.flat.zero
  | smul c _ ih => exact G.flat.smul c _ ih
  | box _ _ ih ih' => exact G.flat.box _ ih _ ih'

private theorem w793359 {u v : M.F} (w573381 : v ∈ ℬ) (huv : ∀ x y, S x y → w530770 v y ≤ w530770 u x) (h : Span S x y) :
    w530770 v y ≤ w530770 u x := by
  induction h with
  | gen h => exact huv _ _ h
  | zero => simp
  | smul c _ ih => rw [w659468, w659468]; exact mul_le_mul_of_nonneg_left ih c.2
  | box h h' ih ih' =>
    rw [G.flat.add _ (G.w119062 h) _ (G.w119062 h') v w573381]
    exact (add_le_add ih ih').trans (w828581 _ _ _)

theorem w419084 (h : Span S x y) (h' : Span S x' y') : w530770 y y' ≤ w530770 x x' :=
  G.w793359 (G.w119062 h) (fun a b hab => by
    rw [w044525 y, w044525 x]
    exact G.w793359 (G.mem a b hab) (fun c d hcd => G.ge a b c d hab hcd) h) h'

theorem w882150 (h : Span S x y) : w623087 Ξ x y := by
  induction h with
  | gen h => exact G.w305471 _ _ h
  | zero => exact w623087.v419109 Ξ 0
  | smul c _ ih => exact ih.smul c
  | box h h' ih ih' =>
    exact (w885876 G.w224517 (G.w990904 _ (G.w119062 h)) (G.w990904 _ (G.w119062 h')) ih ih').2 (G.w419084 h h')

theorem w332001 (h : Span S x y) (h' : Span S x' y') : w530770 x x' = w530770 y y' :=
  le_antisymm (w885876 G.w224517 (G.w990904 _ (G.w119062 h)) (G.w990904 _ (G.w119062 h')) (G.w882150 h) (G.w882150 h')).1
    (G.w419084 h h')

theorem w039021 (h : Span S x y) (h' : Span S x' y) : x = x' := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [v758105, ← w206583, ← w206583, G.w332001 h h, G.w332001 h' h', G.w332001 h h']
  ring

theorem w214263 : w062227 {x | ∃ y, Span S x y} where
  zero := ⟨0, .zero⟩
  smul := fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩
  box := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ => ⟨_, h.box h'⟩
  add := fun _ ⟨_, h⟩ _ ⟨_, h'⟩ _ ⟨_, hz⟩ => by
    rw [G.w332001 hz (h.box h'), G.w332001 hz h, G.w332001 hz h',
      G.flat.add _ (G.w119062 h) _ (G.w119062 h') _ (G.w119062 hz)]
end w941028

end w357961.w080701
