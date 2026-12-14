module

public import P.M34642
public import P.M48901

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace w357961.w080701.Top
open w903466
variable {K : Type} [Field K] {M N : w322504.{0} K} {c : w322504.w976979 M N} {V' : N.F}

section Shift
variable {V : M.F} (h : w322504.w344565 c V V')
include h
theorem w631735 (x : M.F) : w530770 (c.w392085 x) V' = -w530770 x V := by
  linarith [(h.w224517.w584887 _).1 (h.w990904 x), h.w360990 x]
theorem w335412 (x y : M.F) : w530770 (c.w392085 x) (c.w392085 y ⊞₂ V') = w530770 (c.w392085 x) (c.w392085 y) - w530770 x V := by
  rw [h.w224517.symm.w828581 (h.w990904 y).symm (h.w990904 x).symm, w631735 h, sub_eq_add_neg]
theorem w141258 : w225675 V' = w225675 V := (w098175 h.w224517).1.trans (w305770 c V)
theorem w049391 (x y : M.F) :
    w530770 (c.w392085 x ⊞₂ V') (c.w392085 y ⊞₂ V') = w530770 (c.w392085 x) (c.w392085 y) - w530770 x V - w530770 y V + w225675 V ^ 2 := by
  have low := h.w224517.symm.w867545 (h.w990904 x).symm h.w224517.symm.w472739
  rw [h.w224517.symm.w828581 (h.w990904 y).symm low, w044525, w335412 h, w044525 _ V', w661912, w387179, w141258 h,
    w044525 V', w631735 h, w044525]
  ring
theorem w451641 {n n' x : M.F} (ho : w560912.w880964 n n') (hV : w560912.w746031 n n' V) (hx : w560912.w746031 n n' x) :
    w560912.w880964 (c.w392085 n) (c.w392085 n') ∧ w560912.w746031 (c.w392085 n) (c.w392085 n') (c.w392085 x ⊞₂ V') := by
  obtain ⟨w224517, -, w403448⟩ := w871867 h ho hV
  exact ⟨w224517, w224517.w867545 (w033369 c w224517 hx).1 w403448⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : w696799 (w921064 p) M} {Q : w960669 a} (hQ : Q.w518530) {E B B' C : w467740 p}
  [FiniteDimensional (ZMod p) E] (h : w322504.w344565 c (v764731 Q E) V') {u v : v954643 p} {φ ψ : w042895 p}
include hQ h

theorem w977907 (le : B ≤ E) :
    w225675 (c.w392085 (v764731 Q B) ⊞₂ V') ^ 2 = v728589 Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← w206583, w049391 h, w206583, w305770, w316553 hQ, w316553 hQ, w237552 hQ le]
  ring
theorem w234409 (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    v728589 Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      w530770 (c.w392085 (v764731 Q B) ⊞₂ V') (c.w392085 (v764731 Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [w049391 h, w316553 hQ, w237552 hQ le, w237552 hQ le']
  linarith [w834650 hQ hC hC', w501434 c (v764731 Q B) (v764731 Q B')]
theorem w782540 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ w530770 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : v532100 u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [w335412 h, ← w556676 hQ u0, w237552 hQ (sub.trans le), ← w237552 hQ sub]
  exact sub_nonneg.2 (w501434 c _ _)
theorem w058215 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    w560912.w880964 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ v764731 Q (E ⊓ LinearMap.ker φ) = v764731 Q E := by rw [← w868092 hQ out, w337716 hu hφ]
  have w555095 : c.w392085 (v764731 Q E) = c.w392085 (Q.F u) ⊞₂ c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := w475423 out
    have sub : v532100 u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine w560912.w615912 _ _ _ (h.w609940 ?_)
    rw [sum, ← w556676 hQ u0, w206583, w044525 _ (v764731 Q (v532100 u)), w044525 (v764731 Q E), w316553 hQ,
      w237552 hQ sub, w237552 hQ inf_le_left, finrank_span_singleton u0, w908452 hu hφ]
    push_cast
    ring
  rw [w560912.w880964, ← h.w224517.symm.w184614 (h.w990904 _).symm (h.w990904 _).symm, ← w555095]
  exact h.w224517
theorem w134410 (hu : u ∈ E) (w573381 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (c.w392085 (Q.F u)) (c.w392085 (Q.F v)) = 0 ∧
      w530770 (c.w392085 (Q.F u)) (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (w058215 hQ h w573381 h₁).w572674 (c.w392085 (Q.F u))
  have h₃ := w782540 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (w448288 Q u0 fun e => h₁ (by rw [e, map_zero])).trans (w501434 c _ (Q.F v))
  constructor <;> linarith
theorem w801469 (hu : u ∈ E) (w573381 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.w392085 (v764731 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := w908452 hu hφ
  have d₂ := w908452 w573381 h₁
  have d₃ := w908452 (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := w234409 hQ h inf_le_left inf_le_left l₁ l₂
  have le := (w058215 hQ h hu hφ).w572674 (c.w392085 (v764731 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [w044525, (w134410 hQ h hu w573381 (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, w044525] at le
  have n₁ := w977907 hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := w977907 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := w977907 hQ h l₃
  have p₁ := w234409 hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := w234409 hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (w966426 (le_of_sq_le_sq ?_ (w603083 _)) ?_).symm⟩ <;> rw [w909958 (_ ⊞₂ V'), zero] <;> linarith

end w357961.w080701.Top
