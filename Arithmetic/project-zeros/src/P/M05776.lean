module

public import P.M44995
public import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w318114
open w903466 v767560 v287062 w830403
theorem w620398 {E : Type*} [MetricSpace E] [w903466 E] {x y : E} (h : w225675 x ^ 2 ≤ w225675 y ^ 2)
    (h' : w225675 y ^ 2 ≤ w530770 x y) : x = y := by
  rw [w530770] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
  {b : w696799 (w921064 p) N}
section w710469
variable {X Y A A' C D T : v287062 a}
private theorem w226686 (X : v287062 a) (i : ℕ) : w560912.w880964 (X.f i) (X.h i) :=
  X.w066619 (w689043 i) (by simp)
theorem w940489 (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.f j) :=
  h.w381038 (w689043 i) (by simp) (v107074 j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem w254860 (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.h j) :=
  h.w569088 (w689043 i) (by simp) (w689043 j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem w526027 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.h i) (Y.f j) = 0 := by
  rw [w044525, h.symm.w959880 (w689043 i) (v107074 j)]; simp [hij]
theorem w167991 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.f i) (Y.f j) = 0 := by
  simpa [h.w959880 (w689043 j) (v107074 i), hij.symm] using
    ((w226686 Y j).w584887 _).1 (w940489 h j i)
theorem w512065 (hC : w499469 A D C) (hT : w499469 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := w226686 D i
  rw [show C.f i = _ from hC.F (v107074 i), show T.h i = _ from hT.H (w689043 i)]
  have hx := w940489 hC.1 i i
  have hy := w254860 hT.1 i i
  rw [← o.symm.w184614 (o.w867545 hx o.w472739).symm hy.symm, w661912 (A.f i ⊞₂ D.f i),
    ← o.w184614 hy hx, o.w527326 (o.w867545 hy hx), w661912]
theorem w928813 (h : w499469 X Y C) (i : w024512 a b) : w499469 (X.w386463 i) (Y.w386463 i) (C.w386463 i) :=
  ⟨(w592739 i).2 h.1, (congrArg i.w392085 h.2.1).trans (w127528 i.hom (i.w553964 Unit) _ _),
    (congrArg i.w392085 h.2.2).trans (w127528 i.hom (i.w553964 Unit) _ _)⟩
theorem w270063 (X : v287062 a) (i : w024512 a b) :
    (X.w386463 i).V = i.w392085 X.V ∧ (X.w386463 i).V' = i.w392085 X.V' :=
  ⟨(w127528 i.hom (i.w553964 Unit) _ _).symm, (w127528 i.hom (i.w553964 Unit) _ _).symm⟩
theorem w588523 {d : w202324 a b} {X' : v287062 b} (h : d.w891620 X X') :
    d.w392085 X.V = X'.V ∧ d.w392085 X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.w392085 (X.f 1) := h.F (v107074 1)
  have h₁ : X'.h 1 = d.w392085 (X.h 1) := h.H (w689043 1)
  exact ⟨(w739792 d.tow976979 ((congrArg₂ w530770 h.1 f₁).symm.trans
    (X'.w365569.trans X.w365569.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (w739792 d.tow976979 ((congrArg₂ w530770 h.2 h₁).symm.trans
    (X'.w332361.trans X.w332361.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end w710469

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : v287062 a}
  (B : w882689 X)
def w280460 (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.w740982 δ).w628572 i u ∧ w530770 u ((B.w740982 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem w280460.w416176 (h : w280460 B i u) (δ) : w530770 u ((B.w740982 δ).h i) = 0 := by
  rw [(w226686 (B.w740982 δ) i).w860340 (h δ).1, (h δ).2, neg_zero]
theorem w280460.box (h : w280460 B i u) (h' : w280460 B i v) : w280460 B i (u ⊞₂ v) := fun δ => by
  have o := w226686 (B.w740982 δ) i
  refine ⟨o.w867545 (h δ).1 (h' δ).1, ?_⟩
  rw [w044525, o.w772878 (h δ).1 (h' δ).1, w044525, (h δ).2, w044525, (h' δ).2, add_zero]
theorem w280460.smul (h : w280460 B i u) (t : ℝ≥0) : w280460 B i (t • u) := fun δ =>
  ⟨(w226686 (B.w740982 δ) i).w426290 (h δ).1 t, by rw [w126598, (h δ).2, mul_zero]⟩
theorem w611377 (B : w882689 X) (γ) (h : j ≠ i) : w280460 B i ((B.w740982 γ).f j) := fun δ =>
  ⟨w940489 (B.v670676 γ δ) i j, w167991 (B.v670676 γ δ) h⟩
theorem w038099 (B : w882689 X) (γ) (h : j ≠ i) : w280460 B i ((B.w740982 γ).h j) := fun δ =>
  ⟨w254860 (B.v670676 γ δ) i j, w526027 (B.v670676 γ δ) h⟩
theorem w758917 (B : w882689 X) (γ γ') (h : j ≠ i) : w280460 B i (B.w499190 γ γ' j) :=
  (w611377 B γ h).box (w038099 B γ' h)
theorem w280460.w499190 (h : w280460 B i u) (γ γ') :
    w560912.w746031 (B.w499190 γ γ' i) (B.w499190 γ' γ i) u ∧ w530770 u (B.w499190 γ γ' i) = 0 := by
  have o' := (w226686 (B.w740982 γ') i).symm
  have k₁ := (w940489 (B.v670676 γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [w882689.w499190, w882689.w499190, w661912 ((B.w740982 γ').f i)]
    exact o'.w271414 (w226686 _ i) k₁ (w254860 (B.v670676 γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [w882689.w499190, o'.w828581 k₁ (h γ').1.symm, (h γ).2, h.w416176, add_zero]
theorem w432833 (B : w882689 X) (γ : w354910 (p := p)) (i : ℕ) :
    (B.w740982 γ.v365686).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.w740982 γ).h i = B.w499190 γ.w929785 γ.w359030 i := by
  have hC := B.add γ.w929785 (γ.v365686.v412161 γ.w929785) γ.v365686 fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.w359030 (γ.v365686.v412161 γ.w929785) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← w093968, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (w689043 i), w512065 hC hT i]
  rfl
theorem w159339 (B : w882689 X) (γ γ') :
    a.w392085 (w825630 p 0 1) (B.w499190 γ γ' 1) = B.w499190 γ γ' 0 := by
  have hf : a.w392085 (w825630 p 0 1) ((B.w740982 γ).f 1) = (B.w740982 γ).f 0 := by
    rw [(B.w740982 γ).w062493 _ _ (v107074 1), w951464, Equiv.swap_apply_right]
  have hh : a.w392085 (w825630 p 0 1) ((B.w740982 γ').h 1) = (B.w740982 γ').h 0 :=
    ((B.w740982 γ').w985462 _ _ (w689043 1)).trans
      (congrArg _ ((w850224 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [w882689.w499190, w882689.w499190, w223838, hf, hh]

end w357961.w080701.w318114
