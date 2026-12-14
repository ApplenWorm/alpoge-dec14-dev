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
    (h' : w225675 y ^ 2 ≤ w530770 x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [v758105 x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
section w710469
variable {X Y A A' C D T : v287062 a}
theorem w940489 (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.f j) :=
  h.w381038 (w689043 i) (by simp) (v107074 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem w254860 (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.h j) :=
  h.w569088 (w689043 i) (by simp) (w689043 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem w526027 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.h i) (Y.f j) = 0 := by
  rw [w044525, h.symm.w959880 (w689043 i) (v107074 j)]
  simp [hij]
theorem w167991 (h : v874542 X Y) {i j : ℕ} (hij : i ≠ j) : w530770 (X.f i) (Y.f j) = 0 := by
  have h₁ := (w646004 Y j).w860340 (w940489 h j i)
  rw [w044525, w526027 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem w512065 (hC : w499469 A D C) (hT : w499469 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := w646004 D i
  have w500368 := w940489 hC.1 i i
  have w244917 := w254860 hT.1 i i
  rw [f, v287062.h, hC.F (v107074 i), hT.H (w689043 i),
    ← o.symm.w184614 (o.w867545 w500368 o.w472739).symm w244917.symm, w661912 _ (A'.h i), ← o.w184614 w244917 w500368,
    o.w527326 (o.w867545 w244917 w500368), w661912]
theorem w928813 (h : w499469 X Y C) (i : w024512 a b) : w499469 (X.w386463 i) (Y.w386463 i) (C.w386463 i) :=
  ⟨(w592739 i).2 h.1, (congrArg i.w392085 h.2.1).trans (w127528 _ _ _ _),
    (congrArg i.w392085 h.2.2).trans (w127528 _ _ _ _)⟩
theorem w270063 (X : v287062 a) (i : w024512 a b) : (X.w386463 i).V = i.w392085 X.V ∧ (X.w386463 i).V' = i.w392085 X.V' :=
  ⟨(w127528 _ _ _ _).symm, (w127528 _ _ _ _).symm⟩
theorem w588523 {d : w202324 a b} {X' : v287062 b} (h : d.w891620 X X') : d.w392085 X.V = X'.V ∧ d.w392085 X.V' = X'.V' := by
  have hf := fun i => h.F (v107074 i)
  have hh := fun i => h.H (w689043 i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact w739792 d.tow976979 (by rw [X.w365569]; exact (hf 0 ▸ hf 1 ▸ X'.w365569).le)
  · rw [V', V', v287062.h, v287062.h, v287062.h, v287062.h, hh, hh]
    exact w739792 d.tow976979 (by rw [X.w332361]; exact (hh 0 ▸ hh 1 ▸ X'.w332361).le)
end w710469

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : v287062 a} (B : w882689 X)
def w280460 (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.w740982 δ).w628572 i u ∧ w530770 u ((B.w740982 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem w280460.w416176 (h : w280460 B i u) (δ) : w530770 u ((B.w740982 δ).h i) = 0 := by
  rw [(w646004 _ i).w860340 (h δ).1, (h δ).2, neg_zero]
theorem w280460.box (h : w280460 B i u) (h' : w280460 B i v) : w280460 B i (u ⊞₂ v) := fun δ =>
  ⟨(w646004 _ i).w867545 (h δ).1 (h' δ).1, by
    rw [w044525, (w646004 _ i).w772878 (h δ).1 (h' δ).1, w044525 _ u, w044525 _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem w280460.smul (h : w280460 B i u) (t : ℝ≥0) : w280460 B i (t • u) := fun δ =>
  ⟨(w646004 _ i).w426290 (h δ).1 t, by rw [w126598, (h δ).2, mul_zero]⟩
theorem w611377 (B : w882689 X) (γ) (h : j ≠ i) : w280460 B i ((B.w740982 γ).f j) := fun δ =>
  ⟨w940489 (B.v670676 γ δ) i j, w167991 (B.v670676 γ δ) h⟩
theorem w038099 (B : w882689 X) (γ) (h : j ≠ i) : w280460 B i ((B.w740982 γ).h j) := fun δ =>
  ⟨w254860 (B.v670676 γ δ) i j, w526027 (B.v670676 γ δ) h⟩
theorem w758917 (B : w882689 X) (γ γ') (h : j ≠ i) : w280460 B i (B.w499190 γ γ' j) :=
  (w611377 B γ h).box (w038099 B γ' h)
theorem w280460.w499190 (h : w280460 B i u) (γ γ') :
    w560912.w746031 (B.w499190 γ γ' i) (B.w499190 γ' γ i) u ∧ w530770 u (B.w499190 γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ w530770 u (B.w499190 δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.w416176 δ', add_zero, w882689.w499190] using w828581 u ((B.w740982 δ).f i) ((B.w740982 δ').h i)
  have le := (B.w410230 γ γ' i).w572674 u
  exact ⟨(B.w410230 γ γ' i).w943628 (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem w432833 (B : w882689 X) (γ : w354910 (p := p)) (i : ℕ) :
    (B.w740982 γ.v365686).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.w740982 γ).h i = B.w499190 γ.w929785 γ.w359030 i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (w689043 i)
  rw [v287062.h, ← w093968, ← hs]
  refine w512065 (D := B.w740982 (γ.v365686.v412161 γ.w929785)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.w929785.1 μ ≤ γ.v365686.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem w159339 (B : w882689 X) (γ γ') : a.w392085 (w825630 p 0 1) (B.w499190 γ γ' 1) = B.w499190 γ γ' 0 := by
  rw [w882689.w499190, w223838, w062493 _ _ _ (v107074 1), w985462 _ _ _ (w689043 1), w951464,
    show _ ∘ₗ _ = _ from w850224 0 1 1, Equiv.swap_apply_right, w882689.w499190]

end w357961.w080701.w318114
