import P.M16726

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

namespace w153039

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem w400477 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem w753431 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem w227652 (A B : Submodule K W) : 0 ≤ w850890 A B := by
  have := w753431 (le_sup_right : B ≤ A ⊔ B)
  unfold w357961.w560388.w850890; linarith

theorem w174240 (A B : Submodule K W) : w850890 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold w357961.w560388.w850890; linarith

theorem w645235 {A B : Submodule K W} (h : A ≤ B) : w850890 A B = 0 := by
  unfold w357961.w560388.w850890; rw [sup_eq_right.2 h, sub_self]

theorem w631044 (A B C : Submodule K W) : w850890 A C ≤ w850890 A B + w850890 B C := by
  have h1 := w400477 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    w753431 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    w753431 (le_inf le_sup_right le_sup_left)
  unfold w357961.w560388.w850890; linarith

theorem w741586 (A B C : Submodule K W) : w850890 A (B ⊓ C) ≤ w850890 A B + w850890 A C := by
  have h1 := w400477 (A ⊔ B) (A ⊔ C)
  have h2 := w400477 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    w753431 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    w753431 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold w357961.w560388.w850890; linarith

theorem w453095 (A A' C : Submodule K W) : w850890 (A ⊔ A') C ≤ w850890 A C + w850890 A' C := by
  have h1 := w400477 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    w753431 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    w753431 (le_inf le_sup_right le_sup_right)
  unfold w357961.w560388.w850890; linarith

theorem w187291 (A A' : Submodule K W) :
    w850890 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have w791086 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have w376330 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold w357961.w560388.w850890
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem w618126 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

end w153039

open w153039 in
theorem w858240 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : w689164 (w667447 ι V)) :
    x.eval (w124998 p dep N y) = (w465421 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (w124998 p dep N y) ⊔ x'.eval (w124998 p dep N y) = (w465421 p dep N y x ⊓ w465421 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (w124998 p dep N y) ⊓ x'.eval (w124998 p dep N y) = (w465421 p dep N y x ⊔ w465421 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

open w153039 in
theorem v452230 : v739701 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) := Nat.cast_nonneg _
  have ev : ∀ w : w689164 (w667447 ι V), w.eval (w124998 p dep N y) = (w465421 p dep N y w).dualAnnihilator :=
    w858240 p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold w726233 w518481; rw [ev, ev, w187291]
  · exact div_nonneg (w227652 _ _) hd
  · exact div_le_one' (w174240 _ _) hd
  · intro h
    unfold w726233
    rw [ev, ev, w645235 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold w726233; exact w618126 (w631044 _ _ _) hd
  · unfold w726233
    exact w618126 (by
      show w850890 _ (x'.eval (w124998 p dep N y) ⊓ x''.eval (w124998 p dep N y)) ≤ _
      exact w741586 _ _ _) hd
  · unfold w726233
    exact w618126 (by
      show w850890 (x.eval (w124998 p dep N y) ⊔ x'.eval (w124998 p dep N y)) _ ≤ _
      exact w453095 _ _ _) hd

end w439130.w949381
