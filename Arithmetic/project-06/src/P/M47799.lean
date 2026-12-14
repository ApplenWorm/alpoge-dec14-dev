import P.M42997

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

namespace w852828

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem w130148 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem w713599 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem w280260 (A B : Submodule K W) : 0 ≤ w850890 A B := by
  have := w713599 (le_sup_right : B ≤ A ⊔ B)
  unfold w357961.w560388.w850890; linarith

theorem w918521 (A B : Submodule K W) : w850890 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold w357961.w560388.w850890; linarith

omit [FiniteDimensional K W] in
theorem w502497 {A B : Submodule K W} (h : A ≤ B) : w850890 A B = 0 := by
  unfold w357961.w560388.w850890; rw [sup_eq_right.2 h, sub_self]

theorem w376595 (A B C : Submodule K W) : w850890 A C ≤ w850890 A B + w850890 B C := by
  have h1 := w130148 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    w713599 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    w713599 (le_inf le_sup_right le_sup_left)
  unfold w357961.w560388.w850890; linarith

theorem w103545 (A B C : Submodule K W) : w850890 A (B ⊓ C) ≤ w850890 A B + w850890 A C := by
  have h1 := w130148 (A ⊔ B) (A ⊔ C)
  have h2 := w130148 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    w713599 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    w713599 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold w357961.w560388.w850890; linarith

theorem w740919 (A A' C : Submodule K W) : w850890 (A ⊔ A') C ≤ w850890 A C + w850890 A' C := by
  have h1 := w130148 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    w713599 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    w713599 (le_inf le_sup_right le_sup_right)
  unfold w357961.w560388.w850890; linarith

theorem w381168 (A A' : Submodule K W) :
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

theorem w925501 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem w357948 {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem w325486 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → v608917 p) (x : w689164 (w667447 ι V)) :
    x.eval (v753862 p dep N y) = (w938566 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊔ x'.eval (v753862 p dep N y) =
      (w938566 p dep N y x ⊓ w938566 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (v753862 p dep N y) ⊓ x'.eval (v753862 p dep N y) =
      (w938566 p dep N y x ⊔ w938566 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end w852828

open w852828 in
theorem w390481 : w852828 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N) := Nat.cast_nonneg _
  have he : ∀ w : w689164 (w667447 ι V), w.eval (v753862 p dep N y) = (w938566 p dep N y w).dualAnnihilator :=
    w325486 p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold w957111 w953118; rw [he, he, w381168]
  · exact div_nonneg (w280260 _ _) hd
  · exact w357948 (w918521 _ _) hd
  · intro h
    unfold w957111
    rw [he, he, w502497 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold w957111; exact w925501 (w376595 _ _ _) hd
  · unfold w957111
    exact w925501 (by
      show w850890 _ (x'.eval (v753862 p dep N y) ⊓ x''.eval (v753862 p dep N y)) ≤ _
      exact w103545 _ _ _) hd
  · unfold w957111
    exact w925501 (by
      show w850890 (x.eval (v753862 p dep N y) ⊔ x'.eval (v753862 p dep N y)) _ ≤ _
      exact w740919 _ _ _) hd

end w439130.w906888.v285448
