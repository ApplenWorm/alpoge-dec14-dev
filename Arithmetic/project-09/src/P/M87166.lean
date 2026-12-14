module

public import P.M92575

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace w357961.w560388.w912045
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (a b c : M.F)

theorem w307307 : w741632 a b c (0 : w702044 p) = a := ite_eq_left rfl
theorem w436195 : w741632 a b c (1 : w702044 p) = b := by simp [w741632]
theorem w044821 : w741632 a b c ∞ = c := by simp [w741632]
theorem w982257 {P : OnePoint (w702044 p) → Prop} : (∀ v ∈ w592841 p, P v) ↔ P (0 : w702044 p) ∧ P (1 : w702044 p) ∧ P ∞ := by
  simp only [w592841, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev w255853 (s : OnePoint (w702044 p)) : M.F := w926984 p (w592841 p) (w741632 a b c) s

theorem w427782 (s : w702044 p) : w255853 b a c (1 - s : w702044 p) = w255853 a b c s := by
  classical
  let γ : GL (Fin 2) (w702044 p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : w702044 p, γ • (t : OnePoint (w702044 p)) = (1 - t : w702044 p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : w702044 p) : OnePoint (w702044 p)) = (1 : w702044 p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : w702044 p) : OnePoint (w702044 p)) = (0 : w702044 p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (w702044 p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (w592841 p).image (γ • ·) = w592841 p := by
    simp only [w592841, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [w255853, w255853, ← w678198 p _ (w741632 a b c) s γ, nodes, fin]
  refine w771558 p _ _ _ _ (w982257.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, w307307, w436195]
  · rw [inv_smul_eq_iff.2 e₀.symm, w307307, w436195]
  · rw [inv_smul_eq_iff.2 e.symm, w044821, w044821]

section w761229
variable {a b c} {N : w816164 M} (ha : N.w746031 a) (hb : N.w746031 b) (hc : N.w746031 c) (s : OnePoint (w702044 p))
include ha hb hc
private theorem w059711 : ∀ v ∈ w592841 p, N.w746031 (w741632 a b c v) :=
  w982257.2 ⟨by rwa [w307307], by rwa [w436195], by rwa [w044821]⟩
theorem w785997 : N.w746031 (w255853 a b c s) := w275538 p _ _ s N.w224517 (w059711 ha hb hc)
theorem w062099 : w255853 a b (c ⊞₂ N.up) s = w255853 a b c s ⊞₂ N.up := by
  classical
  have keep := w406516 p _ _ s N.w224517 (w059711 ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [w592841]), one_smul] at keep
  refine (w771558 p _ _ _ _ (w982257.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [w307307, w307307, ite_eq_right (OnePoint.coe_ne_infty _), w903466.v720974, w360789]
  · rw [w436195, w436195, ite_eq_right (OnePoint.coe_ne_infty _), w903466.v720974, w360789]
  · rw [w044821, w044821, ite_eq_left rfl, one_smul]
end w761229

theorem w119045 {m : ℕ} {κ : ℝ} (X : w248723 m M κ) (g : w234091 p m) (s : OnePoint (w702044 p)) :
    X.a g • w255853 a b c s = w255853 (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (w761758 p _ _ s (X.act.hom g) (X.act.w553964 g Unit)).symm.trans
    (w771558 p _ _ _ _ (w982257.2 ⟨?_, ?_, ?_⟩))
  · rw [w307307, w307307]; rfl
  · rw [w436195, w436195]; rfl
  · rw [w044821, w044821]; rfl

end w357961.w560388.w912045
