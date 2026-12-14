module

public import P.M92575

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace w357961.w560388.w912045
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (a b c : M.F)

theorem w307307 : w741632 a b c (0 : w702044 p) = a := by
  simp [w741632]
theorem w436195 : w741632 a b c (1 : w702044 p) = b := by
  simp [w741632]
theorem w044821 : w741632 a b c ∞ = c := by
  simp [w741632]
theorem w982257 {P : OnePoint (w702044 p) → Prop} : (∀ v ∈ w592841 p, P v) ↔
    P (0 : w702044 p) ∧ P (1 : w702044 p) ∧ P ∞ := by
  simp [w592841]

abbrev w255853 (s : OnePoint (w702044 p)) : M.F := w926984 p (w592841 p) (w741632 a b c) s

theorem w427782 (s : w702044 p) : w255853 b a c (1 - s : w702044 p) = w255853 a b c s := by
  classical
  let γ : GL (Fin 2) (w702044 p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : w702044 p, γ • (t : OnePoint (w702044 p)) = ((1 - t : w702044 p) : OnePoint (w702044 p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (w702044 p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (w592841 p).image (γ • ·) = w592841 p := by
    simp [w592841, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold w255853
  rw [← w678198 p (w592841 p) (w741632 a b c) s γ, hN, hγ]
  refine w771558 _ _ _ _ _ (w982257.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), w307307, w436195]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), w307307, w436195]
  · rw [inv_smul_eq_iff.2 hi.symm, w044821, w044821]

section w761229
variable {a b c} {N : w816164 M} (ha : N.w746031 a) (hb : N.w746031 b) (hc : N.w746031 c)
  (s : OnePoint (w702044 p))
include ha hb hc
private theorem w059711 : ∀ v ∈ w592841 p, N.w746031 (w741632 a b c v) := by
  exact w982257.2 ⟨by rwa [w307307], by rwa [w436195], by rwa [w044821]⟩
theorem w785997 : N.w746031 (w255853 a b c s) := by
  exact w275538 p _ _ s N.w224517 (w059711 ha hb hc)
theorem w062099 : w255853 a b (c ⊞₂ N.up) s = w255853 a b c s ⊞₂ N.up := by
  classical
  have key := w406516 p (w592841 p) (w741632 a b c) s N.w224517 (w059711 ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ w592841 p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [w592841], one_smul] at key
  rw [← key]
  exact w771558 _ _ _ _ _ (w982257.2 ⟨by simp [w307307, w903466.v720974],
    by simp [w436195, w903466.v720974], by simp [w044821]⟩)
end w761229

theorem w119045 {m : ℕ} {κ : ℝ} (X : w248723 m M κ) (g : w234091 p m) (s : OnePoint (w702044 p)) :
    X.a g • w255853 a b c s = w255853 (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (w761758 p _ _ s (X.act.hom g) (X.act.w553964 g Unit)).symm.trans
    (w771558 _ _ _ _ _ fun v _ => ?_)
  unfold w741632
  split_ifs <;> rfl

end w357961.w560388.w912045
