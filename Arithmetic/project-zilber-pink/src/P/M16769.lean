module
public import P.M21319

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : v556251) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem w184736 [DecidableEq D] (q : ℤ) :
    v675756 ω ((q : O) • (1 : Matrix κ κ O)) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [v675756, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hki : k = i
  · subst hki
    have h : (q : O) * ω c = q • ω c := (zsmul_eq_mul (ω c) q).symm
    simp only [ite_true, mul_one, h, map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, true_and, smul_eq_mul]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  · simp [hki]

theorem w675284 {P : Nat.Primes} (hT : T.v001542 P) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (q : ℤ)
    (hq : q ≠ 0) : w711097 T ω (q : O) S = T.w857491 (padicValInt P q) S := by
  classical
  unfold w711097 w796711
  rw [w184736 ω q]
  exact hT S hS q hq

theorem w322787 (S : T.Sub (κ × D)) : w711097 T ω (1 : O) S = S := by
  classical
  unfold w711097 w796711
  have h := w184736 (κ := κ) ω 1
  rw [Int.cast_one, one_smul] at h
  rw [one_smul, h, one_smul]
  exact v747052.Sub.v117787 S

end w883580.Field
