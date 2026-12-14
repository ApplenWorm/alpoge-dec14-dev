module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

private lemma w245526 {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    w526547 W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * w526547 (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [w526547, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem w569686 : w321144 := by
  classical
  intro w557215 K _ W C
  obtain ⟨e, he⟩ := w557215 K W C
  refine ⟨e, fun p T _ hT => ?_⟩
  have w728137 : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, w526547 (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have w602379 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ w602379, w245526]
  rw [w546650, w546650, w728137, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, w526547 (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

end w387988
