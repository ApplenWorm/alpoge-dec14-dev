module
public import P.M67968

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w009703 (P : v921748 k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.w622521.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem w443745 {x : F} (hx : w903725 k x) (P : v921748 k F) :
    w093574 k P.u x * w093574 k x P.u = 1 := by
  rw [← w534764 (w847504 P) hx, w853243 (w847504 P)]

private theorem w704422 {x : F} (hx : w903725 k x) (P : v921748 k F) :
    w084503 k x P = -P.v121985 (w093574 k x P.u) := by
  have h := w443745 hx P
  have h1 : w093574 k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : w093574 k x P.u ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := P.v232594 h1 h2
  rw [h, ← algebraMap.coe_one (R := k) (A := F), P.w621130] at this
  rw [w084503]
  omega

theorem w038727 {x : F} (hx : w903725 k x) (P : v921748 k F) : w963748 k x P = w084503 k x P := by
  have hd : w093574 k x ≠ 0 := fun e => by
    simpa [e] using w853243 hx
  obtain ⟨W, hW⟩ := w636393 hd
  have hfin : (Function.support fun P : v921748 k F => w084503 k x P).Finite :=
    W.hasFiniteSupport.subset fun Q hQ => by
      simpa [Function.mem_support, hW Q, w704422 hx Q] using hQ
  simp only [w963748, hfin, ↓reduceDIte, Finsupp.ofSupportFinite_coe]

theorem w101210 {x t : F} (hx : w903725 k x) (ht : w903725 k t) :
    w963748 k t = w963748 k x + w269440 k (w093574 k x t) := by
  ext P
  have h1 : w093574 k P.u x ≠ 0 := left_ne_zero_of_mul_eq_one (w443745 hx P)
  have h2 : w093574 k x t ≠ 0 := (w646193 hx).1 ht
  rw [Finsupp.add_apply, w038727 hx, w038727 ht, w042603, w084503, w084503,
    w534764 (w847504 P) hx, P.v232594 h1 h2]

omit [IsAlgClosed k] [w523590 k F] in
private theorem w730112 (P : v921748 k F) {f : F} (hf : f ≠ 0) :
    ∃ w : F, P.1 w = 1 ∧ f = w * P.u ^ P.v121985 f := by
  refine ⟨f * P.u ^ (-P.v121985 f), ?_, ?_⟩
  · rw [map_mul, w009703, P.w719894 hf, neg_neg, ← WithZero.exp_add, neg_add_cancel,
      WithZero.exp_zero]
  · rw [mul_assoc, ← zpow_add₀ P.w622521.2.2, neg_add_cancel, zpow_zero, mul_one]

theorem w182509 (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (w093574 k P.u f) ≤ 1 := by
  have := w910817 (w093574 k P.u) P hf
  rwa [w853243 (w847504 P), map_one] at this

private theorem w140434 (P : v921748 k F) (w : F) (n : ℤ) :
    w093574 k P.u (w * P.u ^ n) =
      algebraMap k F (n : k) * w * P.u ^ (n - 1) + P.u ^ n * w093574 k P.u w := by
  rw [Derivation.leibniz, Derivation.leibniz_zpow, w853243 (w847504 P)]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one, map_intCast]
  ring

theorem w852390 (P : v921748 k F) {f : F} (hf : f ≠ 0) :
    P.1 (w093574 k P.u f) ≤ WithZero.exp (1 - P.v121985 f) := by
  obtain ⟨w, hw, hfw⟩ := w730112 P hf
  conv_lhs => rw [hfw]
  rw [w140434]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul, map_mul, hw, mul_one, w009703, neg_sub]
    exact mul_le_of_le_one_left' (w425345 P _)
  · rw [map_mul, w009703]
    exact (mul_le_of_le_one_right' (w182509 P hw.le)).trans
      (WithZero.exp_le_exp.2 (by omega))

theorem w603569 (P : v921748 k F) {f : F} (hf : f ≠ 0) (hn : (P.v121985 f : k) ≠ 0) :
    w093574 k P.u f ≠ 0 ∧ P.v121985 (w093574 k P.u f) = P.v121985 f - 1 := by
  obtain ⟨w, hw, hfw⟩ := w730112 P hf
  have h1 : P.1 (algebraMap k F (P.v121985 f : k) * w * P.u ^ (P.v121985 f - 1)) =
      WithZero.exp (1 - P.v121985 f) := by
    rw [map_mul, map_mul, hw, mul_one, w009703, neg_sub, P.2.2 _ hn, one_mul]
  have h2 : P.1 (P.u ^ P.v121985 f * w093574 k P.u w) < WithZero.exp (1 - P.v121985 f) := by
    rw [map_mul, w009703]
    exact (mul_le_of_le_one_right' (w182509 P hw.le)).trans_lt
      (WithZero.exp_lt_exp.2 (by omega))
  have w573381 : P.1 (w093574 k P.u f) = WithZero.exp (1 - P.v121985 f) := by
    conv_lhs => rw [hfw]
    rw [w140434, P.1.map_add_eq_of_lt_left (h1 ▸ h2), h1]
  have h0 : w093574 k P.u f ≠ 0 := fun e => by
    rw [e, map_zero] at w573381
    exact WithZero.exp_ne_zero w573381.symm
  refine ⟨h0, ?_⟩
  rw [v921748.v121985, w573381, WithZero.log_exp]
  omega

end w655421
