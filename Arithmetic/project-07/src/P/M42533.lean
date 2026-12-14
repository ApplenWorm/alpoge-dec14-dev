module

public import P.M18736
public import P.M82518


@[expose] public section

namespace ZMod

private noncomputable def w574331 {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

private lemma w351881 {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((w574331 hmn x).1 : (ZMod m)ˣ) : ZMod m) =
      castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [w574331, MulEquiv.prodUnits, chineseRemainder, Prod.fst_zmod_cast]

private lemma w895538 {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((w574331 hmn x).2 : (ZMod n)ˣ) : ZMod n) =
      castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [w574331, MulEquiv.prodUnits, chineseRemainder, Prod.snd_zmod_cast]

private lemma w712055 {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (y : ZMod (m * n)) :
    stdAddChar y =
      stdAddChar (castHom (dvd_mul_right m n) (ZMod m) y * (n : ZMod m)⁻¹) *
        stdAddChar (castHom (dvd_mul_left n m) (ZMod n) y * (m : ZMod n)⁻¹) := by
  have key := w523240 hmn (y.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at key
  rw [key, castHom_apply, castHom_apply, cast_eq_val, cast_eq_val]

theorem w942705 {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    w109723 (m * n) h k =
      w109723 m (h * (n : ZMod m)⁻¹) (k * (n : ZMod m)⁻¹) *
        w109723 n (h * (m : ZMod n)⁻¹) (k * (m : ZMod n)⁻¹) := by
  rw [w109723, w109723, w109723, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (w574331 hmn).toEquiv _ _ fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [w712055 hmn, ← Prod.fst_inv, ← Prod.snd_inv, ← map_inv,
    w351881, w351881, w895538,
    w895538]
  simp only [map_add, map_mul, map_intCast]
  congr 2 <;> ring

end ZMod
