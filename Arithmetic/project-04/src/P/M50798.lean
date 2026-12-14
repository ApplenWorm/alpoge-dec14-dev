module
public import P.M91794

@[expose] public section

namespace w387988.w167031

open TrivSqZeroExt

variable {E A L : Type} [Field E] [CommRing A] [Algebra E A] [Field L] [Algebra A L]

private def w298830 (D : Derivation E A A) : A →+* TrivSqZeroExt L L where
  toFun a := inl (algebraMap A L a) + inr (algebraMap A L (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, map_mul, add_zero]
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add, op_smul_eq_smul, zero_add, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add, add_zero,
      zero_add]

private lemma w385123 (D : Derivation E A A) (a : A) :
    (w298830 (L := L) D a).fst = algebraMap A L a := by
  simp [w298830]

private lemma w064862 (D : Derivation E A A) (a : A) :
    (w298830 (L := L) D a).snd = algebraMap A L (D a) := by
  simp only [w298830, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

variable [IsDomain A] [IsFractionRing A L]

private noncomputable def w772791 (D : Derivation E A A) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := w298830 D) fun y ↦
    isUnit_iff_isUnit_fst.2 <| isUnit_iff_ne_zero.2 <| by
      rw [w385123]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

private lemma w167215 (D : Derivation E A A) (a : A) :
    w772791 (L := L) D (algebraMap A L a) = w298830 D a :=
  IsLocalization.lift_eq (M := nonZeroDivisors A) _ _

private lemma w830124 (D : Derivation E A A) (z : L) :
    (w772791 D z).fst = z := by
  have : (fstHom L L L).toRingHom.comp (w772791 D) = RingHom.id L :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
      simp [w167215, w385123]
  exact RingHom.congr_fun this z

variable [Algebra E L] [IsScalarTower E A L]

private noncomputable def w664487 (D : Derivation E A A) : Derivation E L L :=
  Derivation.mk'
    { toFun z := (w772791 D z).snd
      map_add' x y := by simp
      map_smul' c z := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E A L, map_mul,
          w167215, snd_mul, w830124]
        simp [w385123, w064862, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply] }
    fun x y ↦ by simp [w830124, add_comm, mul_comm]

theorem w020257 : w251319 := by
  intro E A L _ _ _ _ _ _ _ _ _ D
  refine ⟨w664487 D, fun a ↦ ?_⟩
  change (w772791 D (algebraMap A L a)).snd = _
  rw [w167215, w064862]

end w387988.w167031
