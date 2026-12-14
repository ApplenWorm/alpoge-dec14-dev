import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry v861911 w919280

theorem w096806.v665726 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal B) [p.IsPrime] {a : B}
    (ha : a ∈ p) (u : Algebra.FormallyUnramified A
      (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}))
    (d : Derivation A B p.ResidueField) (h : d a = 0) (b : B) : d b = 0 := by
  have : ∀ d : Derivation A B p.ResidueField, d a = 0 → ∃ G : (Localization.AtPrime p ⧸ Ideal.span
      {algebraMap B (Localization.AtPrime p) a}) →ₐ[A] TrivSqZeroExt p.ResidueField p.ResidueField,
      ∀ b, G (Ideal.Quotient.mk _ (algebraMap B _ b)) = (algebraMap B p.ResidueField b, d b) := fun d h => by
    let g : B →ₐ[A] TrivSqZeroExt p.ResidueField p.ResidueField :=
      { toFun := fun b => (algebraMap B p.ResidueField b, d b)
        map_one' := TrivSqZeroExt.ext (map_one (algebraMap B p.ResidueField)) d.map_one_eq_zero
        map_mul' := fun x y => TrivSqZeroExt.ext (map_mul (algebraMap B p.ResidueField) x y) ((d.leibniz x y).trans (by
          rw [Algebra.smul_def, Algebra.smul_def, mul_comm _ (d x)]
          rfl))
        map_zero' := TrivSqZeroExt.ext (map_zero (algebraMap B p.ResidueField)) d.map_zero
        map_add' := fun x y => TrivSqZeroExt.ext (map_add (algebraMap B p.ResidueField) x y) (d.map_add x y)
        commutes' := fun x => TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply A B p.ResidueField x).symm
          (d.map_algebraMap x) }
    have hg : ∀ y : p.primeCompl, IsUnit (g y) := fun y => TrivSqZeroExt.isUnit_iff_isUnit_fst.2
      (Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.1 y.2))
    refine ⟨Ideal.Quotient.liftₐ _ (IsLocalization.liftAlgHom hg) fun x hx => ?_, fun b => IsLocalization.lift_eq hg b⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have : g a = 0 := TrivSqZeroExt.ext (Ideal.algebraMap_residueField_eq_zero.2 ha) h
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ ((IsLocalization.lift_eq hg a).trans this))
  obtain ⟨G, hG⟩ := this d h
  obtain ⟨G', hG'⟩ := this 0 rfl
  have e := Algebra.FormallyUnramified.lift_unique_of_ringHom
    (TrivSqZeroExt.fstHom p.ResidueField p.ResidueField p.ResidueField).toRingHom ⟨2, TrivSqZeroExt.kerIdeal_sq _ _⟩
    G G' (Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun b =>
      (congrArg Prod.fst (hG b)).trans (congrArg Prod.fst (hG' b)).symm)))
  exact congrArg Prod.snd ((hG b).symm.trans (e ▸ hG' b))

theorem w096806 : w252071 := by
  intro b A B _ _ _ δ h p _ a ha u m
  have z := w096806.v665726 p ha u
  obtain ⟨d, d', x, y, n⟩ := b.w479563 A B δ h p.ResidueField
    (z ((Algebra.linearMap B _).compDer δ) (Ideal.algebraMap_residueField_eq_zero.2 m))
  have e : ∀ b, d' a * d b - d a * d' b = 0 := z (d' a • d - d a • d') (sub_eq_zero.2 (mul_comm _ _))
  refine n (mul_left_cancel₀ (a := d a) (fun h => n (by rw [z d h, z d h, zero_mul, zero_mul])) ?_)
  linear_combination d y * e x - d x * e y

end w439130.w285463.v296206
