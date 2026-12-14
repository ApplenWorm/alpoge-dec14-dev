import P.M54027
import P.M91952

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w476154.G
open PowerSeries Cardinal
open w245920 (w938593 w676963)
variable {p : ℕ} [Fact p.Prime] {u : w938593 p} {e : u.W⟦X⟧ →+* ℂ} {O : Subring ℂ}

theorem v602423 (R : Type) [CommRing R] [IsDomain R] [CharZero R] (h : #R = 𝔠) :
    ∃ e : R →+* ℂ, Function.Injective e ∧ ∀ τ : ℂ ≃+* ℂ, ∀ a : ℂ, IsAlgebraic (τ.toRingHom.comp e).range a := by
  have i : Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
    rw [IsScalarTower.algebraMap_eq R (FractionRing R)]
    exact (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R (FractionRing R))
  have := (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := FractionRing R) (C := AlgebraicClosure (FractionRing R))).2 inferInstance
  have := charZero_of_injective_ringHom i
  have := Module.isTorsionFree_iff_algebraMap_injective.2 i
  obtain ⟨ι⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := AlgebraicClosure (FractionRing R))
    (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1 (mk_complex.trans ((h.ge.trans (mk_le_of_injective i)).antisymm
      ((Algebra.IsAlgebraic.cardinalMk_le_max R _).trans (max_le h.le aleph0_le_continuum)))))
  refine ⟨ι.symm.toRingHom.comp (algebraMap _ _), ι.symm.injective.comp i, fun τ => (ι.symm.trans τ).surjective.forall.2 fun a => ?_⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := R) a).ringHom_of_comp_eq (RingHom.rangeRestrict _) (ι.symm.trans τ).toRingHom
    (fun _ _ k => i ((ι.symm.trans τ).injective (congrArg Subtype.val k))) rfl
def w495851 (e : u.W⟦X⟧ →+* ℂ) (V : ValuationSubring ℂ) {Ω : Type} [Field Ω] (s : V →+* Ω) (j : u.W →+* Ω) : Prop :=
  (∀ f, ∃ h, s ⟨e f, h⟩ = j (constantCoeff f)) ∧ ∀ a, s a ≠ 0 → a.1⁻¹ ∈ V
variable {V : ValuationSubring ℂ} {Ω : Type} [Field Ω] {s : V →+* Ω} {j : u.W →+* Ω}
theorem w495851.v284890 (h : w495851 e V s j) (i : Function.Injective j) {n : ℕ} (k : n ≠ 0) : (n : ℂ)⁻¹ ∈ V :=
  have := charZero_of_injective_ringHom i
  h.2 n ((map_natCast s n).trans_ne (Nat.cast_ne_zero.2 k))
theorem w495851.v099498 (h : w495851 e V s j) (i : Function.Injective j) (A : w676963 u e O) (l : O ≤ V.toSubring) {a : ℂ} (m : a ∈ V) :
    ∃ x y : O, y * a = x ∧ s (Subring.inclusion l y) ≠ 0 :=
  w379868 A (s := s.comp (Subring.inclusion l)) (fun a => .trans ⟨fun z k => (k.map s).ne_zero z, fun k => by_contra fun z => k
    (.of_mul_eq_one ⟨_, h.2 _ z⟩ (Subtype.ext (mul_inv_cancel₀ fun y => z ((congrArg s (Subtype.ext y)).trans s.map_zero))))⟩
      (V.valuation_lt_one_iff ⟨a, l a.2⟩)) (h.v284890 i u.v.hp.1.ne_zero) m
theorem w031609 (A : w676963 u e O) : ∃ (V : ValuationSubring ℂ) (s : V →+* ℂ), w495851 e V s u.W.subtype := by
  have := RingHom.ker_isPrime (constantCoeff (R := u.W))
  have un : ∀ y : (RingHom.ker (constantCoeff (R := u.W))).primeCompl, IsUnit (e y) := fun y =>
    ((map_ne_zero_iff e A.inj).2 fun z => y.2 ((congrArg constantCoeff z).trans (map_zero _))).isUnit
  obtain ⟨V, h, lo⟩ := IsLocalRing.exists_factor_valuationRing (R := Localization.AtPrime (RingHom.ker (constantCoeff (R := u.W))))
    (K := ℂ) (IsLocalization.lift un)
  have w951878 : ∀ f, e f ∈ V := fun f => IsLocalization.lift_eq (S := Localization.AtPrime (RingHom.ker (constantCoeff (R := u.W)))) un f ▸ h _
  obtain ⟨r, r1, w575353⟩ : ∃ r : u.W⟦X⟧ →+* IsLocalRing.ResidueField V, (∀ f, r f = IsLocalRing.residue V ⟨_, w951878 f⟩) ∧
      ∀ f, r f = 0 ↔ constantCoeff f = 0 := ⟨(IsLocalRing.residue V).comp (e.codRestrict V w951878), fun _ => rfl, fun f =>
    (IsLocalRing.residue_eq_zero_iff _).trans (((congrArg (· ∈ nonunits V.toSubring) (Subtype.ext (IsLocalization.lift_eq un f))).to_iff.symm.trans
      (map_mem_nonunits_iff (RingHom.codRestrict _ V.toSubring h) _)).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff
        (Localization.AtPrime (RingHom.ker (constantCoeff (R := u.W)))) (RingHom.ker (constantCoeff (R := u.W))) f))⟩
  have z : w495851 e V (IsLocalRing.residue V) (r.comp C) := ⟨fun f => ⟨w951878 f, (r1 f).symm.trans (sub_eq_zero.1 ((map_sub r _ _).symm.trans
    ((w575353 _).2 (by simp))))⟩, fun a k => ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 k).exists_right_inv.elim fun y k =>
      eq_inv_of_mul_eq_one_right (congrArg Subtype.val k : a.1 * y = 1) ▸ y.2⟩
  have i : Function.Injective (r.comp C) := (injective_iff_map_eq_zero _).2 fun a k => (constantCoeff_C a).symm.trans ((w575353 _).1 k)
  let _ := (r.comp C).toAlgebra
  have := (Module.isTorsionFree_iff_algebraMap_injective (R := u.W)).2 i
  have al : ∀ x : O, IsAlgebraic u.W (IsLocalRing.residue V (Subring.inclusion (w018320 A w951878) x)) := fun x => by
    obtain ⟨P, m, k⟩ := (A.int x).1 x.2
    obtain ⟨P, rfl, -, m⟩ := Polynomial.lifts_and_degree_eq_and_monic (Polynomial.mem_lifts_of_surjective e.rangeRestrict_surjective P) m
    refine IsIntegral.isAlgebraic ⟨P.map constantCoeff, m.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap u.W _).comp constantCoeff = (IsLocalRing.residue V).comp (e.codRestrict V w951878) from
      RingHom.ext fun f => (z.1 f).2.symm, ← Polynomial.hom_eval₂]
    exact (congrArg _ (Subtype.ext ((Polynomial.hom_eval₂ P _ V.subtype _).trans ((Polynomial.eval₂_map _ _ _).symm.trans k :)))).trans
      (map_zero _)
  have : Algebra.IsAlgebraic u.W (IsLocalRing.ResidueField V) := ⟨IsLocalRing.residue_surjective.forall.2 fun a => by
    obtain ⟨x, y, k, n⟩ := z.v099498 i A (w018320 A w951878) a.2
    refine .of_mul (mem_nonZeroDivisors_of_ne_zero n) (al y) ?_
    rw [← map_mul]
    exact (congrArg (fun b => IsAlgebraic u.W (IsLocalRing.residue V b)) (Subtype.ext k)).mpr (al x)⟩
  let g : IsLocalRing.ResidueField V →ₐ[u.W] ℂ := IsAlgClosed.lift
  exact ⟨V, g.toRingHom.comp (IsLocalRing.residue V), fun f => ⟨w951878 f, (congrArg g (z.1 f).2).trans (g.commutes _)⟩,
    fun a k => z.2 a fun y => k ((congrArg g y).trans (map_zero g))⟩

theorem w123203 : w245920.w479553 := fun p _ u => by
  have : CharZero u.W⟦X⟧ := charZero_of_injective_ringHom C_injective
  obtain ⟨e, i, al⟩ := v602423 u.W⟦X⟧ (((card _).trans_le ((power_le_power_right ((mk_le_of_injective Subtype.val_injective).trans_eq
    mk_complex)).trans_eq continuum_power_aleph0)).antisymm (w641148 u.W))
  have A : ∀ τ : ℂ ≃+* ℂ, w676963 u (τ.toRingHom.comp e) (integralClosure (τ.toRingHom.comp e).range ℂ).toSubring := fun τ =>
    ⟨τ.injective.comp i, al τ, fun _ => .rfl⟩
  obtain ⟨V, s, z⟩ := w031609 (A (.refl ℂ))
  have q : ∀ a : (algebraicClosure ℚ ℂ).toSubfield, a.1 ∈ V := fun a => (IsIntegrallyClosed.isIntegral_iff.1
    ((mem_algebraicClosure_iff'.1 a.2).map_of_comp_eq (T := V) ((Rat.castHom ℂ).codRestrict V fun c => by
      rw [Rat.coe_castHom, Rat.cast_def, div_eq_mul_inv]
      exact mul_mem (intCast_mem V _) (z.v284890 Subtype.val_injective c.den_nz)) (RingHom.id ℂ) (Subsingleton.elim _ _))).elim
    fun y k => (show y.1 = a from k) ▸ y.2
  obtain ⟨τ, hτ⟩ := (w810138.F.w094303 _ ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype).1
    (s.comp ((Subfield.subtype _).codRestrict V q))
  have z' : w495851 (τ.toRingHom.comp e) (V.comap τ.symm.toRingHom) (s.comp (τ.symm.toRingHom.restrict _ V fun _ => id)) u.W.subtype :=
    ⟨fun f => (z.1 f).elim fun h k => ⟨show τ.symm (τ (e f)) ∈ V from (τ.symm_apply_apply _).symm ▸ h,
      (congrArg s (Subtype.ext (τ.symm_apply_apply _))).trans k⟩, fun a k => show τ.symm _ ∈ V from (map_inv₀ τ.symm _).symm ▸ z.2 _ k⟩
  have l := w018320 (A τ) fun f => (z'.1 f).1
  exact ⟨_, _, _, l, _, A τ, fun a k => (hτ ⟨τ.symm a, mem_algebraicClosure_iff.2 (k.algHom τ.symm.toRingHom.toRatAlgHom)⟩).symm.trans
    (τ.apply_symm_apply _), fun f a k => (congrArg _ (Subtype.ext k)).trans (z'.1 f).2, fun a => ⟨fun m =>
      let ⟨x, y, b, c⟩ := z'.v099498 Subtype.val_injective (A τ) l m; ⟨x, y, c, (mul_comm _ _).trans b⟩, fun ⟨x, y, c, b⟩ =>
        (eq_mul_inv_iff_mul_eq₀ fun k => c (by rw [show y = 0 from Subtype.ext k, map_zero, map_zero])).2 b ▸
          mul_mem (l x.2) (z'.2 _ c)⟩⟩

end w581521.w476154.G
