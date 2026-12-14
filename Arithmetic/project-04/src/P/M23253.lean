import Mathlib
set_option autoImplicit false

namespace w258468.w137454.C
open Polynomial
variable {L S : Type} [Field L] [Field S]

theorem v807956 {R : Type} [CommRing R] (ι : R →+* L) (i : Function.Injective ι) (ψ : R →+* S) : ∃ (A : Subring L) (χ : A →+* S),
    (∀ x ∈ A, ∃ p q, ψ q ≠ 0 ∧ x = ι p / ι q) ∧ ∀ p q, ψ q ≠ 0 → ι q ≠ 0 ∧ ∃ h, χ ⟨ι p / ι q, h⟩ = ψ p / ψ q := by
  have n : ∀ q, ψ q ≠ 0 → ι q ≠ 0 := fun q h => (map_ne_zero_iff ι i).2 fun e => h (by rw [e, map_zero])
  let M := (IsUnit.submonoid S).comap ψ
  have a : ∀ y : M, IsUnit (ι y) := fun y => (n _ (IsUnit.ne_zero y.2)).isUnit
  have b : ∀ y : M, IsUnit (ψ y) := fun y => y.2
  let f := IsLocalization.lift (S := Localization M) a
  have c : ∀ p (q : M), f (IsLocalization.mk' _ p q) = ι p / ι q := fun p q => (IsLocalization.lift_mk'_spec a p _ q).2 (mul_div_cancel₀ _ (a q).ne_zero).symm
  let e := RingEquiv.ofBijective f.rangeRestrict ⟨fun x y h => (IsLocalization.lift_injective_iff a).2 (fun x y => ⟨fun t => by
    rw [← IsLocalization.lift_eq (S := Localization M) a, t, IsLocalization.lift_eq], fun t => by rw [i t]⟩) (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  refine ⟨f.range, (IsLocalization.lift b).comp e.symm.toRingHom, ?_, fun p q h => ⟨n q h, ⟨_, c p ⟨q, h.isUnit⟩⟩, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq M x
    exact ⟨p, q, (b q).ne_zero, c p q⟩
  · exact (congrArg (IsLocalization.lift b) (e.symm_apply_eq.2 (Subtype.ext (c p ⟨q, h.isUnit⟩).symm))).trans
      ((IsLocalization.lift_mk'_spec b p _ ⟨q, h.isUnit⟩).2 (mul_div_cancel₀ _ h).symm)
variable (O : ValuationSubring L) (φ : O →+* S)
theorem v418731 {P : L[X]} (h : P ≠ 0) : ∃ (c : L) (p : O[X]), p.map φ ≠ 0 ∧ P = C c * p.map O.subtype := by
  obtain ⟨i, m, l⟩ := Finset.exists_max_image P.support (fun i => O.valuation (P.coeff i)) (support_nonempty.2 h)
  have c0 := mem_support_iff.1 m
  obtain ⟨p, e⟩ := (mem_lifts (f := O.subtype) (C (P.coeff i)⁻¹ * P)).1 ((lifts_iff_coeff_lifts _).2 fun j => by
    obtain ⟨a, t⟩ := (O.valuation_le_iff (P.coeff j) (P.coeff i)).1 ((em _).elim (l j) fun z => by simp [notMem_support_iff.1 z])
    exact ⟨a, by rw [coeff_C_mul, ← t, inv_mul_eq_div, mul_div_cancel_right₀ _ c0]; rfl⟩)
  refine ⟨P.coeff i, p, fun z => ?_, by rw [e, C_mul', C_mul', smul_inv_smul₀ c0]⟩
  have t := congrArg (coeff · i) e
  simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ c0] at t
  simpa [show p.coeff i = 1 from Subtype.ext t] using congrArg (coeff · i) z
theorem w012462 (s : Function.Surjective φ) (lo : IsLocalHom φ) : ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S), Function.Surjective φ' ∧ IsLocalHom φ' ∧
    O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, (π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π) → algebraMap L (RatFunc L) π ≠ 0 ∧
      O'.valuation (algebraMap L (RatFunc L) π) < 1 ∧ ∀ a, O'.valuation a < 1 → O'.valuation a ≤ O'.valuation (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a) := by
  obtain ⟨A, χ, a1, a2⟩ := v807956 ((algebraMap L[X] (RatFunc L)).comp (mapRingHom O.subtype)) ((RatFunc.algebraMap_injective L).comp (map_injective _ Subtype.val_injective))
    ((algebraMap S[X] (RatFunc S)).comp (mapRingHom φ))
  simp only [RingHom.comp_apply, coe_mapRingHom, map_ne_zero_iff _ (RatFunc.algebraMap_injective S)] at a1 a2
  have b : ∀ a : O, ∃ h, χ ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a) := fun a => by simpa using (a2 (C a) 1 (by simp)).2
  have w279451 : ∃ h, χ ⟨RatFunc.X, h⟩ = RatFunc.X := by simpa using (a2 X 1 (by simp)).2
  have d : ∀ x : RatFunc L, ∃ c u, u ≠ 0 ∧ u ∈ A ∧ u⁻¹ ∈ A ∧ x = algebraMap L _ c * u := fun x => by
    rcases eq_or_ne x 0 with rfl | n
    · exact ⟨0, 1, by simp⟩
    obtain ⟨c, p, p0, e⟩ := v418731 O φ (RatFunc.num_ne_zero n)
    obtain ⟨c', q, q0, e'⟩ := v418731 O φ x.denom_ne_zero
    refine ⟨c / c', _, div_ne_zero (a2 q p p0).1 (a2 p q q0).1, (a2 p q q0).2.1, by rw [inv_div]; exact (a2 q p p0).2.1, x.num_div_denom.symm.trans ?_⟩
    rw [e, e', map_mul, map_mul, mul_div_mul_comm, map_div₀]
    rfl
  have t : ∀ c, algebraMap L (RatFunc L) c ∈ A ↔ c ∈ O := fun c => ⟨fun m => by_contra fun n => by
    have i := (O.mem_or_inv_mem c).resolve_left n
    have c0 : c ≠ 0 := fun z => n (z ▸ O.zero_mem)
    obtain ⟨h, e⟩ := b ⟨_, i⟩
    have u := (IsUnit.of_mul_eq_one (a := (⟨_, h⟩ : A)) ⟨_, m⟩ (Subtype.ext ((map_mul _ _ _).symm.trans (by rw [inv_mul_cancel₀ c0, map_one]; rfl)))).map χ
    rw [e, isUnit_map_iff, isUnit_map_iff, O.valuation_eq_one_iff] at u
    exact n ((O.valuation_le_one_iff c).1 (inv_eq_one.1 ((map_inv₀ _ c).symm.trans u)).le), fun m => (b ⟨c, m⟩).1⟩
  let O' := ValuationSubring.ofSubring A fun x => by
    obtain ⟨c, u, -, u1, w780697, rfl⟩ := d x
    exact (O.mem_or_inv_mem c).imp (fun m => mul_mem ((t c).2 m) u1) fun m => by rw [mul_inv, ← map_inv₀]; exact mul_mem ((t _).2 m) w780697
  have q : O.valuation.IsEquiv (O'.valuation.comap (algebraMap L _)) := Valuation.isEquiv_iff_val_le_one.2 fun {c} =>
    (O.valuation_le_one_iff c).trans ((t c).symm.trans (O'.valuation_le_one_iff _).symm)
  refine ⟨O', χ, fun y => ?_, ⟨fun ⟨x, m⟩ u => ?_⟩, SetLike.ext t, fun π h => ⟨(_root_.map_ne_zero _).2 h.1, q.lt_one_iff_lt_one.1 h.2.1, fun x l => ?_⟩, w279451, b⟩
  · obtain ⟨p, e⟩ := map_surjective φ s y.num
    obtain ⟨p', e'⟩ := map_surjective φ s y.denom
    exact ⟨_, (a2 p p' (e'.trans_ne y.denom_ne_zero)).2.2.trans (by rw [e, e', RatFunc.num_div_denom])⟩
  · obtain ⟨p, p', n, rfl⟩ := a1 x m
    have n' := (map_ne_zero_iff _ (RatFunc.algebraMap_injective S)).1 (div_ne_zero_iff.1 ((a2 p p' n).2.2.symm.trans_ne u.ne_zero)).1
    exact IsUnit.of_mul_eq_one ⟨_, (a2 p' p n').2.1⟩ (Subtype.ext ((div_mul_div_cancel₀ (a2 p p' n).1).trans (div_self (a2 p' p n').1)))
  · obtain ⟨c, u, u0, u1, w780697, rfl⟩ := d x
    rw [map_mul, show O'.valuation u = 1 from (O'.valuation_eq_one_iff ⟨u, u1⟩).1 (IsUnit.of_mul_eq_one ⟨_, w780697⟩ (Subtype.ext (mul_inv_cancel₀ u0))), mul_one] at l ⊢
    exact (q c π).1 (h.2.2 c (q.lt_one_iff_lt_one.2 l))

theorem w405995 (h : IsDiscreteValuationRing O) (π : O) : Irreducible π ↔ (π : L) ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π := by
  refine ⟨fun i => ?_, fun u => (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 (le_antisymm (fun a m => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ((O.valuation_lt_one_iff π).2 u.2.1)))⟩
  · refine ⟨fun z => i.ne_zero (Subtype.ext z), (O.valuation_lt_one_iff π).1 i.not_isUnit, fun a l => (O.valuation_le_iff _ _).2 ?_⟩
    exact (Ideal.mem_span_singleton'.1 (i.maximalIdeal_eq.le ((O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff a).1 l.le⟩).2 l))).imp fun _ => congrArg Subtype.val
  · exact Ideal.mem_span_singleton'.2 (((O.valuation_le_iff _ _).1 (u.2.2 a ((O.valuation_lt_one_iff a).1 m))).imp fun _ => Subtype.ext)
theorem v784864 [Algebra S L] {ι : Type} {z : ι → L} (h : IsTranscendenceBasis S z) {E : IntermediateField S L} (m : ∀ i, z i ∈ E) : Algebra.IsAlgebraic E L := ⟨fun a =>
  (h.isAlgebraic_field.1 a).ringHom_of_comp_eq (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 m))).toRingHom (RingHom.id L) (RingHom.injective _) rfl⟩
theorem w006725 {n d : ℕ} {v : ℝ} (d0 : 0 < d) (h : (d : ℝ) ≤ ((n * 2 ^ 2 ^ (n + 12) + 1) ^ n : ℕ) * v) : (d : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v := by
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pos_of_mul_pos_right ((Nat.cast_pos.2 d0).trans_le h) (Nat.cast_nonneg _)).le)
  have a : n ≤ 2 ^ (n + 12) := (Nat.le_add_right n 12).trans Nat.lt_two_pow_self.le
  rw [pow_succ 2 (n + 12)]
  generalize 2 ^ (n + 12) = s at a
  rw [pow_mul', mul_two, pow_add]
  exact_mod_cast Nat.pow_le_pow_left (Nat.succ_le_of_lt ((Nat.mul_lt_mul_right (Nat.two_pow_pos s)).2 (a.trans_lt Nat.lt_two_pow_self))) n

end w258468.w137454.C
