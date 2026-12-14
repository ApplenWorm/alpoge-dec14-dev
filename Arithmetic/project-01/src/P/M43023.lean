import Mathlib
set_option autoImplicit false

namespace w341306.w092512
open Matrix
variable {n : ℕ}
theorem w317477 {R k : Type} [CommRing R] [Field k] (π : R →+* k) [IsLocalHom π] {a : Matrix (Fin n) (Fin n) R} (h : π.mapMatrix a = 1) {m : ℕ} (m0 : IsUnit (m : k)) (e : a ^ m = 1) :
    a = 1 := by
  have u : IsUnit (∑ i ∈ Finset.range m, a ^ i) := (isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit π _ (by
    rw [RingHom.map_det, ← isUnit_iff_isUnit_det]
    simpa only [map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_natCast] using m0.map (algebraMap k (Matrix (Fin n) (Fin n) k))))
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 ((geom_sum_mul a m).trans (sub_eq_zero.2 e)))
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {A : Subgroup (GL (Fin n) Ω)} [Finite A] {g : GL (Fin n) Ω}
abbrev v182749 (σ : Ω ≃ₐ[K] Ω) : GL (Fin n) Ω →* GL (Fin n) Ω := GeneralLinearGroup.map (σ : Ω →+* Ω)
theorem w420516 [CharZero Ω] (O : ValuationSubring Ω) {σ : Ω ≃ₐ[K] Ω} (c : v182749 σ g * g⁻¹ ∈ A) (m : (Nat.card A : Ω)⁻¹ ∈ O) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O)
    (s : ∀ x ∈ O, O.valuation (σ x - x) < 1) (i j : Fin n) : σ (g.val i j) = g.val i j := by
  have v : ∀ i j, O.valuation ((((v182749 σ g).val - g.val) * (g⁻¹).val) i j) < 1 := fun i j => by
    rw [Matrix.mul_apply]
    exact O.valuation.map_sum_lt one_ne_zero fun l _ => (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (h l j).2)).trans_lt (s _ (h i l).1))
  obtain ⟨b, hb⟩ : ∃ b : Matrix (Fin n) (Fin n) O, O.subtype.mapMatrix b = ((v182749 σ g).val - g.val) * (g⁻¹).val := ⟨fun i j => ⟨_, (O.valuation_le_one_iff _).1 (v i j).le⟩, rfl⟩
  have e : O.subtype.mapMatrix (b + 1) = (v182749 σ g * g⁻¹).val := by rw [map_add, map_one, hb, sub_mul, Units.mul_inv, sub_add_cancel, Units.val_mul]
  have z := w317477 (IsLocalRing.residue O) (a := b + 1) (m := Nat.card A) (by
    rw [map_add, map_one, add_eq_right]
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 ((congrArg O.valuation (congrFun₂ hb i j)).trans_lt (v i j))))
    (map_natCast (IsLocalRing.residue O) _ ▸ (IsUnit.of_mul_eq_one (a := (Nat.card A : O)) ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')))).map _)
    (Matrix.map_injective O.subtype_injective (show O.subtype.mapMatrix _ = O.subtype.mapMatrix _ by
      rw [map_pow, e, map_one, ← Units.val_pow_eq_pow_val, show (v182749 σ g * g⁻¹) ^ Nat.card A = 1 from congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, c⟩ : A))), Units.val_one]))
  rw [z, map_one] at e
  exact congrArg (fun u : GL (Fin n) Ω => u.val i j) (mul_inv_eq_one.1 (Units.ext e.symm))
variable [IsGalois K Ω]
theorem v957260 (c : ∀ σ : Ω ≃ₐ[K] Ω, v182749 σ g * g⁻¹ ∈ A) (i j : Fin n) : (minpoly K (g.val i j)).natDegree ≤ Nat.card A := by
  rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K _) (Normal.splits inferInstance (g.val i j)), ← Nat.card_eq_fintype_card]
  refine (Nat.card_mono (Set.finite_range fun a : A => (a.1 * g).val i j) fun y m => ?_).trans (Finite.card_range_le _)
  obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (g.val i j)) (Polynomial.aeval_eq_zero_of_mem_rootSet m)
  exact ⟨⟨_, c σ⟩, congrArg (fun u : GL (Fin n) Ω => u.val i j) (inv_mul_cancel_right _ g)⟩
theorem fin {ι : Type} (S : Set ι) (g : ι → GL (Fin n) Ω) (c : ∀ F ∈ S, ∀ σ : Ω ≃ₐ[K] Ω, v182749 σ (g F) * (g F)⁻¹ ∈ A) (M : IntermediateField K Ω) [FiniteDimensional K M]
    (h : ∀ F ∈ S, ∀ i j, (g F).val i j ∈ M) : ∃ s ⊆ S, s.Finite ∧ ∀ F ∈ S, ∃ F₀ ∈ s, ∃ γ : GL (Fin n) K, (g F).val = (g F₀).val * γ.val.map (algebraMap K Ω) := by
  obtain ⟨r, hr⟩ : ∃ r : (M →ₐ[K] Ω) → Ω ≃ₐ[K] Ω, ∀ σ : Ω ≃ₐ[K] Ω, ∃ φ, ∀ F ∈ S, v182749 (r φ) (g F) = v182749 σ (g F) :=
    ⟨Function.invFun fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp M.val, fun σ => ⟨_, fun F m => Units.ext (Matrix.ext fun i j =>
      DFunLike.congr_fun (Function.invFun_eq (f := fun σ : Ω ≃ₐ[K] Ω => σ.toAlgHom.comp M.val) ⟨σ, rfl⟩) ⟨_, h F m i j⟩)⟩⟩
  obtain ⟨s, l, b⟩ := Set.exists_subset_bijOn S fun F φ => v182749 (r φ) (g F) * (g F)⁻¹
  refine ⟨s, l, b.finite_iff_finite.2 ((Set.Finite.pi' fun _ => (Set.toFinite (A : Set (GL (Fin n) Ω)))).subset ?_), fun F m => ?_⟩
  · rintro _ ⟨F, m, rfl⟩ φ
    exact c F m _
  obtain ⟨F₀, m₀, e⟩ := b.surjOn ⟨F, m, rfl⟩
  have x : ∀ σ : Ω ≃ₐ[K] Ω, v182749 σ ((g F₀)⁻¹ * g F) = (g F₀)⁻¹ * g F := fun σ => by
    obtain ⟨φ, q⟩ := hr σ
    have : v182749 (r φ) (g F₀) * (g F₀)⁻¹ = v182749 (r φ) (g F) * (g F)⁻¹ := congrFun e φ
    rw [map_mul, map_inv, ← q F m, ← q F₀ (l m₀), ← eq_mul_inv_iff_mul_eq.1 this, mul_assoc, inv_mul_cancel_left]
  choose γ hγ using fun i j => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).2 fun σ => congrArg (fun u : GL (Fin n) Ω => u.val i j) (x σ)
  have y : (algebraMap K Ω).mapMatrix (of γ) = ((g F₀)⁻¹ * g F).val := Matrix.ext hγ
  refine ⟨F₀, m₀, .mkOfDetNeZero (of γ) fun z => GeneralLinearGroup.det_ne_zero ((g F₀)⁻¹ * g F) (by rw [← y, ← RingHom.map_det, z, map_zero]), ?_⟩
  exact (congrArg Units.val (mul_inv_cancel_left (g F₀) (g F)).symm).trans (congrArg ((g F₀).val * ·) y.symm)
end w341306.w092512
