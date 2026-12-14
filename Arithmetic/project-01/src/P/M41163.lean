import Mathlib

noncomputable section

open Polynomial IsLocalRing

namespace w675311.w651187

theorem v485645 (k : Type) [Field k] [IsAlgClosed k] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (O : ValuationSubring K) (u : K), PerfectField (ResidueField O) ∧ (∀ a : k, algebraMap k K a ∈ O) ∧ u ∉ O := by
  let R := PowerSeries k
  let K := FractionRing R
  let O : ValuationSubring K :=
    ValuationSubring.ofSubring (algebraMap R K).range fun x => ValuationRing.isInteger_or_isInteger R x
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let e : R ≃+* O := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  haveI : IsAlgClosed (ResidueField O) := IsAlgClosed.of_ringEquiv k _
    ((PowerSeries.residueFieldOfPowerSeries (k := k)).symm.trans (ResidueField.mapEquiv e))
  refine ⟨K, inferInstance, inferInstance, O, (algebraMap R K PowerSeries.X)⁻¹, inferInstance,
    fun a => ⟨algebraMap k R a, (IsScalarTower.algebraMap_apply k R K a).symm⟩, ?_⟩
  rintro ⟨y, hy⟩
  have hX : algebraMap R K PowerSeries.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]
    exact PowerSeries.X_ne_zero
  have h1 : (PowerSeries.X : PowerSeries k) * y = 1 := hinj (by rw [map_mul, hy, map_one, mul_inv_cancel₀ hX])
  have h2 := congrArg PowerSeries.constantCoeff h1
  simp at h2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w921950 (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) {u : K} (hu : u ∉ O) {p : k[X]}
    (hp : p ≠ 0) : O.valuation (aeval u p) = O.valuation u ^ p.natDegree := by
  have u0 : u ≠ 0 := fun h => hu (h ▸ O.zero_mem)
  letI := invertibleOfNonzero u0
  have hi : u⁻¹ ∈ O := (O.mem_or_inv_mem u).resolve_left hu
  have h1 : O.valuation u⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun h => hu ((O.valuation_le_one_iff u).1 h))
  have hm : ∀ q : k[X], aeval u⁻¹ q ∈ O := fun q => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]
      exact mul_mem (hO _) (pow_mem hi _)
  have hc : O.valuation (algebraMap k K p.leadingCoeff) = 1 := by
    have h0 := leadingCoeff_ne_zero.2 hp
    apply le_antisymm ((O.valuation_le_one_iff _).2 (hO _))
    have h2 := (O.valuation_le_one_iff _).2 (hO p.leadingCoeff⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    exact (inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))).1 h2
  rw [aeval_def, ← eval₂_reverse_mul_pow, map_mul, map_pow, invOf_eq_inv, ← aeval_def, ← divX_mul_X_add p.reverse,
    map_add, map_mul, aeval_X, aeval_C, coeff_zero_reverse, Valuation.map_add_eq_of_lt_right, hc, one_mul]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hm _))) h1

theorem w246800 (O : ValuationSubring K) (hO : ∀ a : k, algebraMap k K a ∈ O) {u : K} (hu : u ∉ O) (p : k[X])
    (B : ℕ) : u⁻¹ ^ B * aeval u p ∈ O ↔ p.natDegree ≤ B := by
  by_cases hp : p = 0
  · simp [hp]
  have h1 : 1 < O.valuation u := not_le.1 fun h => hu ((O.valuation_le_one_iff u).1 h)
  rw [← O.valuation_le_one_iff, map_mul, w921950 O hO hu hp, map_pow, map_inv₀, inv_pow,
    inv_mul_le_one₀ (pow_pos (zero_lt_one.trans h1) _), pow_le_pow_iff_right₀ h1]

theorem const {p : k[X]} {B : ℕ} (hB : ∀ m : ℕ, m < B → (m : k) + 1 ≠ 0) (hd : p.natDegree ≤ B)
    (h : derivative p = 0) : p = C (p.coeff 0) := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    rw [coeff_C_succ]
    by_cases hm : m < B
    · have h2 := coeff_derivative p m
      rw [h, coeff_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_right (hB m hm)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem w986759 {N : ℕ} (Y : Matrix (Fin N) (Fin N) k) (hY : IsNilpotent Y) (hN : ∀ m : ℕ, m < N → (m : k) + 1 ≠ 0) :
    ∃ g : GL (Fin N) k[X], (∀ i j, (g.val i j).natDegree ≤ N) ∧ g.val.map (constantCoeff : k[X] →+* k) = 1 ∧
      g.val.map (derivative' : Derivation k k[X] k[X]) = Y.map (C : k →+* k[X]) * g.val ∧
      ∀ i j, (g.val i j).coeff 1 = Y i j := by
  have h0 : Y ^ N = 0 := by
    have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hY).eq_zero
    have h2 := Matrix.aeval_self_charpoly Y
    rw [sub_eq_zero.1 h] at h2
    simpa using h2
  have hz : ∀ m, N ≤ m → Y ^ m = 0 := fun m hm => pow_eq_zero_of_le hm h0
  let Z : Matrix (Fin N) (Fin N) k[X] := (C : k →+* k[X]).mapMatrix Y
  have w512847 : ∀ m i j, (Z ^ m) i j = C ((Y ^ m) i j) := fun m i j => by
    rw [← map_pow]
    rfl
  let g : Matrix (Fin N) (Fin N) k[X] :=
    ∑ m ∈ Finset.range (N + 1), (monomial m ((m.factorial : k)⁻¹) : k[X]) • Z ^ m
  have hc : ∀ i j m, (g i j).coeff m = (m.factorial : k)⁻¹ * (Y ^ m) i j := by
    intro i j m
    simp only [g, Matrix.sum_apply, Matrix.smul_apply, w512847, smul_eq_mul, finset_sum_coeff, coeff_mul_C,
      coeff_monomial, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [hz m (by omega)]
      simp
  have hu : IsUnit g := by
    simp only [g]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, monomial_zero_one, one_smul]
    apply IsNilpotent.isUnit_add_one
    apply Commute.isNilpotent_sum
    · intro m _
      exact ((hY.map (C : k →+* k[X]).mapMatrix).pow_succ m).smul _
    · intro a b _ _
      exact ((Commute.pow_pow_self Z _ _).smul_left _).smul_right _
  refine ⟨hu.unit, fun i j => ?_, ?_, ?_, fun i j => ?_⟩
  · rw [IsUnit.unit_spec, natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hc, hz m hm.le]
    simp
  · ext i j
    rw [IsUnit.unit_spec, Matrix.map_apply, constantCoeff_apply, hc]
    simp
  · ext i j m
    rw [IsUnit.unit_spec, Matrix.map_apply, Matrix.mul_apply, finset_sum_coeff]
    change (derivative (g i j)).coeff m = _
    simp only [Matrix.map_apply, coeff_C_mul, hc, coeff_derivative]
    have h1 : ∑ x, Y i x * ((m.factorial : k)⁻¹ * (Y ^ m) x j) = (m.factorial : k)⁻¹ * (Y ^ (m + 1)) i j := by
      rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1]
    by_cases hm : m < N
    · have h2 := hN m hm
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_right_comm, mul_right_comm _ _ ((m : k) + 1),
        inv_mul_cancel₀ h2, one_mul]
    · rw [hz (m + 1) (by omega)]
      simp
  · rw [IsUnit.unit_spec, hc]
    simp

end w675311.w651187
