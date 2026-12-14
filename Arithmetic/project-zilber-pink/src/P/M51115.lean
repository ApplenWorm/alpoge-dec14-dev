import P.M67839

set_option autoImplicit false
noncomputable section
namespace w581521.w355979
open Matrix w581521.L w581521.w234091

theorem w375114 : w158587 := fun ap cl S w779923 la D ℓ _ y m s c => by
  classical
  obtain ⟨g1, g2, -⟩ := w779923 D ℓ y m
  obtain ⟨s', f⟩ := g2 _ (v023688 (ℓ := ℓ) c)
  obtain ⟨𝒟, d1, d2⟩ := cl D.n (w825663 D.L ℤ).det
  choose! N n0 n1 using la D y m (s ∪ s')
  obtain ⟨B, hB⟩ := (d1.image fun p => ‖((N p.1 p.2 : ℚ_[ℓ]))⁻¹‖).bddAbove
  refine ⟨B, fun g a t x w => ?_⟩
  obtain ⟨L', J, j, e, A, A', α, i, k, a1, a2, a3, w560602⟩ := ap ℓ D g a
  obtain ⟨q, w087246, j', κ, i'⟩ := d2 L' J j k
  have u := (isUnit_iff_isUnit_det _).1 a.1
  have w542239 := w841299 i.1
  obtain ⟨b, r⟩ := n1 _ _ j' (ℓ ^ e) (κ.1 * A) (A' * κ⁻¹.1) (w430843 κ * α) (v023688 e) ⟨(rank_mul_eq_left_of_isUnit_det _ _ w542239).trans i'.1, rfl,
    fun z => by rw [mul_assoc, i.2.2.1, ← mul_assoc, i'.2.2.1, mulVec_mulVec, mul_assoc], fun z o => (congrArg (· ∈ _)
      ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ z) (w932100 _ _).symm))).mp (i'.2.2.2 _ (i.2.2.2 z o))⟩
    ((w418333 _ _).trans ((congrArg _ a1).trans (by rw [mul_smul_comm, Nat.cast_pow]; rfl)))
    ((w418333 _ _).trans ((congrArg (· * _) a2).trans (by
      rw [smul_mul_assoc, Nat.cast_pow, Matrix.mul_inv_rev, inv_eq_right_inv (A := w430843 κ) (w619373 κ).1]))) (fun σ o => by
    obtain ⟨v, v1, v2⟩ := f σ fun z w => o z (Finset.mem_union_right _ w)
    obtain ⟨h, h1, -⟩ := (g1 σ v v1).1
    refine ⟨v, v1, ?_⟩
    rw [← pow_mul, mul_assoc κ.1, mul_assoc κ.1, ← mul_assoc _ A', ← mul_zero κ.1, ← zero_mul κ⁻¹.1]
    refine w587449 w608540 (w587449 (w244208.2 ?_) w608540)
    have := ((((a3.smul e).mul (t h ⟨σ, v, fun z w => o z (Finset.mem_union_left _ w), v1, h1⟩ (w788073 h1 v2))).mul (w560602.smul e)).mono
      (b := (e * 2 : ℕ)) (by omega)).add ((((w835138 A).mul (w897292 h1 (e * 2))).mul (w835138 A')).mono (by omega)).v480196
    refine (congrArg (w385141 ℓ _) ?_).mp this
    rw [← smul_mul_assoc, ← mul_smul_comm]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, Matrix.map_mul, Matrix.map_zero _ (map_zero _)]
    rw [show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α.map Rat.cast = w954871 ℓ A from (w581706 a1).symm,
      show (ℓ : ℚ_[ℓ]) ^ (e : ℤ) • α⁻¹.map Rat.cast = w954871 ℓ A' from (w581706 a2).symm]
    noncomm_ring) x w
  have w314287 : (N q.1 q.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n0 _ _ j').ne'
  have z : w684624 x = (N q.1 q.2 : ℚ)⁻¹ • α⁻¹ *ᵥ w684624 (κ⁻¹.1 *ᵥ b) := by
    rw [w680328, ← r, mulVec_smul, mulVec_smul, inv_smul_smul₀ w314287, mulVec_mulVec, mulVec_mulVec, mul_assoc, ← mul_assoc (w277309 _),
      show w277309 κ⁻¹.1 * w430843 κ = 1 from (w619373 κ).2, one_mul, nonsing_inv_mul _ w542239, one_mulVec]
  rw [show (fun i => (x i : ℚ_[ℓ])) = (N q.1 q.2 : ℚ_[ℓ])⁻¹ • α⁻¹.map Rat.cast *ᵥ fun i => (((κ⁻¹.1 *ᵥ b) i : ℤ) : ℚ_[ℓ]) from
    funext fun i => by
      generalize κ⁻¹.1 *ᵥ b = b' at z
      simpa [w684624, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℚ_[ℓ]) (congrFun z i), mulVec_smul, mulVec_mulVec, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((w560602.v821038 _).trans (by
    simpa using (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => Padic.norm_int_le_one _))).trans (hB ⟨q, w087246, rfl⟩)

end w581521.w355979
