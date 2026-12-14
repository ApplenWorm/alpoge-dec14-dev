module
public import P.M07045

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w461549 (P : w466598 g M) (G : MvPolynomial P.v185394 ℤ) :
    aeval P.w763552 (w110843 ℚ G) = aeval P.w763552 G := by
  change aeval P.w763552 (map (algebraMap ℤ ℚ) G) = _
  exact aeval_map_algebraMap ℚ _ _

private theorem w603543 {τ : Type} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ, w110843 ℚ z = C (N : ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [w110843, map_monomial, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, C (N₂ : ℤ) * z₁ + C (N₁ : ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, e₁, e₂, w110843, map_C, map_C]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring

private theorem w795187 {τ : Type} (w : τ → ℕ) (m : ℕ)
    (z : MvPolynomial τ ℤ) :
    w110843 ℚ (weightedHomogeneousComponent w m z) = weightedHomogeneousComponent w m (w110843 ℚ z) := by
  ext e
  simp only [w110843, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem w250383 (P : w466598 g M)
    {k : MvPolynomial P.v185394 ℚ} (hk : aeval P.w763552 k = 0) (m : ℕ) :
    aeval P.w763552 (weightedHomogeneousComponent P.v668546 m k) = 0 := by
  obtain ⟨N, hN, z, hz⟩ := w603543 k
  have w333658 : z ∈ P.v714870 := by
    rw [w466598.v714870, RingHom.mem_ker, ← w461549, hz, map_mul, hk, mul_zero]
  have h := P.w216790 w333658 m
  rw [w466598.v714870, RingHom.mem_ker, ← w461549, w795187, hz,
    weightedHomogeneousComponent_C_mul, map_mul, aeval_C] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  exact (map_ne_zero (algebraMap ℚ (w951984 g))).mpr (Nat.cast_ne_zero.mpr hN.ne')

private theorem w407104 {τ : Type} {w : τ → ℕ} {T : MvPolynomial τ ℚ} {d : ℕ}
    (hT : T.IsWeightedHomogeneous w d) (hd : 0 < d) (y : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w 0 (T * y) = 0 := by
  classical
  ext e
  have hz : (0 : MvPolynomial τ ℚ).coeff e = 0 := by simp
  rw [coeff_weightedHomogeneousComponent, hz, coeff_mul]
  split_ifs with he
  · refine Finset.sum_eq_zero fun w085426 hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : T.coeff w085426.1 = 0
    · rw [ha, zero_mul]
    · have h1 : Finsupp.weight w w085426.1 = d := hT ha
      have h2 : Finsupp.weight w w085426.1 + Finsupp.weight w w085426.2 = 0 := by rw [← map_add, hab, he]
      omega
  · rfl

private theorem w892183 (P : w466598 g M)
    (σ₀ : w935068 g 2 → w935068 g M) :
    (w110843 ℚ (w440527 (η := P.η) σ₀)).IsWeightedHomogeneous P.v668546 (4 ^ g) := by
  have h := IsWeightedHomogeneous.prod (w := P.v668546) Finset.univ
    (fun s => (X (Sum.inl (σ₀ s)) : MvPolynomial P.v185394 ℚ)) (fun _ => 1)
    fun s _ => isWeightedHomogeneous_X ℚ P.v668546 (Sum.inl (σ₀ s))
  have hcard : Fintype.card (w935068 g 2) = 4 ^ g := by
    simp only [w935068, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at h
  simpa [w440527, w110843, map_prod] using h

theorem w601944 {P : w466598 g M} {m : ℕ} (f : Fin m → MvPolynomial P.v185394 ℤ)
    (hf : ∀ j, f j ∈ P.v714870) (w477261 : ∀ F ∈ P.v714870, ∃ n : ℕ, 0 < n ∧ n • F ∈ Ideal.span (Set.range f))
    (σ₀ : w935068 g 2 → w935068 g M) (n : (w935068 g 2 → w935068 g M) → ℤ)
    (hreg : ∀ x, w110843 ℚ (w875034 (η := P.η) n) * x ∈ w157457 P f σ₀ → x ∈ w157457 P f σ₀) :
    w692956 M n ≠ 0 := by
  intro h0
  have hch : w875034 (η := P.η) n ∈ P.v714870 := by
    rw [w466598.v714870, RingHom.mem_ker, P.w803989, h0, map_zero]
  obtain ⟨N, hN, w491223⟩ := w477261 _ hch
  have h1 : w110843 ℚ (N • w875034 (η := P.η) n) ∈ w157457 P f σ₀ := by
    have h := Ideal.mem_map_of_mem (w110843 ℚ) w491223
    rw [Ideal.map_span] at h
    refine Ideal.span_mono ?_ h
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨some j, rfl⟩
  rw [map_nsmul] at h1
  have h2 := Submodule.smul_of_tower_mem _ ((N : ℚ)⁻¹) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN.ne')] at h2
  have w313712 : (1 : MvPolynomial P.v185394 ℚ) ∈ w157457 P f σ₀ := hreg 1 (by rwa [mul_one])
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp w313712
  rw [Fintype.sum_option] at hc
  have hw := congrArg (fun p => aeval P.w763552 (weightedHomogeneousComponent P.v668546 0 p)) hc
  simp only [map_add, map_sum] at hw
  rw [(isWeightedHomogeneous_one (R := ℚ) P.v668546).weightedHomogeneousComponent_same, map_one] at hw
  have hT : weightedHomogeneousComponent P.v668546 0
      (c none * Option.elim none (w110843 ℚ (w440527 (η := P.η) σ₀)) fun j => w110843 ℚ (f j)) = 0 := by
    rw [Option.elim_none, mul_comm]
    exact w407104 (w892183 P σ₀)
      (by positivity) _
  have w513829 : ∀ j, aeval P.w763552 (weightedHomogeneousComponent P.v668546 0
      (c (some j) * Option.elim (some j) (w110843 ℚ (w440527 (η := P.η) σ₀)) fun j => w110843 ℚ (f j))) = 0 := by
    intro j
    refine w250383 P ?_ 0
    rw [Option.elim_some, map_mul, w461549, RingHom.mem_ker.mp (hf j), mul_zero]
  simp only [hT, map_zero, zero_add, w513829, Finset.sum_const_zero] at hw
  exact one_ne_zero hw.symm

end w439130.w611278.w808686
