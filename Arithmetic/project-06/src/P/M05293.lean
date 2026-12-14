module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.Adjoin.PowerBasis

@[expose] public section

open scoped NumberField IntermediateField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

private lemma w962177 (n : ℕ) :
    2 * ∑ i : Fin n, (Finset.Ioi i).card ≤ n ^ 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n,
    Finset.sum_range_reflect (fun i => i) n, mul_comm, Finset.sum_range_id_mul_two, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem w402829 (θ : 𝓞 K) (hθ : ℚ⟮(θ : K)⟯ = ⊤) {B : ℝ} (hB : 1 ≤ B)
    (w822311 : house (θ : K) ≤ B) :
    0 < RingOfIntegers.exponent θ ∧
      Real.log (RingOfIntegers.exponent θ) ≤ finrank ℚ K ^ 2 * Real.log (2 * B) := by
  classical
  have hint : IsIntegral ℤ (θ : K) := θ.isIntegral_coe
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element hint.tower_top.isAlgebraic hθ
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop hint.tower_top hgen
  have hdim : pb.dim = finrank ℚ K := pb.finrank.symm
  have w175572 : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [pb.basis_eq_pow]; exact hint.pow _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp w175572
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hr]; simp)
  have w143865 : 0 < r.natAbs := Int.natAbs_pos.mpr hr0
  have key : ∀ z : 𝓞 K, (r : K) * (z : K) ∈ Algebra.adjoin ℤ {(θ : K)} := by
    intro z
    have H := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) hint z.isIntegral_coe
    rw [← hr, Algebra.smul_def] at H
    simp only [eq_intCast, map_intCast] at H
    exact H
  have w415429 : ∀ z : 𝓞 K,
      ((r.natAbs : ℕ) : K) * algebraMap (𝓞 K) K z ∈ Algebra.adjoin ℤ {algebraMap (𝓞 K) K θ} := by
    intro z
    rcases Int.natAbs_eq r with h | h
    · have := key z
      rw [h] at this
      simpa using this
    · have := neg_mem (key z)
      rw [h] at this
      simpa using this
  have hmem : ((r.natAbs : ℕ) : 𝓞 K) ∈ conductor ℤ θ := by
    have h1 : ((r.natAbs : ℕ) : K) ∈ IsLocalization.coeSubmodule K (conductor ℤ θ) :=
      mem_coeSubmodule_conductor.mpr w415429
    obtain ⟨a, ha, hak⟩ := Submodule.mem_map.mp h1
    have : a = ((r.natAbs : ℕ) : 𝓞 K) := RingOfIntegers.ext (by simpa using hak)
    rwa [← this]
  have w851893 : RingOfIntegers.exponent θ ≤ r.natAbs := by
    rw [RingOfIntegers.exponent_eq_sInf]
    exact Nat.sInf_le ⟨w143865, hmem⟩
  have w732130 : 0 < RingOfIntegers.exponent θ := by
    rw [RingOfIntegers.exponent_eq_sInf]
    exact (Nat.sInf_mem (⟨r.natAbs, w143865, hmem⟩ :
      {m : ℕ | 0 < m ∧ (m : 𝓞 K) ∈ conductor ℤ θ}.Nonempty)).1
  have h2B : 1 ≤ 2 * B := by linarith
  have hσ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ B := fun σ =>
    (norm_embedding_le_house (θ : K) σ.toRingHom).trans w822311
  have hx : ∀ i j : Fin pb.dim, ∀ e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ),
      ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ (2 * B) ^ 2 := by
    intro i j e
    rw [norm_pow]
    gcongr
    calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hσ _) (hσ _)
      _ = 2 * B := by ring
  have hbound : (r.natAbs : ℝ) ≤ (2 * B) ^ (finrank ℚ K ^ 2) := by
    let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) :=
      (Fintype.equivFinOfCardEq (by rw [AlgHom.card, pb.finrank])).symm
    have hnorm : (r.natAbs : ℝ) = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
      rw [← hr]
      simp [Nat.cast_natAbs]
    rw [hnorm, Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e, norm_prod]
    calc ∏ i, ‖∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
        ≤ ∏ i : Fin pb.dim, ((2 * B) ^ 2) ^ (Finset.Ioi i).card := by
          refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [norm_prod, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hx i j e
      _ = (2 * B) ^ (2 * ∑ i : Fin pb.dim, (Finset.Ioi i).card) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]
      _ ≤ (2 * B) ^ (finrank ℚ K ^ 2) :=
          pow_le_pow_right₀ h2B (hdim ▸ w962177 _)
  refine ⟨w732130, ?_⟩
  calc Real.log (RingOfIntegers.exponent θ) ≤ Real.log (r.natAbs) :=
        Real.log_le_log (by exact_mod_cast w732130) (by exact_mod_cast w851893)
    _ ≤ Real.log ((2 * B) ^ (finrank ℚ K ^ 2)) :=
        Real.log_le_log (by exact_mod_cast w143865) hbound
    _ = finrank ℚ K ^ 2 * Real.log (2 * B) := by
        rw [Real.log_pow]
        push_cast
        ring
