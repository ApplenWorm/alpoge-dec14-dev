module
public import P.M26121

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

open Polynomial

private theorem w353978 (P : ℂ[X][X]) :
    Continuous fun p : ℂ × ℂ =>
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval p.1 * p.2 ^ (P.natDegree - k) :=
  continuous_finsetSum _ fun k _ =>
    ((P.coeff k).continuous.comp continuous_fst).mul (continuous_snd.pow _)

private theorem w406956 (P : ℂ[X][X]) (y : ℂ) :
    ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval y * (0 : ℂ) ^ (P.natDegree - k) =
      P.leadingCoeff.eval y := by
  rw [Finset.sum_eq_single P.natDegree]
  · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
  · intro k hk w713276
    have hpos : 0 < P.natDegree - k := by
      have := Finset.mem_range.mp hk
      omega
    simp [zero_pow hpos.ne']
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

private theorem w591937 (P : ℂ[X][X]) (y u : ℂ) (hu : u ≠ 0) :
    (P.map (evalRingHom y)).eval u = u ^ P.natDegree *
      ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval y * u⁻¹ ^ (P.natDegree - k) := by
  rw [eval_map, eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coe_evalRingHom]
  calc (P.coeff k).eval y * u ^ k
      = (P.coeff k).eval y *
          (u ^ k * (u ^ (P.natDegree - k) * u⁻¹ ^ (P.natDegree - k))) := by
        rw [← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
    _ = u ^ P.natDegree * ((P.coeff k).eval y * u⁻¹ ^ (P.natDegree - k)) := by
        rw [← mul_assoc (u ^ k), ← pow_add, Nat.add_sub_cancel' hk']
        ring

theorem w115397 : w207837 := by
  intro ι _ _ A y₀ h
  by_contra w713276
  set P := w681034 A
  have hcont := (w353978 P).continuousAt (x := (y₀, (0 : ℂ)))
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hmem : ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k).eval y₀ * (0 : ℂ) ^ (P.natDegree - k) ∈ ({0}ᶜ : Set ℂ) := by
    rw [w406956]
    exact w713276
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont (hopen.mem_nhds hmem))
  obtain ⟨u, y, hu, hy, w579418⟩ := h δ hδ (2 / δ)
  have w313145 : 0 < 2 / δ := by positivity
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hu
    linarith
  have hinv : ‖u⁻¹‖ < δ := by
    have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [norm_inv, inv_lt_comm₀ hpos hδ]
    have : δ⁻¹ < 2 / δ := by
      rw [div_eq_mul_inv]
      linarith [inv_pos.mpr hδ]
    linarith
  have hd : dist (y, u⁻¹) (y₀, (0 : ℂ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
    exact ⟨hy, hinv⟩
  have hne' := hball hd
  rw [w591937 P y u hu0] at w579418
  exact hne' ((mul_eq_zero.mp w579418).resolve_left (pow_ne_zero _ hu0))

end w439130.v447140.v804606
