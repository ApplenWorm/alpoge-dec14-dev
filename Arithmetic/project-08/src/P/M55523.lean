module

public import P.M80805

@[expose] public section

namespace w387988

open Polynomial

variable {F : Type} [Field F]

private theorem w802058 (z : PowerSeries F) (p : F[X]) :
    PowerSeries.constantCoeff (aeval z p) = p.eval (PowerSeries.constantCoeff z) := by
  rw [aeval_def, hom_eval₂]
  have h : (PowerSeries.constantCoeff).comp (algebraMap F (PowerSeries F)) = RingHom.id F := by
    ext a
    simp
  rw [h, eval₂_id]

private theorem w564559 (g : PowerSeries F) (s : F) (hs : (2 : F) * s ≠ 0)
    (hg : PowerSeries.constantCoeff g = s ^ 2) :
    ∃ v : PowerSeries F, v ^ 2 = g ∧ PowerSeries.constantCoeff v = s := by
  have hI : HenselianRing (PowerSeries F) (Ideal.span {PowerSeries.X}) := inferInstance
  have h₁ : eval (PowerSeries.C s) (X ^ 2 - C g) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp [hg]
  have h₂ : IsUnit ((Ideal.Quotient.mk (Ideal.span {PowerSeries.X}))
      (eval (PowerSeries.C s) (derivative (X ^ 2 - C g)))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [derivative_X_pow, one_add_one_eq_two, map_ofNat] using hs
  obtain ⟨v, w573381, hv'⟩ :=
    hI.is_henselian (X ^ 2 - C g) (monic_X_pow_sub_C g two_ne_zero) (PowerSeries.C s) h₁ h₂
  refine ⟨v, ?_, ?_⟩
  · simpa [sub_eq_zero] using w573381
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hv'
    simpa [sub_eq_zero] using hv'

section Embedding

variable {L : Type} [Field L] [Algebra F L] (ι : PowerSeries F →ₐ[F] L)

private theorem w701676 (hι : Function.Injective ι) (w : PowerSeries F)
    (hw : PowerSeries.constantCoeff w ≠ 0) (q : F[X]) :
    ι PowerSeries.X ^ (2 * q.natDegree) * aeval (ι w / ι PowerSeries.X ^ 2) q =
      ι (w ^ q.natDegree * aeval (PowerSeries.X ^ 2 * w⁻¹) q.reverse) := by
  have hX : ι PowerSeries.X ≠ 0 := by
    rw [← map_zero ι]
    exact hι.ne PowerSeries.X_ne_zero
  have hW : ι w ≠ 0 := by
    rw [← map_zero ι]
    exact hι.ne fun h => hw (by simp [h])
  have hinv : ι w⁻¹ = (ι w)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, PowerSeries.inv_mul_cancel w hw, map_one]
  have hz : ι w / ι PowerSeries.X ^ 2 ≠ 0 := div_ne_zero hW (pow_ne_zero _ hX)
  let _ := invertibleOfNonzero hz
  rw [aeval_def, ← eval₂_reverse_mul_pow, map_mul, map_pow, ← aeval_algHom_apply, map_mul,
    map_pow, hinv, invOf_eq_inv, inv_div, aeval_def, div_eq_mul_inv, div_pow, pow_mul]
  field_simp

private theorem w683406 (w : PowerSeries F) (q : F[X]) :
    PowerSeries.constantCoeff (w ^ q.natDegree * aeval (PowerSeries.X ^ 2 * w⁻¹) q.reverse) =
      PowerSeries.constantCoeff w ^ q.natDegree * q.leadingCoeff := by
  rw [map_mul, map_pow, w802058]
  simp [← coeff_zero_eq_eval_zero, coeff_zero_reverse]

private theorem w727357 [CharZero F] (hι : Function.Injective ι)
    (A B e s : F) (N M : F[X]) (hQ : s ^ 2 = e ^ 3 + A * e + B) (hs : s ≠ 0)
    (hcop : IsCoprime N M) (w795580 : N.degree < M.degree)
    (hyp : ∀ x y : L, y ^ 2 = x ^ 3 + algebraMap F L A * x + algebraMap F L B →
        (∀ q : F[X], q ≠ 0 → aeval x q ≠ 0) →
        (∀ q : F[X], q ≠ 0 →
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) q ≠
            0) →
        aeval x N * aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x -
            algebraMap F L e) M =
          aeval (((y + algebraMap F L s) / (x - algebraMap F L e)) ^ 2 - x - algebraMap F L e) N *
            aeval x M) :
    M.eval e ≠ 0 := by
  intro w262441
  set xs : PowerSeries F := PowerSeries.X + PowerSeries.C e
  obtain ⟨v, w573381, w961853⟩ := w564559
    (xs ^ 3 + PowerSeries.C A * xs + PowerSeries.C B) s (mul_ne_zero two_ne_zero hs)
    (by simp [xs, hQ])
  set w : PowerSeries F :=
    (v + PowerSeries.C s) ^ 2 - (xs + PowerSeries.C e) * PowerSeries.X ^ 2
  have hw0 : PowerSeries.constantCoeff w ≠ 0 := by
    have : PowerSeries.constantCoeff w = (2 * s) ^ 2 := by
      simp [w, w961853]
      ring
    rw [this]
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero hs)
  have hX : ι PowerSeries.X ≠ 0 := by
    rw [← map_zero ι]
    exact hι.ne PowerSeries.X_ne_zero
  have hC : ∀ a : F, ι (PowerSeries.C a) = algebraMap F L a := fun a => by
    rw [← PowerSeries.algebraMap_eq]
    exact ι.commutes a
  have hxe : ι xs - algebraMap F L e = ι PowerSeries.X := by
    simp [xs, hC]
  have hx' : ((ι v + algebraMap F L s) / (ι xs - algebraMap F L e)) ^ 2 - ι xs -
      algebraMap F L e = ι w / ι PowerSeries.X ^ 2 := by
    rw [hxe]
    field_simp
    simp [w, xs, hC]
    ring
  have w459568 : ι v ^ 2 = ι xs ^ 3 + algebraMap F L A * ι xs + algebraMap F L B := by
    rw [← map_pow, w573381]
    simp [hC]
  have hxq : ∀ q : F[X], aeval (ι xs) q = ι (aeval xs q) := fun q => aeval_algHom_apply ι xs q
  have htx : ∀ q : F[X], q ≠ 0 → aeval (ι xs) q ≠ 0 := by
    intro q hq
    rw [hxq, ← map_zero ι]
    refine hι.ne ?_
    have hcoe : aeval xs q = ((q.comp (X + C e) : F[X]) : PowerSeries F) := by
      rw [← Polynomial.eval₂_C_X_eq_coe, ← PowerSeries.algebraMap_eq, ← aeval_def, aeval_comp]
      simp [xs]
    rw [hcoe, Ne, Polynomial.coe_eq_zero_iff, comp_X_add_C_eq_zero_iff]
    exact hq
  have w483835 : ∀ q : F[X], q ≠ 0 → aeval (ι w / ι PowerSeries.X ^ 2) q ≠ 0 := by
    intro q hq h
    have h1 := w701676 ι hι w hw0 q
    rw [h, mul_zero, eq_comm, ← map_zero ι] at h1
    have h2 := congrArg PowerSeries.constantCoeff (hι h1)
    rw [w683406, map_zero] at h2
    exact mul_ne_zero (pow_ne_zero _ hw0) (leadingCoeff_ne_zero.mpr hq) h2
  have key := hyp (ι xs) (ι v) w459568 htx (by rw [hx']; exact w483835)
  rw [hx'] at key
  have hNe : N.eval e ≠ 0 := by
    intro hNe
    obtain ⟨a, b, hab⟩ := hcop
    have := congrArg (eval e) hab
    simp [hNe, w262441] at this
  have w595136 : N ≠ 0 := by
    rintro rfl
    simp at hNe
  have w646646 : M ≠ 0 := ne_zero_of_degree_gt w795580
  have hnm : N.natDegree < M.natDegree := natDegree_lt_natDegree w595136 w795580
  have w362322 := congrArg (fun z => ι PowerSeries.X ^ (2 * M.natDegree) * z) key
  have hsplit : ι PowerSeries.X ^ (2 * M.natDegree) = ι PowerSeries.X ^
      (2 * (M.natDegree - N.natDegree)) * ι PowerSeries.X ^ (2 * N.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_left_comm, w701676 ι hι w hw0 M, hxq, ← map_mul, hsplit, mul_assoc,
    ← mul_assoc (ι PowerSeries.X ^ (2 * N.natDegree)), w701676 ι hι w hw0 N, hxq,
    ← map_pow, ← map_mul, ← map_mul] at w362322
  have h3 := congrArg PowerSeries.constantCoeff (hι w362322)
  have w240830 : PowerSeries.constantCoeff xs = e := by
    simp [xs]
  rw [map_mul, w683406, w802058, w240830, map_mul,
    map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul] at h3
  exact mul_ne_zero hNe (mul_ne_zero (pow_ne_zero _ hw0) (leadingCoeff_ne_zero.mpr w646646)) h3

end Embedding

theorem w583943 : w896151 := by
  intro F _ _ A B e s N M hQ hs hcop w795580 hyp
  let _ : Algebra F (LaurentSeries F) := HahnSeries.instAlgebra
  exact w727357 (L := LaurentSeries F) (HahnSeries.ofPowerSeriesAlg ℤ F)
    HahnSeries.ofPowerSeries_injective A B e s N M hQ hs hcop w795580 (hyp (LaurentSeries F))

end w387988
