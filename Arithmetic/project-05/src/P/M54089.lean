module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open NumberField Module Ideal IsDedekindDomain
open NumberField.FinitePlace (maximalIdeal)

namespace w057571

variable {F : Type} [Field F] [NumberField F]

def w054401 (D : Ideal (𝓞 F)) (w : FinitePlace F) : Ideal (𝓞 F) :=
  (maximalIdeal w).asIdeal ^ multiplicity (maximalIdeal w).asIdeal D

theorem w514404 {D : Ideal (𝓞 F)} {w w' : FinitePlace F} (h : w ≠ w') :
    IsCoprime (w054401 D w) (w054401 D w') := by
  refine IsCoprime.pow (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  refine Ideal.IsMaximal.coprime_of_ne (maximalIdeal w).isMaximal (maximalIdeal w').isMaximal ?_
  intro he
  exact h ((FinitePlace.maximalIdeal_inj w w').mp (HeightOneSpectrum.ext he))

theorem w104856 {D I : Ideal (𝓞 F)} {w : FinitePlace F} (h : ∃ x ∈ I, w (x : F) = 1) :
    IsCoprime (w054401 D w) I := by
  obtain ⟨x, hxI, hx⟩ := h
  refine IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  have hxP : x ∉ (maximalIdeal w).asIdeal := by
    rw [← FinitePlace.norm_eq_one_iff_notMem F]
    simpa using hx
  refine (maximalIdeal w).isMaximal.1.2 _ (lt_of_le_of_ne le_sup_left fun he => hxP ?_)
  exact he ▸ Ideal.mem_sup_right hxI

theorem w427511 {I : Ideal (𝓞 F)} {u : 𝓞 F} (hu : u ∈ I) (t : Finset (FinitePlace F))
    (ht : ∀ w ∈ t, ∃ x ∈ I, w (x : F) = 1) :
    (∏ w ∈ t, w054401 (span {u}) w) * I ∣ span {u} := by
  refine IsCoprime.mul_dvd (IsCoprime.prod_left fun w hw => w104856 (ht w hw)) ?_ ?_
  · exact Finset.prod_dvd_of_coprime (fun w _ w' _ h => w514404 h)
      fun w _ => pow_multiplicity_dvd _ _
  · exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hu)

theorem w407693 {u : 𝓞 F} (hu : u ≠ 0) (w : FinitePlace F) :
    -Real.log (w (u : F)) = Real.log (Ideal.absNorm (w054401 (span {u}) w)) := by
  have h := FinitePlace.apply_mul_absNorm_pow_eq_one w hu
  rw [w054401, map_pow, Nat.cast_pow, eq_inv_of_mul_eq_one_right h, Real.log_inv]

end w057571

open w057571 in
theorem w765503 : w057571 := by
  intro F _ _ I u hu hu0 S hS
  classical
  have hfin : (S ∩ Function.mulSupport fun w : FinitePlace F => w (u : F)).Finite :=
    Set.Finite.inter_of_right (FinitePlace.hasFiniteMulSupport_int hu0) S
  have hsum : ∑ᶠ (w : FinitePlace F) (_ : w ∈ S), Real.log (w (u : F)) =
      ∑ w ∈ hfin.toFinset, Real.log (w (u : F)) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext w
    simp only [Set.mem_inter_iff, Set.Finite.coe_toFinset, Function.mem_support, Function.mem_mulSupport]
    exact ⟨fun h => ⟨⟨h.1, fun h1 => h.2 (by rw [h1, Real.log_one])⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have ht : ∀ w ∈ hfin.toFinset, ∃ x ∈ I, w (x : F) = 1 := fun w hw =>
    hS w (hfin.mem_toFinset.mp hw).1
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (w427511 hu _ ht))
  rw [map_mul, map_prod, Ideal.absNorm_span_singleton] at hdvd
  have hN : Algebra.norm ℤ u ≠ 0 := Algebra.norm_ne_zero_iff.mpr hu0
  have hpos : 0 < (Algebra.norm ℤ u).natAbs := Int.natAbs_pos.mpr hN
  have hle := Nat.le_of_dvd hpos hdvd
  have hA := Nat.pos_of_dvd_of_pos ((dvd_mul_right _ _).trans hdvd) hpos
  have hI := Nat.pos_of_dvd_of_pos ((dvd_mul_left _ _).trans hdvd) hpos
  have w159769 : w439130.v023688 (Algebra.norm ℤ u) = Real.log ((Algebra.norm ℤ u).natAbs : ℝ) := by
    rw [w439130.v023688, max_eq_right (by exact_mod_cast Int.one_le_abs hN), Nat.cast_natAbs, Int.cast_abs]
  rw [hsum, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun w _ => w407693 hu0 w, w159769,
    ← Real.log_prod fun w hw => ?_, ← Real.log_div (by positivity) (by positivity)]
  · refine Real.log_le_log (by exact_mod_cast hA) ?_
    rw [le_div_iff₀ (by exact_mod_cast hI)]
    exact_mod_cast hle
  · exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hA.ne' w hw)

end w439130.v262029.w487073.v631890
