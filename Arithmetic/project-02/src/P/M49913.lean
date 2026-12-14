import Mathlib

open MvPolynomial

namespace w439130.w705092.w151119.w683542

private theorem w822554 {σ L B : Type} [Fintype σ] [CommRing L] [CommRing B] [Algebra L B]
    (ψ : σ → B) (x : σ → L) (h : MvPolynomial σ L) :
    aeval ψ h - algebraMap L B (eval x h) -
      ∑ i, algebraMap L B (eval x (pderiv i h)) * (ψ i - algebraMap L B (x i)) ∈
      (Ideal.span (Set.range fun i => ψ i - algebraMap L B (x i))) ^ 2 := by
  classical
  set I := Ideal.span (Set.range fun i => ψ i - algebraMap L B (x i))
  have hd : ∀ i, ψ i - algebraMap L B (x i) ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [map_add, Finset.sum_add_distrib, add_mul]
    ring
  | mul_X p i hp =>
    set T := aeval ψ p - algebraMap L B (eval x p) -
      ∑ j, algebraMap L B (eval x (pderiv j p)) * (ψ j - algebraMap L B (x j))
    have hsum : ∑ j, algebraMap L B (eval x (pderiv j (p * MvPolynomial.X i))) * (ψ j - algebraMap L B (x j)) =
        algebraMap L B (eval x p) * (ψ i - algebraMap L B (x i)) +
          algebraMap L B (x i) * ∑ j, algebraMap L B (eval x (pderiv j p)) * (ψ j - algebraMap L B (x j)) := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · simp [Pi.single_apply]
      · exact Finset.sum_congr rfl fun j _ => by ring
    have key : aeval ψ (p * MvPolynomial.X i) - algebraMap L B (eval x (p * MvPolynomial.X i)) -
        ∑ j, algebraMap L B (eval x (pderiv j (p * MvPolynomial.X i))) * (ψ j - algebraMap L B (x j)) =
        ψ i * T + ∑ j, algebraMap L B (eval x (pderiv j p)) *
          ((ψ j - algebraMap L B (x j)) * (ψ i - algebraMap L B (x i))) := by
      rw [hsum]
      simp only [T, ← mul_assoc, ← Finset.sum_mul, map_mul, aeval_X, eval_X]
      ring
    rw [key]
    refine add_mem (Ideal.mul_mem_left _ _ hp) (sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_)
    rw [pow_two]; exact Ideal.mul_mem_mul (hd j) (hd i)

theorem w232845 {L K : Type} [Field L] [IsAlgClosed L] [Field K] [Algebra L K]
    (ψ : Fin 3 → K) (k : Fin 3) (G : MvPolynomial (Fin 3) L) (hk : ψ k = 1) (hG : aeval ψ G = 0)
    (w387345 : ∀ x : Fin 3 → L, x k = 1 → eval x G = 0 → ∃ j ≠ k, eval x (pderiv j G) ≠ 0) :
    IsIntegrallyClosed (Algebra.adjoin L (Set.range ψ)) := by
  set B := Algebra.adjoin L (Set.range ψ)
  let ψ' : Fin 3 → B := fun i => ⟨ψ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have w107972 : ∀ h, ((aeval ψ' h : B) : K) = aeval ψ h := fun h => by
    rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]; rfl
  have hsurj : Function.Surjective (aeval ψ' : MvPolynomial (Fin 3) L →ₐ[L] B) := by
    intro b
    have hb : (b : K) ∈ (aeval (R := L) ψ).range := by rw [← Algebra.adjoin_range_eq_range_aeval]; exact b.2
    obtain ⟨h, hh⟩ := hb
    exact ⟨h, Subtype.ext (by rw [w107972]; exact hh)⟩
  have : IsNoetherianRing B := isNoetherianRing_of_surjective _ _ (aeval ψ').toRingHom hsurj
  refine IsIntegrallyClosed.of_localization_maximal fun m hm0 hm => ?_
  obtain ⟨x, hx⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1
    (Ideal.comap_isMaximal_of_surjective (aeval ψ') hsurj (K := m))
  have hmem : ∀ h, aeval ψ' h ∈ m ↔ eval x h = 0 := fun h => by
    rw [← Ideal.mem_comap, hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]; exact Iff.rfl
  set d : Fin 3 → B := fun i => ψ' i - algebraMap L B (x i)
  have hd : ∀ i, d i = aeval ψ' (MvPolynomial.X i - C (x i)) := fun i => by simp [d]
  have hdm : ∀ i, d i ∈ m := fun i => by rw [hd, hmem]; simp
  have w362415 : ψ' k = 1 := Subtype.ext hk
  have hxk : x k = 1 := by
    have := (hmem (MvPolynomial.X k - C 1)).1 (by simp [w362415])
    simpa [sub_eq_zero] using this
  have w860779 : eval x G = 0 := (hmem G).1 (by
    have : aeval ψ' G = 0 := Subtype.ext (by rw [w107972, hG]; rfl)
    rw [this]; exact zero_mem _)
  have hdk : d k = 0 := by simp [d, w362415, hxk]
  set I := Ideal.span (Set.range d)
  have w438260 : m = I := by
    refine le_antisymm (fun b hb => ?_) (Ideal.span_le.2 (Set.range_subset_iff.2 hdm))
    obtain ⟨h, rfl⟩ := hsurj b
    have hT := w822554 ψ' x h
    rw [(hmem h).1 hb, map_zero, sub_zero] at hT
    have h1 : aeval ψ' h - ∑ i, algebraMap L B (eval x (pderiv i h)) * d i ∈ I :=
      Ideal.pow_le_self two_ne_zero hT
    have h2 : ∑ i, algebraMap L B (eval x (pderiv i h)) * d i ∈ I :=
      sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    simpa using add_mem h1 h2
  obtain ⟨j, hjk, hj⟩ := w387345 x hxk w860779
  have w763727 : ∀ j k : Fin 3, j ≠ k → ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ i, i = j ∨ i = k ∨ i = l := by decide
  obtain ⟨l, hlj, hlk, w264725⟩ := w763727 j k hjk
  set c : Fin 3 → B := fun i => algebraMap L B (eval x (pderiv i G))
  have hS : ∑ i, c i * d i ∈ I ^ 2 := by
    have hT := w822554 ψ' x G
    have h0 : aeval ψ' G = 0 := Subtype.ext (by rw [w107972, hG]; rfl)
    rw [h0, w860779, map_zero, sub_zero, zero_sub] at hT
    simpa using neg_mem hT
  have w077111 : ∀ i, i ≠ j → d i ∈ Ideal.span {d l} := fun i hi => by
    rcases w264725 i with h | h | h
    · exact absurd h hi
    · rw [h, hdk]; exact zero_mem _
    · rw [h]; exact Ideal.mem_span_singleton_self _
  have hsplit : ∑ i, c i * d i = c j * d j + ∑ i ∈ Finset.univ.erase j, c i * d i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have w220781 : ∑ i ∈ Finset.univ.erase j, c i * d i ∈ Ideal.span {d l} :=
    sum_mem fun i hi => Ideal.mul_mem_left _ _ (w077111 i (Finset.ne_of_mem_erase hi))
  have hcj : IsUnit (c j) := (isUnit_iff_ne_zero.2 hj).map (algebraMap L B)
  have hdj : d j ∈ Ideal.span {d l} ⊔ I ^ 2 := by
    obtain ⟨u, hu⟩ := hcj
    have : d j = (↑u⁻¹ : B) * (∑ i, c i * d i) - (↑u⁻¹ : B) * ∑ i ∈ Finset.univ.erase j, c i * d i := by
      rw [hsplit, ← hu, mul_add, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]
    exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hS))
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ w220781))
  have hle : m ≤ Ideal.span {d l} ⊔ m ^ 2 := by
    rw [w438260]
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    by_cases hi : i = j
    · rw [hi]; exact hdj
    · exact Ideal.mem_sup_left (w077111 i hi)
  set f := algebraMap B (Localization.AtPrime m)
  have hM : IsLocalRing.maximalIdeal (Localization.AtPrime m) ≤
      Ideal.span {f (d l)} ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime m) ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine (Ideal.map_mono hle).trans ?_
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  have : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have hM' : IsLocalRing.maximalIdeal (Localization.AtPrime m) ≤ Ideal.span {f (d l)} := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
    rwa [smul_eq_mul, ← pow_two]
  have hprinc : (IsLocalRing.maximalIdeal (Localization.AtPrime m)).IsPrincipal := by
    refine ⟨⟨f (d l), le_antisymm hM' ?_⟩⟩
    rw [Ideal.submodule_span_eq, Ideal.span_le, Set.singleton_subset_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hdm l)
  have w581550 : ¬ IsField (Localization.AtPrime m) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq]
    intro hbot
    obtain ⟨b, hb, w055743⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
    have : f b = 0 := by
      have : f b ∈ IsLocalRing.maximalIdeal (Localization.AtPrime m) := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hb
      rwa [hbot, Ideal.mem_bot] at this
    exact w055743 (IsLocalization.injective (Localization.AtPrime m) m.primeCompl_le_nonZeroDivisors
      (this.trans (map_zero f).symm))
  have w041412 := (IsDiscreteValuationRing.TFAE (Localization.AtPrime m) w581550).out 5 4
  exact (w041412.1 hprinc).1

end w439130.w705092.w151119.w683542
