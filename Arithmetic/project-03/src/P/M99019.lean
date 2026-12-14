module
public import P.M09743

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w398652

open NumberField IsDedekindDomain

public theorem w968185 : w622337 := by
  intro L _ _ w V hint hw c
  have hinv : ∀ d : 𝓞 L, d ∉ w.asIdeal → (algebraMap (𝓞 L) L d)⁻¹ ∈ V := by
    intro d hd
    by_contra w553822
    have w484462 : V.valuation (algebraMap (𝓞 L) L d) ≤ 1 := (V.valuation_le_one_iff _).mpr (hint d)
    have w225579 : V.valuation (algebraMap (𝓞 L) L d) < 1 := by
      refine lt_of_le_of_ne w484462 fun h => w553822 ?_
      rw [← V.valuation_le_one_iff, map_inv₀, h, inv_one]
    obtain ⟨t, r, hr, w592256⟩ := Ideal.IsMaximal.exists_inv w.isMaximal hd
    have hr' : algebraMap (𝓞 L) L r = 1 - algebraMap (𝓞 L) L t * algebraMap (𝓞 L) L d := by
      have h := congrArg (algebraMap (𝓞 L) L) w592256
      rw [map_add, map_mul, map_one] at h
      rw [← h]
      ring
    have htd : V.valuation (algebraMap (𝓞 L) L t * algebraMap (𝓞 L) L d) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hint t))) w225579
    have hr1 : V.valuation (algebraMap (𝓞 L) L r) = 1 := by
      rw [hr']
      exact Valuation.map_one_sub_of_lt _ htd
    have hr0 : algebraMap (𝓞 L) L r ≠ 0 := fun h => by
      rw [h, map_zero] at hr1
      exact zero_ne_one hr1
    refine hw r hr (algebraMap (𝓞 L) L r)⁻¹ ?_ (mul_inv_cancel₀ hr0)
    rw [← V.valuation_le_one_iff, map_inv₀, hr1, inv_one]
  have w579870 : ∀ d : w.asIdeal.primeCompl, algebraMap (𝓞 L) L (d : 𝓞 L) ≠ 0 := by
    intro d h
    apply d.2
    rw [(IsFractionRing.injective (𝓞 L) L) (h.trans (map_zero _).symm)]
    exact w.asIdeal.zero_mem
  have hle : ∀ x : L, w.valuation L x ≤ 1 → x ∈ V := by
    intro x hx
    obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
    have hx' : x = algebraMap (𝓞 L) L n * (algebraMap (𝓞 L) L (d : 𝓞 L))⁻¹ := by
      rw [← hnd, mul_inv_cancel_right₀ (w579870 d)]
    rw [hx']
    exact mul_mem (hint n) (hinv d d.2)
  refine ⟨fun hc => ?_, hle c⟩
  by_contra hgt
  push_neg at hgt
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hgt
  have w694817 : w.valuation L c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w c⁻¹ w694817.le
  have hn : n ∈ w.asIdeal := by
    have h : w.valuation L (algebraMap (𝓞 L) L n) < 1 := by
      rw [← hnd, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (w.valuation_le_one _)) w694817
    exact (w.valuation_lt_one_iff_mem (K := L) n).mp h
  refine hw n hn (c * (algebraMap (𝓞 L) L (d : 𝓞 L))⁻¹) (mul_mem hc (hinv d d.2)) ?_
  change algebraMap (𝓞 L) L n * _ = 1
  rw [← hnd, mul_mul_mul_comm, inv_mul_cancel₀ hc0, mul_inv_cancel₀ (w579870 d), one_mul]

end w439130.w611278.w681870.w398652
