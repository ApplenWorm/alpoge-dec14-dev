import P.M82316
import P.M33241
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w629539 : w208830 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, w780697⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.v121985 u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.w224517 β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.v121985 (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.w107207 hC.w633397 hC.w041664 c0, ht.1 x hx]
    have h2 : V.v (S.w224517 β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.w926864 hC.w633397 h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have w684590 : ∀ a ∈ V.Loc β C, V.v (S.w224517 β).1 a < 1 → V.w929671 β a := fun a ha h =>
    (w454966 hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [w605361 hb g g' ha]; exact ((w454966 hC).1 (w084238 hV h)).2.2⟩
  have w575353 := (hV.w978195 u1.le).1 u1
  have he := (β.2.w428718 w575353).1 (w684590 u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, w780697.le⟩ w780697).2
  have p2 : 0 < V.v (S.w224517 β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, w681963⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have w425014 : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, w877358.v511322] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.w224517 β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (w684590 (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.w902229 hp u1, hV.w297342 ha.2.1, β.2.w428718 (div_ne_zero (pow_ne_zero _ w425014) w575353),
      β.2.w620740 hC.w633397 (pow_ne_zero _ w425014) w575353, β.2.v182947 hC.w633397 w425014, h1, w681963] at h3
    omega
  · simpa [div_eq_mul_inv] using x.w058150 hC.w633397 (x.w433400 hC (ha.1 x hx) e) (x.w981085 hC u0 (hu x hx))

end w439130.w902588.w984841
