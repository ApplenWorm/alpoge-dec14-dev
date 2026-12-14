import Mathlib
import P.M33870
import P.M20871
import P.M96595
import P.M51919
import P.M63431
import P.M54757
import P.M58947
import P.M93762
import P.M93354
import P.M55820
import P.M25860

namespace v648205.w538264.w107924

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem w512313 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (w005232 : w507089.w836705.w853607 K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * w507089.w836705.v490912 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    w507089.w836705.w066961 K S ⊓ (w223195 K n ⊔ w728110 K S k) ≤ w223195 K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have w143865 : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := w595574 w143865 hζ {u}
  have hL' : w777038 K n L {u} := by simpa using hL
  have hcyc := w454474 w143865 hζ hL'
  have hloc : ∀ p ∈ S, u ∈ w223195 K n ⊔ w507089.w836705.w186004 K p k := by
    intro p hp
    have hle : w728110 K S k ≤ w507089.w836705.w186004 K p k := by
      unfold w728110
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have w092302 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ w507089.w988379 K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (w875656 w143865 hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine w284870 w143865 hζ hL' p hp hnp ?_
      intro v w573381
      rw [Set.mem_singleton_iff] at w573381
      subst w573381
      unfold w507089.w836705.w066961 at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have w613992 : ∀ p ∈ S, w507089.v254319 K L p = 1 := fun p hp =>
    (w875656 w143865 hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    v779947 hcyc (w812139 hn hζ) w092302 S hS w005232 w613992
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have w972246 : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 w972246
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end v648205.w538264.w107924
