module
public import P.M46962

public section

namespace w439130.w250134.w453766

open NumberField Module
open scoped nonZeroDivisors

namespace w613020

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]
  (N : w613020 K E) (w : InfinitePlace K)

private lemma v345639 : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma v575726 (s : E) : N.toFun w (-s) = N.toFun w s := by
  have h := N.smul w (-1) s
  rwa [neg_one_smul, ← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one, one_mul] at h

private lemma w873317 (s : E) : 0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, v345639, v575726] at h
  linarith

private lemma v563993 {s : E} (hs : s ≠ 0) : 0 < N.toFun w s := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K E, φ s ≠ 0 := by
    by_contra! h
    exact hs ((Module.forall_dual_apply_eq_zero_iff K s).1 h)
  obtain ⟨C, hC⟩ := N.bounded φ w
  refine (N.w873317 w s).lt_of_ne fun h => ?_
  have hle := hC s
  rw [← h, mul_zero] at hle
  exact (w.pos_iff.2 hφ).not_ge hle

end w613020

theorem w822940 : w090562 := by
  intro hR K _ _ E _ _ _ _ N M f lam I I₁ hf w605702 hI hI₁ hle w159613
  set D : ℝ := ((discr K).natAbs : ℝ) with hD
  have w285351 : |(discr K : ℝ)| = D := by rw [hD, Nat.cast_natAbs, Int.cast_abs]
  have hpos : ∀ w, 0 < N.toFun w f := fun w => N.v563993 w hf
  have hx : ∀ w, 1 ≤ lam / N.toFun w f := fun w => (one_le_div (hpos w)).2 (hle w)
  have w638233 : (I₁ : ℚ) ≠ 0 := left_ne_zero_of_mul_eq_one hI₁
  have w160761 : (1 : ℝ) ≤ I₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast w638233)
  have hnorm : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) = 1 / I₁ := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast hI₁
  have w728137 : ∏ w, (lam / N.toFun w f / 2) ^ w.mult =
      (∏ w, (lam / N.toFun w f) ^ w.mult) / 2 ^ finrank ℚ K := by
    simp_rw [div_pow (lam / _), Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]
  have w036682 : ∏ w, (lam / N.toFun w f) ^ w.mult ≤ 2 ^ finrank ℚ K * √D / I₁ := by
    by_contra! h
    obtain ⟨a, ha, ha0, hlt⟩ := hR K I (fun w => lam / N.toFun w f / 2)
      (fun w => by have := hx w; positivity) (by
        rw [w728137, hnorm, w285351, lt_div_iff₀ (by positivity)]
        exact lt_of_eq_of_lt (by ring) h)
    obtain ⟨w, hw⟩ := w159613 _ ((hI a).1 ha) (smul_ne_zero ha0 hf)
    rw [N.smul] at hw
    have h2 := (lt_div_iff₀ (hpos w)).1 ((lt_div_iff₀ two_pos).1 (hlt w))
    linarith
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Int.natAbs_pos.2 (discr_ne_zero K))
  have w977415 : 2 ^ finrank ℚ K * √D ≤ 2 ^ finrank ℚ K * D :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hD1)) (by positivity)
  have hsq : 2 ^ finrank ℚ K * √D / I₁ ≤ 2 ^ finrank ℚ K * D :=
    (div_le_self (by positivity) w160761).trans w977415
  constructor
  · have w313712 : 1 ≤ ∏ w, (lam / N.toFun w f) ^ w.mult :=
      Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hx w)
    have := w313712.trans w036682
    rw [le_div_iff₀ (by positivity), one_mul] at this
    exact this.trans w977415
  · intro w
    have w240005 : (lam / N.toFun w f) ^ w.mult ≤ ∏ v, (lam / N.toFun v f) ^ v.mult := by
      simpa using Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ {w})
        (fun v _ => by have := hx v; positivity) fun v _ _ => one_le_pow₀ (hx v)
    have := ((le_self_pow₀ (hx w) InfinitePlace.mult_ne_zero).trans w240005).trans
      (w036682.trans hsq)
    rwa [div_le_iff₀ (hpos w)] at this

end w439130.w250134.w453766
