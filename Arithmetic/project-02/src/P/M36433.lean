import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w435317 : w671409 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 w387345 f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.w537204.w482450
  have w283160 := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨w979360, w400965, G2⟩, -⟩ := T.w906912 L Ω F t₀ hB X b S M hM
  have w586492 : ∀ γ, M.gen X γ ≠ 0 := fun γ h => w979360.ne γ (by simp [h])
  obtain ⟨w792351, -, w172155⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ w979360).1 j
  let p : S.w931005 → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.v129527 γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.v129527 γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, w573381, e⟩ := hf γ
    have := pow_ne_zero (k + j) (w586492 γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (w586492 γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.w224517 γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.v259673
    · have : ∀ w, w * M.gen X (S.w224517 γ) ^ (k + j) ∈ M.v129527 (S.w224517 γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.v129527 γ := fun w => by
        rw [(T.loc.w140320 L Ω F t₀ hB X b S M hM γ h).1, M.w873980, neg_pow, ← M.w696531 hC, ← M.w696531 hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.w104225.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using w979360.size i P P'
  obtain ⟨φ, hφ⟩ := T.w233169 L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} w792351
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(w172155 i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(w172155 i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.w883876 hC.w807625 i).nonempty
      obtain ⟨u, hu, v, w573381, e⟩ := w387345 ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨w747348, w583709, w462446⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.v129527 ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ w792351).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := w586492 ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (w462446 - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.w719955 (hM.w585049 hu.2.1 (hM.w719955 (mv _ _ a2) (mv _ _ w583709)))
        (hM.w585049 w573381.2.1 (hM.w719955 (mv _ _ a1) (mv _ _ w747348)))))
    (((hC.w907986 Ω F s s0).union w979360.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.w827493 x)
      have a2 := x.w058150 hC.w633397 (x.w058150 hC.w633397 a1 (x.w433400 hC (.inr h.2.ge) (k + j)))
        (x.w981085 hC s0 h.1)
      have := w586492 (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (w283160 _ _).mpr fun γ => ?_, s * φ, (w283160 _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.w696531 hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((w283160 _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.w696531 hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((w283160 _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end w439130.w893729.Loc
