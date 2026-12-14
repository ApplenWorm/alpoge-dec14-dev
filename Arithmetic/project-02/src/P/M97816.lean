import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w441695 : w115443 := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn h hh μ hμ
  have hC := T.w537204.w482450
  have w942729 := (hI L Ω F t₀ hB X b S M hM β).2.2.2.2.2.1
  by_cases w310890 : μ = 0
  · refine ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, ?_⟩
    simpa [w310890] using hμ
  obtain ⟨n, e, c, c', u, -, c1, hu, rfl⟩ := T.laurent L Ω F t₀ hB X b S M hM β h hh
  obtain ⟨d, d0, -, d2⟩ := (hM.par β).2.2 hn
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have w223984 : M.par (S.w224517 β) ∈ M.ring hC β := by
    have := (hM.par (S.w224517 β)).1
    rwa [M.w873980] at this
  have hG := ((T.loc.vertex L Ω F t₀ hB X b S M hM (S.w224517 β).1).1 _ w223984.2.2 fun l hl => by
    have := (hM.par (S.w224517 β)).2.1
    by_cases w702372 : l = 0
    · simp [hl, w702372, w877358.v511322] at this
    · simp [hl, hC.w041664 _ _ _ l w702372] at this).1
  have w037897 : M.par β = d • (M.par (S.w224517 β))⁻¹ := by
    rw [Algebra.smul_def, ← d2, mul_inv_cancel_right₀ hG.v915263]
  let f : ℤ →₀ Ω := .single 0 e + ∑ k ∈ Finset.range n, (.single (-(k + 1 : ℕ)) (c k * d ^ (k + 1)) +
    .single (k + 1 : ℕ) (c' k))
  have f1 := T.loc.gaussSum L Ω F t₀ hB X b _ _ hG f.support f
  have f2 : ∑ k ∈ f.support, f k • M.par (S.w224517 β) ^ k =
      e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.w224517 β) ^ (k + 1)) := by
    refine (Finsupp.linearCombination_apply Ω (v := fun k : ℤ => M.par (S.w224517 β) ^ k) f).symm.trans ?_
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single, zpow_zero, zpow_neg, zpow_natCast, w037897, smul_pow,
      mul_smul, inv_pow]
  rw [map_mul, hu.w218358, mul_one, ← f2, f1, Finset.sup_le_iff] at hμ
  have w207706 : ∀ k, b.1 (f k / μ) ≤ 1 := fun k => by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases h : k ∈ f.support
    · exact hμ k h
    · simp [Finsupp.notMem_support_iff.mp h]
  have w816711 : f 0 = e := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
  have w337210 : ∀ k ∈ Finset.range n, f (k + 1 : ℕ) = c' k := fun k hk => by
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply]
    rw [Finsupp.single_eq_of_ne (by omega), zero_add, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero],
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  refine ⟨((e / μ) • 1 + ∑ k ∈ Finset.range n, (c' k / μ) • M.par (S.w224517 β) ^ (k + 1)) * u,
    (M.ring hC β).mul_mem (add_mem (w942729 _ (w816711 ▸ w207706 0) _ (M.ring hC β).one_mem) (sum_mem fun k hk =>
      w942729 _ (w337210 k hk ▸ w207706 _) _ (pow_mem w223984 _))) hu.w228450, (∑ k ∈ Finset.range n, c k • M.par β ^ k) * u,
    (M.ring hC β).mul_mem (sum_mem fun k _ => w942729 _ (c1 k).1 _ (pow_mem x1 _)) hu.w228450, ?_⟩
  rw [← smul_mul_assoc, ← mul_assoc, ← add_mul, smul_add, Finset.smul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [smul_smul, mul_div_cancel₀ _ w310890, mul_smul_comm, ← pow_succ', add_comm]

end w439130.w893729.Loc
