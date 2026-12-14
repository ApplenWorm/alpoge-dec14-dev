import P.M20203
import P.M49711
import P.M32220

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w328480 {F : Type} [AddCommGroup F] (g : ℤ → F) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-n : ℤ) n, g j = g 0 + ∑ k ∈ Finset.range n, (g (k + 1) + g (-(k + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints, ih, Finset.sum_range_succ]
    abel

open Polynomial in
theorem w100057 : w720744 := by
  intro G w707638 w048310 w833363 hF L Ω F _ _ _ _ _ _ t hB Y b S M hM β a ha
  have hC := G.w482450
  have hV := hM.tow398337
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, 0, 0, 0, 1, by simp, by simp, w289150.w790408 hC hV β, by simp⟩
  have ga : ∀ γ, w549286 b.1 (M.v γ.1) (M.par γ) := fun γ =>
    ((w048310 L Ω F t hB Y b).2 S _ hV γ.1).2.2 _ (hM.par γ).1.2.1 fun l h => by
      have h1 := (hM.par γ).2.1
      rcases eq_or_ne l 0 with rfl | hl
      · rw [h, map_zero, w877358.v511322] at h1
        exact zero_ne_one h1
      · rw [h, hC.w041664 _ _ _ l hl] at h1
        exact zero_ne_one h1
  have x0 := (ga β).v915263
  obtain ⟨e, k, m, u, he, w450000, hm, hu, w986238, ho⟩ := hF L Ω F t hB Y b S M hM β a a0
  obtain ⟨p, hp⟩ : ∃ p : Polynomial Ω,
      m.prod (fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = aeval (M.par β) p := by
    refine ⟨∏ ξ ∈ m.support, (X - C ξ) ^ (m ξ).toNat, ?_⟩
    rw [map_prod]
    refine Finset.prod_congr rfl fun ξ hξ => ?_
    obtain ⟨y, ⟨hy, rfl⟩, -⟩ := (w833363 L Ω F t hB Y b S M hM β).2.1 ξ (hm ξ hξ)
    rw [map_pow, map_sub, aeval_X, aeval_C, ← zpow_natCast,
      Int.toNat_of_nonneg (ho y hy ▸ (ha.1 y hy).resolve_left a0)]
  let c : ℤ → Ω := fun j => if k ≤ j then e * p.coeff (j - k).toNat else 0
  let n := k.natAbs + p.natDegree
  have z : ∀ j, k + p.natDegree < j → c j = 0 := fun j hj => by
    simp only [c, coeff_eq_zero_of_natDegree_lt (show p.natDegree < (j - k).toNat by omega), mul_zero, ite_self]
  have e1 : a = (∑ j ∈ Finset.Icc (-n : ℤ) n, c j • M.par β ^ j) * u := by
    rw [w986238, hp, ← smul_mul_assoc, aeval_eq_sum_range, Finset.mul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_of_injOn (fun i : ℕ => k + i) (fun i _ j _ h => by simpa using h) (fun i hi => ?_)
      (fun j _ h => ?_) fun i _ => ?_
    · have := Finset.mem_range.mp hi
      exact Finset.mem_Icc.mpr (by simp only [n]; omega)
    · rw [show c j = 0 from ?_, zero_smul]
      by_cases h1 : k ≤ j
      · exact z j (not_le.mp fun h2 => h ⟨(j - k).toNat, Finset.mem_range.mpr (by omega), by simp only; omega⟩)
      · exact if_neg h1
    · simp [c, zpow_add₀ x0, smul_smul]
  have w236842 : ∀ (w : Valuation F ℝ≥0) (y : F) (d : ℤ → Ω), w549286 b.1 w y → w a ≤ 1 → w u = 1 →
      (∀ j, d j • y ^ j = c j • M.par β ^ j) → ∀ j, b.1 (d j) ≤ 1 := by
    intro w y d hy h1 h2 h3 j
    by_cases hj : j ∈ Finset.Icc (-n : ℤ) n
    · rw [e1, map_mul, h2, mul_one, ← Finset.sum_congr rfl fun j _ => h3 j, w707638 L Ω F t hB Y b w y hy] at h1
      exact (Finset.le_sup (f := fun j => b.1 (d j)) hj).trans h1
    · have h4 := h3 j
      rw [Finset.mem_Icc] at hj
      rw [show c j = 0 from if h : k ≤ j then z j (by omega) else if_neg h, zero_smul] at h4
      simp [(smul_eq_zero.mp h4).resolve_right (zpow_ne_zero _ hy.v915263)]
  have w747348 := w236842 _ _ c (ga β) ha.2.1 (hu.2 β (.inl rfl)).1 fun _ => rfl
  obtain ⟨d, d1, d2⟩ : ∃ d : ℕ → Ω, (∀ i, b.1 (d i) ≤ 1) ∧
      ∀ i : ℕ, c (-(i + 1)) • M.par β ^ (-(i + 1) : ℤ) = d i • M.par (S.w224517 β) ^ (i + 1) := by
    by_cases hβ : β ∈ S.v259673
    · obtain ⟨r, -, -, hxy⟩ := (hM.par β).2.2 hβ
      have h : ∀ j, (c j * r ^ j) • (M.par (S.w224517 β))⁻¹ ^ j = c j • M.par β ^ j := fun j => by
        rw [mul_smul, Algebra.smul_def (r ^ j), map_zpow₀, ← mul_zpow, ← hxy, mul_inv_cancel_right₀ (ga _).v915263]
      refine ⟨fun i => _, fun i => w236842 _ _ _ (ga _).v308409 ha.2.2 hu.w218358 h (-(i + 1)), fun i => ?_⟩
      rw [← h, inv_zpow', neg_neg, ← Nat.cast_succ, zpow_natCast]
      rfl
    · refine ⟨0, by simp, fun i => ?_⟩
      rw [show c (-(i + 1)) = 0 from if_neg (by have := w450000 hβ; omega)]
      simp
  refine ⟨n, c 0, fun i => c (i + 1), d, u, w747348 0, fun i => ⟨w747348 _, d1 i⟩, hu, ?_⟩
  rw [e1, w328480, zpow_zero]
  simp only [d2]
  simp only [← Nat.cast_succ, zpow_natCast]

end w439130.w902588.v349236
