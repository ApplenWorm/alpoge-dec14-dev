import P.M13770

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w455887 : w881934 := by
  intro G w833363 w364312 w814983 L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hC := G.w482450
  have hV := hM.tow398337
  let A := M.ring hC β
  have hx : M.par β ∈ A := (hM.par β).1
  have hy : M.par (S.w224517 β) ∈ A := (M.w696531 hC β).mpr (M.w873980 β ▸ (hM.par _).1)
  have w220534 : ∀ e, b.1 e ≤ 1 → algebraMap Ω F e ∈ A := fun e => M.w766522 hC hV β
  obtain ⟨w571671, val⟩ := w814983 L Ω F t hB X b S M hM β
  have le : ∀ x, M.Over x β → ∀ f ∈ A, b.1 (x.val f) ≤ 1 := fun x hx f hf => by
    simpa using b.1.map_add_le ((val f hf).2 x hx).le (b.v179990 (β.2.val (M.red β.1 f)))
  have step : ∀ x, M.Over x β → ∀ (N : ℕ), ∀ a ∈ A, ∃ e, b.1 e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, ∃ d, ∃ u ∈ A,
      b.1 d ≤ max (b.1 (x.val (M.par β))) (b.1 (x.val (M.par (S.w224517 β)))) ^ N ∧
      a = algebraMap Ω F e + M.par β * a' + M.par (S.w224517 β) * a'' + algebraMap Ω F d * u := by
    intro x h N a ha
    have w951490 := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hf.1 x h) (hg.1 x h)
    have va := fun f (hf : f ∈ A) g (hg : g ∈ A) =>
      x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hf.1 x h) (hg.1 x h)
    have w427383 := x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526
    induction N with
    | zero => exact ⟨0, by simp, 0, A.zero_mem, 0, A.zero_mem, 1, a, ha, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨e, he, a', h1, a'', h2, d, v, w573381, hd, rfl⟩ := ih
      have d1 := hd.trans (pow_le_one' (max_le (le x h _ hx) (le x h _ hy)) N)
      have c1 := w220534 _ (le x h v w573381)
      obtain ⟨n, r, c, c', u, hr, hc, hu, e1⟩ := w364312 L Ω F t hB X b S M hM β _ (A.sub_mem w573381 c1)
      obtain ⟨p, hp, q, hq, e2⟩ := w337933 hC hM β n hc A hx hy w220534
      rw [e2, ← Algebra.algebraMap_eq_smul_one] at e1
      have s1 := A.add_mem (A.mul_mem hx hp) (A.mul_mem hy hq)
      have w694113 := congrArg x.val e1
      rw [x.v701206 hC (w573381.1 x h) (c1.1 x h), w427383, sub_self, w951490 _ (A.add_mem (w220534 r hr) s1) _ hu.w228450,
        va _ (w220534 r hr) _ s1, va _ (A.mul_mem hx hp) _ (A.mul_mem hy hq), w951490 _ hx _ hp, w951490 _ hy _ hq, w427383,
        zero_eq_mul, add_eq_zero_iff_eq_neg] at w694113
      refine ⟨e + d * x.val v, b.1.map_add_le he (map_mul b.1 _ _ ▸ mul_le_one' d1 (le x h v w573381)), _,
        A.add_mem h1 (A.mul_mem (w220534 d d1) (A.mul_mem hp hu.w228450)), _,
        A.add_mem h2 (A.mul_mem (w220534 d d1) (A.mul_mem hq hu.w228450)), d * r, u, hu.w228450, ?_, ?_⟩
      · rw [map_mul, pow_succ, w694113.resolve_right fun h0 => by simpa [h0] using (hu.1 x h).2, Valuation.map_neg]
        exact mul_le_mul' hd (b.1.map_add_le
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h p hp)).trans (le_max_left _ _))
          (map_mul b.1 _ _ ▸ (mul_le_of_le_one_right' (le x h q hq)).trans (le_max_right _ _)))
      · rw [map_add, map_mul, map_mul]
        linear_combination algebraMap Ω F d * e1
  refine ⟨⟨A, rfl⟩, fun a ha => ?_⟩
  by_cases hβ : β ∈ S.v259673
  · obtain ⟨x, h⟩ := w571671
    obtain ⟨c, c0, -, hxy⟩ := (hM.par β).2.2 hβ
    have cp : 0 < b.1 c := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr c0)
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one cp (max_lt ((w833363 L Ω F t hB X b S M hM β).1 x h).1.1
      ((w833363 L Ω F t hB X b S M hM _).1 x (M.w506214.mpr h)).1.1)
    obtain ⟨e, he, a', h1, a'', h2, d, u, hu, hd, rfl⟩ := step x h N a ha
    refine ⟨e, he, a', h1, _, A.add_mem h2 (A.mul_mem hx (A.mul_mem (w220534 (d / c) ?_) hu)), ?_⟩
    · rw [map_div₀, div_le_one₀ cp]
      exact hd.trans hN.le
    · rw [← mul_div_cancel₀ d c0, map_mul, mul_div_cancel₀ d c0, ← hxy]
      ring
  · obtain ⟨x, ⟨h, h0⟩, -⟩ := (w833363 L Ω F t hB X b S M hM β).2.1 0 ⟨by simp, fun h => (hβ h).elim⟩
    obtain ⟨e, he, a', h1, a'', h2, d, u, -, hd, rfl⟩ := step x h 1 a ha
    rw [S.w104225.mp hβ, h0] at hd
    exact ⟨e, he, a', h1, a'', h2, by simp [show d = 0 by simpa using hd]⟩

end w439130.w902588.v349236
