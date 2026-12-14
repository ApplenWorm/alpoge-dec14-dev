import P.M82316

namespace w439130.w902588.w984841

open Polynomial
open scoped NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem w172793 (σ : F ≃ₐ[Ω] F) (n : ℕ) (x : F) : (σ.toLinearMap ^ n) x = (σ ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, AlgEquiv.mul_apply, AlgEquiv.toLinearMap_apply]

theorem w828036 (σ : F ≃ₐ[Ω] F) (s : Multiset Ω) :
    ∀ c : F, c ≠ 0 → aeval σ.toLinearMap ((s.map (X - C ·)).prod) c = 0 →
      ∃ ζ ∈ s, ∃ a : F, a ≠ 0 ∧ σ a = ζ • a := by
  induction s using Multiset.induction_on with
  | empty => intro c hc h; simp at h; exact absurd h hc
  | cons ζ s ih =>
    intro c hc h
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply] at h
    by_cases hd : aeval σ.toLinearMap ((s.map (X - C ·)).prod) c = 0
    · obtain ⟨ζ', hζ', a, ha, h'⟩ := ih c hc hd
      exact ⟨ζ', Multiset.mem_cons_of_mem hζ', a, ha, h'⟩
    · refine ⟨ζ, Multiset.mem_cons_self _ _, _, hd, ?_⟩
      rw [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, sub_eq_zero] at h
      rw [← AlgEquiv.toLinearMap_apply, h, Module.algebraMap_end_apply]

theorem w135136 [IsAlgClosed Ω] (σ : F ≃ₐ[Ω] F) (m : ℕ) (hm : 0 < m) (w751958 : σ ^ m = 1) (hσ : σ ≠ 1) :
    ∃ (ζ : Ω) (a : F), a ≠ 0 ∧ σ a = ζ • a ∧ (∑ i ∈ Finset.range m, ζ ^ i) = 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra h
    push_neg at h
    exact hσ (AlgEquiv.ext h)
  set T := σ.toLinearMap
  set Q : Polynomial Ω := ∑ i ∈ Finset.range m, X ^ i
  have w544475 : Q.Monic := monic_geom_sum_X hm.ne'
  have hQ : ((X : Polynomial Ω) - 1) * Q = X ^ m - 1 := mul_geom_sum X m
  have hc : aeval T ((X : Polynomial Ω) - 1) x ≠ 0 := by
    rw [map_sub, aeval_X, map_one, LinearMap.sub_apply, Module.End.one_apply, sub_ne_zero]
    exact hx
  have w894379 : aeval T Q (aeval T ((X : Polynomial Ω) - 1) x) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, hQ, map_sub, map_pow, aeval_X, map_one,
      LinearMap.sub_apply, w172793, w751958, Module.End.one_apply, AlgEquiv.one_apply, sub_self]
  rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic w544475] at w894379
  obtain ⟨ζ, hζ, a, ha, w634888⟩ := w828036 σ Q.roots _ hc w894379
  refine ⟨ζ, a, ha, w634888, ?_⟩
  have := (mem_roots w544475.ne_zero).mp hζ
  rw [IsRoot, eval_geom_sum] at this
  exact this

theorem w034557 {b : Valuation Ω ℝ≥0} (hb : w338792 L b) {ζ : Ω} {m : ℕ} (hm : 0 < m) (h : (∑ i ∈ Finset.range m, ζ ^ i) = 0) :
    b (ζ - 1) = 1 := by
  haveI := hb.char
  have w124710 : ζ ^ m = 1 := by
    have := mul_geom_sum ζ m
    rw [h, mul_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hζ : b ζ ≤ 1 := by
    rw [← pow_le_one_iff hm.ne', ← map_pow, w124710, map_one]
  have hle : b (ζ - 1) ≤ 1 := (b.map_sub _ _).trans (max_le hζ (by simp))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hi : ∀ i ∈ Finset.range m, b (ζ ^ i - 1) < 1 := by
    intro i _
    rw [← mul_geom_sum, map_mul]
    have hs : b (∑ k ∈ Finset.range i, ζ ^ k) ≤ 1 :=
      b.map_sum_le fun k _ => by rw [map_pow]; exact pow_le_one₀ (zero_le) hζ
    calc b (ζ - 1) * b (∑ k ∈ Finset.range i, ζ ^ k) ≤ b (ζ - 1) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  have hsum := b.map_sum_lt one_ne_zero hi
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_range, zero_sub, Valuation.map_neg,
    nsmul_eq_mul, mul_one, ← map_natCast (algebraMap L Ω), hb.const _ (Nat.cast_ne_zero.mpr hm.ne')] at hsum
  exact lt_irrefl _ hsum

theorem w631570 : w884441 := by
  intro hA L Ω F _ _ _ _ _ b hb ι _ v hinj w855606 σ hfin hσ i hj
  classical
  obtain ⟨j, hj⟩ := hj
  haveI := hb.closed
  have hvb : ∀ k c, v k (algebraMap Ω F c) = b c := fun k c => (w855606 k).1 c
  have hle : ∀ k (x y : F), v k (x - y) < 1 → v k y ≤ 1 → v k x ≤ 1 := fun k x y h hy => by
    have := (v k).map_add (x - y) y
    rw [sub_add_cancel] at this
    exact this.trans (max_le h.le hy)
  by_cases hji : j = i
  · subst hji
    obtain ⟨ζ, a0, ha0, w515779, w969259⟩ :=
      w135136 σ (orderOf σ) hfin.orderOf_pos (pow_orderOf_eq_one σ) hσ
    have hζ := w034557 hb hfin.orderOf_pos w969259
    obtain ⟨c0, hc0⟩ := (w855606 j).2 a0
    have w614570 : c0 ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hc0
      exact ha0 hc0
    set a1 := c0⁻¹ • a0
    have w350689 : v j a1 = 1 := by
      show v j (c0⁻¹ • a0) = 1
      rw [Algebra.smul_def, map_mul, hvb, hc0, map_inv₀, inv_mul_cancel₀ ((Valuation.ne_zero_iff b).mpr w614570)]
    have w613231 : σ a1 = ζ • a1 := by
      show σ (c0⁻¹ • a0) = ζ • (c0⁻¹ • a0)
      rw [map_smul, w515779, smul_comm]
    obtain ⟨f, hf⟩ := hA L Ω F b hb ι v hinj w855606 (fun k => if k = j then a1 else 0) 1 one_pos
    refine ⟨f, fun k => ?_, ?_⟩
    · by_cases hk : k = j
      · subst hk
        have := hf k
        rw [if_pos rfl] at this
        exact hle k f a1 this w350689.le
      · have := hf k
        rw [if_neg hk, sub_zero] at this
        exact this.le
    · have h1 := hf j
      rw [if_pos rfl] at h1
      have e : σ f - f = (σ (f - a1) - (f - a1)) + (ζ - 1) • a1 := by
        rw [map_sub, w613231, sub_smul, one_smul]
        abel
      have h2 : v j (σ (f - a1) - (f - a1)) < 1 := by
        refine lt_of_le_of_lt ((v j).map_sub _ _) (max_lt ?_ h1)
        rw [← hj]
        exact h1
      have h3 : v j ((ζ - 1) • a1) = 1 := by rw [Algebra.smul_def, map_mul, hvb, hζ, w350689, one_mul]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [h3]; exact h2), h3]
  · obtain ⟨f, hf⟩ := hA L Ω F b hb ι v hinj w855606 (fun k => if k = i then 1 else 0) 1 one_pos
    refine ⟨f, fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · subst hk
        have := hf k
        rw [if_pos rfl] at this
        exact hle k f 1 this (by simp)
      · have := hf k
        rw [if_neg hk, sub_zero] at this
        exact this.le
    · have h1 := hf i
      rw [if_pos rfl] at h1
      have hfi : v i f = 1 := by
        have := Valuation.map_eq_of_sub_lt (v i) (by rw [map_one]; exact h1)
        rw [this, map_one]
      have h2 := hf j
      rw [if_neg hji, sub_zero, hj] at h2
      rw [sub_eq_neg_add, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hfi]; exact h2),
        Valuation.map_neg, hfi]

end w439130.w902588.w984841
