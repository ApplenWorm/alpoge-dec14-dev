import P.M09847
import P.M02111

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

namespace w920036

theorem v812981 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → w687479)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w159407 {s : ℕ} (b u : Fin s → w687479) (c : w687479) (π : Fin s × Fin s) :
    v836415 b (fun i => c * u i) π = c * v836415 b u π := by
  unfold v836415; ring

theorem w706672 {K : Type} [Field K] [Algebra w687479 K] (X : Frame w687479 K) {s : ℕ} (b u : Fin s → w687479) (c : w687479)
    (η : K) : v908891 X b (fun i => c * u i) η = c * v908891 X b u η := by
  unfold v908891; rw [Finset.mul_sum]; congr 1; funext i; ring

theorem v859438 {s : ℕ} (v : AbsoluteValue w687479 ℝ) (b : Fin s → w687479) (hb : Function.Injective b) (w : Fin s → w687479)
    (p : w687479) (hr : ∀ i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
      v (p * (v836415 b w (i, j) - v836415 b w (i, l))) < 1) :
    ∀ i j l, v (b i - b j) = v (b i - b l) →
      v (v836415 b (fun t => p * w t) (i, j) - v836415 b (fun t => p * w t) (i, l)) < 1 := by
  intro i j l h
  rw [w159407, w159407, ← mul_sub]
  by_cases hj : j = i
  · have hl : l = i := by
      by_contra hl
      have h0 : v (b i - b l) = 0 := by rw [← h, hj, sub_self, map_zero]
      exact hl (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm
    rw [hj, hl, sub_self, mul_zero, map_zero]; exact one_pos
  · by_cases hl : l = i
    · have h0 : v (b i - b j) = 0 := by rw [h, hl, sub_self, map_zero]
      exact absurd (hb (sub_eq_zero.1 (v.eq_zero.1 h0))).symm hj
    · exact hr i j l hj hl h

end w920036

theorem w109432 : w920036 := by
  intro V hPL w586463 w686387 hCF F K _ _ _ _ _ _ n C P X s r N g ν n₀ n₁ b u w796314 G q v β l hP hM hn₀ hn₁ hA w573381 hq hlq w793207 hG
  have w624338 : ∀ x, v x = (β x : ℝ) := fun x => congrFun w573381 x
  have hna : IsNonarchimedean v := hA.1
  have w974735 : up q ≠ 0 := (_root_.map_ne_zero _).2 hq
  have w108663 : β (up q) < 1 := by
    have := (hA.v277543 q).2 hlq
    rw [w624338] at this; exact_mod_cast this
  have hp0 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (P.prime l).ne_zero
  have w452736 : P.π l ≠ 0 := fun h => by
    have := P.v585129 l; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hB : 0 < v (up (P.π l / P.p l)) := v.pos ((_root_.map_ne_zero _).2 (div_ne_zero w452736 hp0))
  have hvp : 0 < v (up ((P.p l : ℕ) : F)) := v.pos ((_root_.map_ne_zero _).2 hp0)
  have w686411 := hM.fin v hna (P.p l) (P.prime l) (hA.v830823 (P.lt l))
  have w969528 := (hPL v s r b u).2.2 hna (P.p l) (P.prime l).ne_zero w686411
  have hsub : ∀ φ ∈ v737671 v X n₀ n₁ G (up q) ν,
      φ ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ w648733 (v115716 β) X b 2 φ (b i) ρ}.Finite := by
    intro φ hφ
    exact w686387 K X s b hP.branch β g ν n₀ n₁ G (up q) hn₀ hn₁ w108663 hG φ (by rw [← w573381]; exact hφ)
  refine ⟨w974735, fun w hw => ?_, fun η' w018422 a => ?_⟩
  · rw [w573381]; exact hG.w305471 w hw
  · rw [Real.exp_log hB]
    have w527486 := (hsub _ w018422).1
    obtain ⟨m, c, q', hq', rfl⟩ := hCF F K n C X g ν n₀ n₁ G q v l hP.rat hA w793207 η' w018422
    obtain ⟨ξ, hξ⟩ := (V.w478790 w687479 K X s b hP.branch).1 (u a)
    rw [← hξ _ w527486, map_sum]
    refine w920036.v812981 v hna _ _ hB.le (fun i _ => ?_)
    obtain ⟨w043364, hgs⟩ := hsub _ (hq' i).1.1
    rw [map_smul, smul_eq_mul, map_mul, hξ _ w043364]
    obtain ⟨d, hd⟩ := w586463 F K n C X s N b (u a) hP (fun γ i j h => hM.w163620 γ i j h a) (q' i) w043364 (hq' i).1.2
    have hlt := V.w136120 w687479 K X s b hP.branch β (q' i) w043364 (fun t => ((P.p l : ℕ) : w687479) * u a t) hgs
      (fun π => by
        rw [w920036.w159407]
        have := w969528.2 a π
        rw [w624338] at this; exact_mod_cast this)
      (fun i' j l' h => by
        have := w920036.v859438 v b hP.points.inj (u a) _ (w686411.ratio a) i' j l'
          (by rw [w624338, w624338]; exact_mod_cast h)
        rw [w624338] at this; exact_mod_cast this)
    rw [w920036.w706672, ← hd] at hlt
    have hv' : v (((P.p l : ℕ) : w687479) * up d) < 1 := by rw [w624338]; exact_mod_cast hlt
    have e1 : ((P.p l : ℕ) : w687479) * up d = up (((P.p l : ℕ) : F) * d) := by
      unfold up; rw [map_mul, map_natCast]
    have w110546 : v (up d) ≤ v (up (P.π l / P.p l)) := by
      have e2 : v (up (P.π l / P.p l)) = v (up (P.π l)) / v (up ((P.p l : ℕ) : F)) := by
        unfold up; rw [map_div₀, map_div₀]
      rw [e2, le_div_iff₀ hvp, mul_comm]
      calc v (up ((P.p l : ℕ) : F)) * v (up d) = v (up (((P.p l : ℕ) : F) * d)) := by
            unfold up; rw [map_mul, map_mul]
        _ ≤ v (up (P.π l)) := (hA.v171196 _ _).2 (P.top l _ ((hA.v277543 _).1 (by rw [← e1]; exact hv')))
    rw [← hd]
    calc v (c i) * v (up d) ≤ 1 * v (up (P.π l / P.p l)) := mul_le_mul (hq' i).2 w110546 (v.nonneg _) zero_le_one
      _ = _ := one_mul _

end w439130.w893729.v010040
