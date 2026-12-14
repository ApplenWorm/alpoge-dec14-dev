import P.M97857
import P.M21553

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w601336 : w966277 := by
  intro hp w592866 N
  refine ⟨N * (1 + Real.log (2 * N + 2)), ?_, fun E _ _ _ T s b i j l ξ hs hl hb hξ hoff => ?_⟩
  · have : 0 ≤ Real.log (2 * N + 2) := Real.log_nonneg (by have := N.cast_nonneg (α := ℝ); linarith)
    positivity
  have : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨s0, s1, s2, w624511, w886459⟩ := w592866 E T
  have hc (m) : ξ - b m ≠ 0 := fun h => hoff ⟨m, (sub_eq_zero.mp h).symm⟩
  have hi (m) : w231743 E (ξ - b m) := by
    obtain ⟨x, hx⟩ := hb i
    obtain ⟨y, hy⟩ := hb j
    obtain ⟨z, hz⟩ := hb m
    exact ⟨x + l * (y - x) - z, by simp [hξ, ← hx, ← hy, ← hz]⟩
  have hi' (m) : w231743 E (ξ - b m)⁻¹ := by
    obtain ⟨x, hx⟩ := hi m
    exact ⟨x⁻¹, by simp [← hx]⟩
  have e (v : AbsoluteValue w687479 ℝ) : -Real.log (⨅ m, v (ξ - b m)) = Real.log (⨆ m, v (ξ - b m)⁻¹) := by
    obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := fun m => v (ξ - b m))
    rw [← hm, ← Real.log_inv]
    congr 1
    refine le_antisymm ((map_inv₀ v _).ge.trans (Finite.le_ciSup (fun m => v (ξ - b m)⁻¹) m)) (ciSup_le fun m' => ?_)
    rw [map_inv₀]
    exact inv_anti₀ (v.pos (hc m)) (hm.le.trans (Finite.ciInf_le _ m'))
  simp only [e]
  have w085608 : v869863 T fun v => Real.log (⨆ m, v (ξ - b m)⁻¹) :=
    ((hp.sum E T _ _ hi').1 fun h => inv_ne_zero (hc i) (congrFun h i)).1
  refine ⟨w085608, ?_⟩
  obtain ⟨a1, a2⟩ := (hp.sum E T _ b hb).2
  replace a1 : v869863 T fun v => Real.log (max 1 (⨆ i, v (b i))) := a1
  obtain ⟨c1, c2⟩ := w624511 (Fin s) _ fun m => (s2 _ (-1) (w886459 _ (hi m)).1).1
  obtain ⟨d1, d2⟩ := s2 _ s a1
  obtain ⟨e1, e2, -⟩ := s1 _ _ d1 c1
  have key (v : AbsoluteValue w687479 ℝ) (c : ℝ) (hc0 : 1 ≤ c) (h : ∀ m, v (ξ - b m) ≤ c * max 1 (⨆ m, v (b m))) :
      Real.log (⨆ m, v (ξ - b m)⁻¹) ≤
        s * Real.log (max 1 (⨆ m, v (b m))) + ∑ m, -1 * Real.log (v (ξ - b m)) + s * Real.log c := by
    have hB : 1 ≤ max 1 (⨆ m, v (b m)) := le_max_left _ _
    have h1 (m) : 0 ≤ Real.log (max 1 (⨆ m, v (b m))) + -1 * Real.log (v (ξ - b m)) + Real.log c := by
      have := Real.log_le_log (v.pos (hc m)) (h m)
      rw [Real.log_mul (by linarith) (by linarith)] at this
      linarith
    obtain ⟨m, hm⟩ := exists_eq_ciSup_of_finite (f := fun m => v (ξ - b m)⁻¹)
    have h2 := Finset.single_le_sum (fun m _ => h1 m) (Finset.mem_univ m)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [← hm, map_inv₀, Real.log_inv]
    linarith [Real.log_nonneg hB, Real.log_nonneg hc0]
  have hB (v : AbsoluteValue w687479 ℝ) (m) : v (b m) ≤ max 1 (⨆ m, v (b m)) :=
    (Finite.le_ciSup (fun m => v (b m)) m).trans (le_max_right _ _)
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have := (s1 _ _ w085608 e1).2.2 (s * Real.log (2 * N + 2)) (fun v => key _ _ (by linarith) fun m => ?_) fun v => by
    have := key (T.fin v) 1 le_rfl fun m => ?_
    · simpa using this
    · have w573381 := s0 v
      have sub (x y) : T.fin v (x - y) ≤ max (T.fin v x) (T.fin v y) := by
        simpa [sub_eq_add_neg] using w573381 x (-y)
      have h1 : T.fin v (l * (b j - b i)) ≤ max 1 (⨆ m, T.fin v (b m)) := by
        rw [map_mul]
        exact (mul_le_of_le_one_left ((T.fin v).nonneg _)
          (w573381.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp))).trans
          ((sub _ _).trans (max_le (hB _ _) (hB _ _)))
      rw [hξ, one_mul]
      exact (sub _ _).trans (max_le ((w573381 _ _).trans (max_le (hB _ _) h1)) (hB _ _))
  · rw [e2, d2, a2, c2, Finset.sum_eq_zero fun m _ => by rw [(s2 _ (-1) (w886459 _ (hi m)).1).2, (w886459 _ (hi m)).2, mul_zero]]
      at this
    refine this.trans ?_
    have h1 : (s : ℝ) ≤ N := by exact_mod_cast hs
    have h2 := w552000 hp b
    have h3 : 0 ≤ Real.log (2 * N + 2) := Real.log_nonneg (by linarith)
    have h4 : (s : ℝ) * (ht b + Real.log (2 * N + 2)) ≤ N * (1 + Real.log (2 * N + 2)) * (ht b + 1) := by
      rw [mul_assoc]
      exact mul_le_mul h1 (by nlinarith) (by linarith) hN
    have := mul_le_mul_of_nonneg_left h4 (finrank ℚ E).cast_nonneg
    linarith
  · set w := T.inf v
    have h1 : w (l : w687479) ≤ N := (w.apply_nat_le_self l).trans (by exact_mod_cast hl)
    have h2 : w (b j - b i) ≤ 2 * max 1 (⨆ m, w (b m)) := by linarith [w.sub_le_add (b j) (b i), hB w i, hB w j]
    have h3 := mul_le_mul h1 h2 (w.nonneg _) hN
    have h4 := w.sub_le_add (b i + l * (b j - b i)) (b m)
    have h5 := w.add_le (b i) (l * (b j - b i))
    rw [map_mul] at h5
    rw [hξ]
    linarith [hB w i, hB w m]

end w439130.w893729.v999155
