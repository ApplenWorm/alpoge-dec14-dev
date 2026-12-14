import P.M53535

namespace w439130.w705092.Cone
open w351061 NumberField w439130.V w439130.V.w618655 w374723 w439130.w056610.w637777

theorem w329141 : w050779 := by
  intro present w683356 G G' hL w727006 values pair regular s n m X b E _ _ z w hs hm hz
  have hG := hL.1
  obtain ⟨r, x, T, h₀, hx, top, hT, w887369⟩ := present.v343273 X hs
  have h₁ : s ≤ G^[2] s := hG.w016201 2 s
  have h₂ : 2 * s + 2 ≤ G^[2] s := w693919 hG s
  have h₃ : G (G^[2] s) ≤ G' s := hL.le (hG.v073861 le_rfl) (by norm_num)
  obtain ⟨hP, hD⟩ := w523590.w593344 h₀ hx top hT (s := G^[2] s) ⟨w887369.1.trans h₂, fun b => w968506 h₂ (w887369.2 b)⟩
  have gen : w214750.w845992 (G (G^[2] s)) (x ∘ T) (⟨z.A, z.φ⟩ : v294081 X.K E) := fun f hf =>
    hz f (w968506 h₃ (hT ▸ hf))
  have val := (values (G^[2] s) n X E z (hs.2.1.trans h₁) fun f hf => hz f (w968506 h₃ hf)).2.1 b
  have inv : w854558 s X.τ b → w854558 (G^[2] s) (x ∘ T) b⁻¹ := fun hb => hT ▸ w968506
    (hG.up (i := 1) le_rfl (by norm_num)) (w727006.1 ⟨X.K, Fin n, X.τ, X.basis.1⟩ s b b hb hb).2.2.2.1
  have le : ∀ (O : ValuationSubring X.K) u, b ≠ 0 → X.Le O m b u → 1 ≤ O.valuation (b⁻¹ * w927390 X.D u ^ m) :=
    fun O u hb h => by
      rwa [← div_eq_inv_mul, map_div₀, map_pow, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb))]
  obtain ⟨norm, bound, -⟩ := w683356 E
  have mono : Real.log (w.bound (v038148 (G (G^[2] s)))) ≤ Real.log (w.bound (v038148 (G' s))) := by
    obtain ⟨c, hc⟩ : v038148 (G (G^[2] s)) ∣ v038148 (G' s) := PNat.dvd_iff.2 (Nat.factorial_dvd_factorial h₃)
    have a := (bound w (v038148 (G (G^[2] s))) c).1
    rw [hc, (bound w _ c).2.1]
    exact Real.log_le_log (zero_lt_one.trans_le a) (le_mul_of_one_le_right (zero_le_one.trans a) (bound w c c).1)
  refine ⟨fun ⟨hb, hsize, k, t, ht, hw, w463900⟩ => ?_, fun ⟨hb, hsize, k, t, ht, hw, hreg⟩ => ?_⟩ <;>
    obtain ⟨w573381, hinv⟩ := val hb (w968506 h₁ hsize)
  · obtain ⟨u, i, hu, w513829, h⟩ := pair _ (X.v399641 x h₀ hx top) T k 1 m t (fun _ => b⁻¹) hP hD (ht.1.trans h₁) (by omega)
      (hm.trans h₁) (fun j => hT ▸ w968506 h₁ (ht.2 j)) (fun _ => inv hsize) ⟨0, inv_ne_zero hb⟩
      (fun O hO w791811 => (w463900 O hO w791811).imp fun u hu => ⟨0, by rw [w523590.w281520]; exact le O u hb hu⟩)
      E ⟨z.A, z.φ⟩ w gen fun j => by simpa only [v812545, w684574, v994837] using (hw j).trans (bound w _ 1).1
    simp only [w523590.w281520, v812545, w684574, v994837, w822256] at w513829 h
    refine ⟨u, ⟨fun l => w968506 h₃ (hT ▸ hu l), w513829⟩, ?_⟩
    have hpos : 0 < w.norm (z.val b) := (norm w _ 0).2.2.1.lt_of_ne' (mt (norm w _ 0).2.2.2.1.1 w573381)
    rw [hinv, (norm w _ 0).2.1, mul_left_comm, ← div_eq_inv_mul, one_le_div hpos] at h
    have w713276 := (hpos.trans_le h).ne'
    have hl := Real.log_le_log hpos h
    rw [Real.log_mul (left_ne_zero_of_mul w713276) (right_ne_zero_of_mul w713276), Real.log_pow] at hl
    have hc : w.w625083 (z.val ∘ u) ≤ w.w370835 := by
      unfold w877358.w625083
      split_ifs
      exacts [le_rfl, (bound w 1 1).2.2.1]
    have := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    unfold w523590.v535315
    linarith
  · obtain ⟨u, hu, h⟩ := regular _ (X.v399641 x h₀ hx top) T m k t b⁻¹ ⟨hP, hD, ht.1.trans h₁, hm.trans h₁,
      fun j => hT ▸ w968506 h₁ (ht.2 j), inv hsize, inv_ne_zero hb, fun O hO w791811 => (hreg O hO w791811).imp
        fun u hu => ⟨hu.1, by rw [w523590.w281520]; exact le O u hb hu.2⟩⟩ E ⟨z.A, z.φ⟩ w gen
      fun j => by simpa only [v812545, v994837] using hw j
    refine ⟨u, ⟨fun l => w968506 h₃ (hT ▸ hu.1 l), w523590.w281520 h₀ hx top u ▸ hu.2⟩, ?_⟩
    have hτ : ∀ l, x (T l) = X.τ l := congrFun hT
    simp only [w523590.w281520, v812545, w684574, w279887, v994837, w822256, hτ] at h
    rw [hinv, (norm w _ 0).2.1, Real.log_inv, neg_neg, inv_inv] at h
    have hp : 0 ≤ X.w045661 z w m b := add_nonneg Real.posLog_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
    exact h.trans (add_le_add (add_le_add le_rfl mono)
      (div_le_div_of_nonneg_left hp (by positivity) (by exact_mod_cast Nat.succ_le_succ h₁)))

end w439130.w705092.Cone
