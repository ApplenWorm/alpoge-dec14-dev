module

public import P.M09912
public import P.M76774

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

noncomputable def w300364 (T v : ℝ) : ℝ :=
  w507377 T v * rexp (-v)

noncomputable def w511291 (S : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ S, Real.log p * max (v - Real.log p) 0

theorem w384235 (f : ℝ → ℝ) (a : ℝ) :
    ∫ u in Ioi (0 : ℝ), f u = ∫ v in Ioi a, f (v - a) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (-a)) f (Ioi 0)
  have hs : (fun x => x + -a) ⁻¹' Ioi (0 : ℝ) = Ioi a := by
    ext x
    simp [← sub_eq_add_neg]
  rw [hs] at h
  rw [← h]
  simp [sub_eq_add_neg]

theorem w551212 {x p L : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hL : L ≤ Real.log x) :
    w873176 (x / p) / x =
      ∫ v in Ioi L, max (v - Real.log p) 0 * w300364 (Real.log x) v := by
  have hxp : x / p = rexp (-(Real.log p - Real.log x)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hp]
  rw [hxp, w959311,
    w384235 _ (Real.log x)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi hL) (fun v w573381 => by
      have hv' : v ≤ Real.log x := not_lt.1 w573381.2
      simp [w300364, w441350 hv'])]
  rw [div_eq_iff hx.ne', ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  have h1 : w507377 0 (v - Real.log x) = w507377 (Real.log x) v := by
    simp only [w507377]
    ring_nf
  have h2 : rexp (-(v - Real.log x)) = rexp (-v) * x := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hx, div_eq_mul_inv, ← Real.exp_neg]
    ring
  simp only [w300364]
  rw [h1, h2]
  ring_nf

theorem w932053 (T v : ℝ) : 0 ≤ w300364 T v ∧ w300364 T v ≤ 4 * rexp (-v) := by
  obtain ⟨h0, h4⟩ := w372173 T v
  have he := Real.exp_pos (-v)
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h4 he.le⟩

theorem w955394 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ w300364 t v - w300364 t' v ∧
      w300364 t v - w300364 t' v ≤ 12 * rexp (t' - v) * rexp (-v) := by
  obtain ⟨h0, h1⟩ := w058501 h v
  have he := Real.exp_pos (-v)
  simp only [w300364, ← sub_mul]
  exact ⟨mul_nonneg h0 he.le, mul_le_mul_of_nonneg_right h1 he.le⟩

theorem w304378 (a T : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    IntegrableOn (fun v => max (v - a) 0 * w300364 T v) (Ioi L) := by
  have hc := w558264 T
  have hcont : Continuous fun v => max (v - a) 0 * w300364 T v := by
    unfold w300364
    fun_prop
  refine IntegrableOn.mono_set ?_ (Set.Ioi_subset_Ioi hL)
  refine (((w379520 one_pos).const_mul 4).add
    ((w827758 one_pos).const_mul (4 * |a|))).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨h0, h4⟩ := w932053 T u
  have hu' : (0 : ℝ) < u := hu
  have hm : max (u - a) 0 ≤ u + |a| := max_le (by linarith [neg_abs_le a])
    (by linarith [abs_nonneg a])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) h0)]
  simp only [Pi.add_apply, one_mul]
  calc max (u - a) 0 * w300364 T u ≤ (u + |a|) * (4 * rexp (-u)) :=
        mul_le_mul hm h4 h0 (by linarith [abs_nonneg a])
    _ = 4 * (u * rexp (-u)) + 4 * |a| * rexp (-u) := by ring

theorem w723619 {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) {x x' : ℝ}
    (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∑ p ∈ S, Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') =
      ∫ v in Ioi (Real.log x),
        (w300364 (Real.log x) v - w300364 (Real.log x') v) * w511291 S v := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have w257914 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have w220495 : ∀ p ∈ S, Real.log p *
      (w873176 (x / p) / x - w873176 (x' / p) / x') =
      ∫ v in Ioi (Real.log x), Real.log p * (max (v - Real.log p) 0 * w300364 (Real.log x) v -
        max (v - Real.log p) 0 * w300364 (Real.log x') v) := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
    rw [w551212 hx0 hp0 le_rfl,
      w551212 (hx0.trans_le hxx) hp0 w257914, ← integral_sub
        (w304378 _ _ hL) (w304378 _ _ hL),
      ← integral_const_mul]
  rw [Finset.sum_congr rfl w220495, ← integral_finsetSum]
  · refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [w511291, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  · intro p _
    exact ((w304378 _ _ hL).sub
      (w304378 _ _ hL)).const_mul _

theorem w033480 {x x' p : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x')
    (hp : 0 < p) :
    0 ≤ w873176 (x / p) / x - w873176 (x' / p) / x' := by
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have w257914 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  rw [w551212 hx0 hp le_rfl,
    w551212 (hx0.trans_le hxx) hp w257914, ← integral_sub
      (w304378 _ _ hL) (w304378 _ _ hL)]
  refine setIntegral_nonneg measurableSet_Ioi fun v _ => ?_
  rw [← mul_sub]
  exact mul_nonneg (le_max_right _ _) (w955394 w257914 v).1

end w883580
