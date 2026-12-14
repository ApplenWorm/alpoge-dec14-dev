import Mathlib
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Set Complex ComplexConjugate

namespace w933254

theorem w541459 {r : ℝ} (hr : 0 ≤ r) : ((Finset.Icc ⌊-r⌋ ⌊r⌋).card : ℝ) ≤ 2 * r + 2 := by
  have h := Int.card_Icc_of_le ⌊-r⌋ ⌊r⌋ ((Int.floor_mono (by linarith)).trans (by omega))
  have h1 : ((Finset.Icc ⌊-r⌋ ⌊r⌋).card : ℝ) = ⌊r⌋ + 1 - ⌊-r⌋ := by exact_mod_cast h
  linarith [Int.floor_le r, Int.sub_one_lt_floor (-r)]

theorem w172353 {r x : ℝ} (h : |x| ≤ r) : ⌊x⌋ ∈ Finset.Icc ⌊-r⌋ ⌊r⌋ :=
  Finset.mem_Icc.2 ⟨Int.floor_mono (abs_le.1 h).1, Int.floor_mono (abs_le.1 h).2⟩

theorem v481252 {f f' : ℝ → ℂ} {B B' : ℝ → ℝ} {s t : ℝ} (h : s ≤ t)
    (H : ∀ x ∈ Icc s t, HasDerivAt f (f' x) x ∧ HasDerivAt B (B' x) x ∧ ‖f' x‖ ≤ B' x) :
    ‖f t - f s‖ ≤ B t - B s :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x => f x - f s) (B := fun x => B x - B s)
    (fun x hx => ((H x hx).1.sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((H x (Ico_subset_Icc_self hx)).1.sub_const _).hasDerivWithinAt) (by simp)
    (fun x hx => ((H x hx).2.1.sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((H x (Ico_subset_Icc_self hx)).2.1.sub_const _).hasDerivWithinAt)
    (fun x hx => (H x (Ico_subset_Icc_self hx)).2.2) ⟨h, le_rfl⟩

theorem w225675 {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z / conj z - w / conj w‖ * ‖z / w‖ = 2 * |(z / w).im| := by
  have h1 : conj z ≠ 0 := by simpa using hz
  have h2 : conj w ≠ 0 := by simpa using hw
  rw [← norm_conj (z / w), ← norm_mul, show (z / conj z - w / conj w) * conj (z / w) =
    (z / w - conj (z / w)) * (w / conj w) by rw [map_div₀]; field_simp, sub_conj]
  simp [hw]

theorem v709014 {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {x y : ℝ} (h : |x - y| ≤ 1) (h1 : (z * exp (-x * I)).im = 0)
    (h2 : (w * exp (-y * I)).im = 0) : |x - y| ≤ ‖z / conj z - w / conj w‖ := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, z / w = p * exp (↑(x - y) * I) := ⟨(z * exp (-x * I)).re / (w * exp (-y * I)).re, by
    rw [ofReal_div, conj_eq_iff_re.1 (conj_eq_iff_im.2 h1), conj_eq_iff_re.1 (conj_eq_iff_im.2 h2),
      mul_div_mul_comm, ← exp_sub, mul_assoc, ← exp_add]
    push_cast
    rw [show -(x : ℂ) * I - -y * I + (x - y) * I = 0 by ring, exp_zero, mul_one]⟩
  have h3 := w225675 hz hw
  have h4 := norm_pos_iff.2 (div_ne_zero hz hw)
  rw [hp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs] at h3 h4
  rw [im_ofReal_mul, exp_ofReal_mul_I_im, abs_mul, mul_left_comm, mul_comm, mul_right_inj' h4.ne'] at h3
  have h5 := Real.mul_abs_le_abs_sin (h.trans (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi / 2))
  have w911673 : 1 / 2 ≤ 2 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
  linarith [mul_le_mul_of_nonneg_right w911673 (abs_nonneg (x - y))]

theorem v655071 {G : ℕ} {E : Fin G → Finset ℝ} {J : Set ℝ} (w513829 : J.OrdConnected) {Ψ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hm : MonotoneOn Ψ J) (hb : ∀ t ∈ J, |Ψ t| ≤ r) (hE : ∀ g, ∀ t ∈ E g, t ∈ J) {Q : Fin G → ℝ → Prop}
    (h1 : ∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → Ψ t + 1 ≤ Ψ t' ∧ ∃ s ∈ Ioo t t', Q g s)
    (h2 : ∀ g g', ∀ s ∈ J, ∀ s' ∈ J, Q g s → Q g' s' → |Ψ s - Ψ s'| < 1 → g = g') :
    ∑ g, ((E g).card : ℝ) ≤ G + 2 * (2 * r + 2) := by
  classical
  choose! s s1 s2 w624511 w886459 using fun (x : Σ _ : Fin G, ℝ) (h : x.2 ∈ E x.1 ∧ ∃ t ∈ E x.1, x.2 < t) =>
    show ∃ s ∈ J, x.2 < s ∧ Q x.1 s ∧ ∀ t ∈ E x.1, x.2 < t → s < t by
      obtain ⟨t, h3, h4⟩ := Finset.exists_min_image ((E x.1).filter (x.2 < ·)) id (Finset.filter_nonempty_iff.2 h.2)
      rw [Finset.mem_filter] at h3
      obtain ⟨s, h5, w911673⟩ := (h1 _ _ h.1 t h3.1 h3.2).2
      exact ⟨s, w513829.out (hE _ _ h.1) (hE _ _ h3.1) (Ioo_subset_Icc_self h5), h5.1, w911673,
        fun u hu hu' => h5.2.trans_le (h4 u (Finset.mem_filter.2 ⟨hu, hu'⟩))⟩
  have h3 := Finset.card_le_card_of_injOn (s := (Finset.univ.sigma E).filter fun x => ∃ t ∈ E x.1, x.2 < t)
    (t := Finset.Icc ⌊-r⌋ ⌊r⌋ ×ˢ Finset.univ) (fun x => (⌊Ψ (s x)⌋, ⌊Ψ x.2⌋ = ⌊Ψ (s x)⌋))
    (fun x hx => Finset.mem_product.2 ⟨w172353 (hb _ (s1 x (by simpa using hx))), Finset.mem_univ _⟩) (by
      rintro ⟨g, t⟩ hx ⟨g', t'⟩ hx' e
      replace hx : t ∈ E g ∧ ∃ u ∈ E g, t < u := by simpa using hx
      replace hx' : t' ∈ E g' ∧ ∃ u ∈ E g', t' < u := by simpa using hx'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl := h2 g g' _ (s1 ⟨g, t⟩ hx) _ (s1 ⟨g', t'⟩ hx') (w624511 ⟨g, t⟩ hx) (w624511 ⟨g', t'⟩ hx')
        (Int.abs_sub_lt_one_of_floor_eq_floor e1)
      clear e
      wlog h : t ≤ t' generalizing t t'
      · exact (this t' t hx' hx e1.symm e2.symm (le_of_not_ge h)).symm
      refine congrArg _ (h.eq_of_not_lt fun h4 => ?_)
      have h5 := le_antisymm (Int.floor_mono (hm (hE _ _ hx'.1) (s1 ⟨g, t'⟩ hx') (s2 ⟨g, t'⟩ hx').le))
        (e1.ge.trans (Int.floor_mono (hm (s1 ⟨g, t⟩ hx) (hE _ _ hx'.1) (w886459 ⟨g, t⟩ hx t' hx'.1 h4).le)))
      linarith [(abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor
        (((e2.mpr h5).trans e1).trans h5.symm))).1, (h1 g t hx.1 t' hx'.1 h4).1])
  have h4 := Finset.card_le_card_of_injOn (s := (Finset.univ.sigma E).filter fun x => ¬ ∃ t ∈ E x.1, x.2 < t)
    (t := Finset.univ) Sigma.fst (fun _ _ => Finset.mem_univ _) (by
      rintro ⟨g, t⟩ hx ⟨g', t'⟩ hx' (rfl : g = g')
      simp at hx hx'
      rw [le_antisymm (hx'.2 _ hx.1) (hx.2 _ hx'.1)])
  have h5 := Finset.card_filter_add_card_filter_not (s := Finset.univ.sigma E) fun x => ∃ t ∈ E x.1, x.2 < t
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prop] at h3
  rw [Finset.card_fin] at h4
  rw [Finset.card_sigma] at h5
  have w911673 : ∑ g, ((E g).card : ℝ) ≤ G + 2 * (Finset.Icc ⌊-r⌋ ⌊r⌋).card := by
    norm_cast
    omega
  linarith [w541459 hr]

end w933254

open w933254

theorem w190262 : w933254 := by
  classical
  intro a b V B ε G κ κ' w976281 Φ Φ' E hε hV hB H hE hS
  have hν : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, s ≤ t →
      ‖κ' t / conj (κ' t) - κ' s / conj (κ' s)‖ ≤ 2 * Φ t - 2 * Φ s := fun s hs t ht h =>
    v481252 (f := fun t => κ' t / conj (κ' t)) h fun x hx => by
      obtain ⟨-, h1, h2, h3, h4, -⟩ := H x (ordConnected_Ioo.out hs ht hx)
      have h5 : conj (κ' x) ≠ 0 := by simpa using h2
      refine ⟨(h1.fun_div h1.star h5).congr_deriv (g' := (w976281 x / κ' x - conj (w976281 x / κ' x)) *
        (κ' x / conj (κ' x))) (by simp only [map_div₀, star_def]; field_simp), h3.const_mul 2, ?_⟩
      rw [sub_conj]
      simpa [h2] using h4
  have hΦ : MonotoneOn Φ (Ioo a b) := fun s hs t ht h => by linarith [(norm_nonneg _).trans (hν s hs t ht h)]
  have hν' : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖κ' t / conj (κ' t) - κ' s / conj (κ' s)‖ ≤ 2 * |Φ t - Φ s| :=
    fun s hs t ht => (le_total s t).elim (fun h => by linarith [hν s hs t ht h, le_abs_self (Φ t - Φ s)])
      fun h => by rw [norm_sub_rev]; linarith [hν t ht s hs h, neg_abs_le (Φ t - Φ s)]
  have hG : (0 : ℝ) ≤ G := G.cast_nonneg
  have w329860 : 0 ≤ B / ε := by positivity
  have key : ∀ k : ℤ, ∑ g, (((E g).filter fun t => ⌊4 * Φ t⌋ = k).card : ℝ) ≤
      G + 2 * (2 * (G / 2 + 2 * (B / ε)) + 2) := fun k => by
    obtain ⟨J, w513829⟩ : ∃ J : Set ℝ, ∀ t, t ∈ J ↔ t ∈ Ioo a b ∧ ⌊4 * Φ t⌋ = k := ⟨_, fun _ => Iff.rfl⟩
    have h0 : ∀ g, ∀ t ∈ (E g).filter fun t => ⌊4 * Φ t⌋ = k, t ∈ J := fun g t ht =>
      (w513829 t).2 ((Finset.mem_filter.1 ht).imp_left fun h => (hE g t h).1)
    rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, h1⟩
    · simp only [Finset.eq_empty_of_forall_notMem (h0 _), Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
      positivity
    have h2 : ∀ {t}, t ∈ J → t ∈ Ioo a b := fun h => ((w513829 _).1 h).1
    have h3 : J.OrdConnected := ⟨fun s hs t ht x hx => by
      have h := ordConnected_Ioo.out (h2 hs) (h2 ht) hx
      exact (w513829 x).2 ⟨h, le_antisymm ((Int.floor_mono (by linarith [hΦ h (h2 ht) hx.2])).trans ((w513829 t).1 ht).2.le)
        (((w513829 s).1 hs).2.ge.trans (Int.floor_mono (by linarith [hΦ (h2 hs) h hx.1])))⟩⟩
    have h4 : ∀ t ∈ J, |Φ t - Φ t₀| ≤ 1 / 4 := fun t ht => by
      have := abs_lt.1 (Int.abs_sub_lt_one_of_floor_eq_floor (((w513829 t).1 ht).2.trans ((w513829 _).1 h1).2.symm))
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    have n0 := (H _ (h2 h1)).2.2.1
    have h5 : ∀ t ∈ J, ‖κ' t / κ' t₀‖ ≤ 2 * |(κ' t / κ' t₀).re| := fun t ht => by
      linarith [w225675 (H _ (h2 ht)).2.2.1 n0, norm_le_abs_re_add_abs_im (κ' t / κ' t₀), norm_nonneg (κ' t / κ' t₀),
        mul_le_mul_of_nonneg_right ((hν' _ (h2 h1) _ (h2 ht)).trans (by linarith [h4 t ht] : _ ≤ (1 / 2 : ℝ)))
          (norm_nonneg (κ' t / κ' t₀))]
    have w911673 : ∀ t ∈ J, 0 < (κ' t / κ' t₀).re := fun t ht => h3.isPreconnected.lt_of_ne
      (f := fun t => (κ' t / κ' t₀).re) (fun x hx => (continuous_re.continuousAt.comp
        ((H x (h2 hx)).2.1.continuousAt.div_const _)).continuousWithinAt)
      (fun x hx h => div_ne_zero (H _ (h2 hx)).2.2.1 n0 (norm_le_zero_iff.1
        ((h5 x hx).trans_eq (by rw [h, abs_zero, mul_zero])))) ⟨t₀, h1, by simp [n0]⟩ ht
    obtain ⟨l, l1, w079641⟩ : ∃ l : ℝ → ℝ, (∀ t ∈ J, |l t| ≤ 2 * (B / ε)) ∧
        ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ‖κ t - κ s‖ / ε ≤ l t - l s :=
      ⟨fun t => 2 * ‖κ' t₀‖ * (κ t / κ' t₀).re / ε, fun t ht => by
        rw [abs_div, abs_of_pos hε, ← mul_div_assoc, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
        gcongr
        refine (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (norm_nonneg _)).trans ?_
        rw [← norm_mul, mul_div_cancel₀ _ n0]
        exact (H _ (h2 ht)).2.2.2.2.2.2, fun s hs t ht h => by
        rw [← sub_div]
        refine div_le_div_of_nonneg_right (v481252 (f' := κ') (B := fun t => 2 * ‖κ' t₀‖ * (κ t / κ' t₀).re)
          (B' := fun t => 2 * ‖κ' t₀‖ * (κ' t / κ' t₀).re) h fun x hx => ?_) hε.le
        have h7 := h3.out hs ht hx
        refine ⟨(H x (h2 h7)).1, (reCLM.hasFDerivAt.comp_hasDerivAt x ((H x (h2 h7)).1.div_const _)).const_mul _, ?_⟩
        have w376869 := h5 x h7
        rw [abs_of_pos (w911673 x h7), norm_div, div_le_iff₀ (norm_pos_iff.2 n0)] at w376869
        exact w376869.trans_eq (mul_right_comm _ _ _)⟩
    have w166225 : MonotoneOn l J := fun s hs t ht h => sub_nonneg.1 (le_trans (by positivity) (w079641 s hs t ht h))
    have w285968 : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → 2 * G * (Φ s - Φ t₀) ≤ 2 * G * (Φ t - Φ t₀) := fun s hs t ht h => by
      have := hΦ (h2 hs) (h2 ht) h
      gcongr
    refine v655071 h3 (Ψ := fun t => 2 * G * (Φ t - Φ t₀) + l t) (by positivity)
      (fun s hs t ht h => add_le_add (w285968 s hs t ht h) (w166225 hs ht h)) (fun t ht => (abs_add_le _ _).trans
        (add_le_add (by rw [abs_mul, abs_of_nonneg (by positivity)]; nlinarith [h4 t ht]) (l1 t ht))) h0
      (Q := fun g s => (κ' s * exp (-((g : ℝ) / G : ℝ) * I)).im = 0) (fun g t ht t' ht' h => ⟨?_, ?_⟩)
      fun g g' s hs s' hs' q q' h => ?_
    · obtain ⟨s, hs, h7⟩ := hS g t (Finset.mem_of_mem_filter _ ht) t' (Finset.mem_of_mem_filter _ ht') h
      have w376869 := h3.out (h0 g t ht) (h0 g t' ht') hs
      linarith [w079641 t (h0 g t ht) s w376869 hs.1, w166225 w376869 (h0 g t' ht') hs.2, (one_le_div hε).2 h7,
        w285968 t (h0 g t ht) t' (h0 g t' ht') h.le]
    · have h7 := fun x (hx : x ∈ Icc t t') => imCLM.hasFDerivAt.comp_hasDerivAt x
        ((H x (h2 (h3.out (h0 g t ht) (h0 g t' ht') hx))).1.mul_const (exp (-((g : ℝ) / G : ℝ) * I)))
      exact exists_hasDerivAt_eq_zero h (fun x hx => (h7 x hx).continuousAt.continuousWithinAt)
        ((hE g t (Finset.mem_of_mem_filter _ ht)).2.trans (hE g t' (Finset.mem_of_mem_filter _ ht')).2.symm)
        fun x hx => h7 x (Ioo_subset_Icc_self hx)
    · wlog h7 : s' ≤ s generalizing g g' s s'
      · exact (this g' g s' hs' s hs q' q ((abs_sub_comm _ _).trans_lt h) (le_of_not_ge h7)).symm
      have w586492 : (0 : ℝ) < G := by exact_mod_cast g.pos
      have g1 : ∀ g : Fin G, (g : ℝ) / G ∈ Icc (0 : ℝ) 1 := fun g =>
        ⟨by positivity, (div_le_one w586492).2 (by exact_mod_cast g.2.le)⟩
      have w376869 := (v709014 (H _ (h2 hs)).2.2.1 (H _ (h2 hs')).2.2.1 (abs_le.2 ⟨by linarith [(g1 g).1, (g1 g').2],
        by linarith [(g1 g).2, (g1 g').1]⟩) q q').trans (hν s' (h2 hs') s (h2 hs) h7)
      rw [← sub_div, abs_div, abs_of_pos w586492, div_le_iff₀ w586492] at w376869
      have w004267 := abs_lt.1 (w376869.trans_lt (by linarith [(abs_lt.1 h).2, w166225 hs' hs h7] : _ < (1 : ℝ)))
      have w754179 : (g : ℝ) < g' + 1 ∧ (g' : ℝ) < g + 1 := ⟨by linarith [w004267.2], by linarith [w004267.1]⟩
      norm_cast at w754179
      omega
  simp only [fun g => Finset.card_eq_sum_card_fiberwise (f := fun t => ⌊4 * Φ t⌋) (s := E g)
    (t := Finset.Icc ⌊-(4 * V)⌋ ⌊4 * V⌋) fun t ht => w172353 (by
      rw [abs_mul, abs_of_pos four_pos]; linarith [(H t (hE g t ht).1).2.2.2.2.2.1]), Nat.cast_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => key k).trans ?_
  rw [nsmul_eq_mul, mul_div_assoc, show 16 * V + 4 = (2 * (4 * V) + 2) * 2 by ring, mul_assoc]
  exact mul_le_mul (w541459 (by linarith)) (by linarith) (by positivity) (by positivity)

end w160848.K
