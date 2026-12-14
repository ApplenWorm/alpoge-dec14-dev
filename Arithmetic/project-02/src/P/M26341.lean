import P.M36065
import P.M49711
import P.M32220

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w582373 : w219141 := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.w482450
  have hV := hM.tow398337
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', w570428, w573381, ho, l1, w079641⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨w726451, x1, w838305⟩ := h'.par β'
  obtain ⟨c0, w196225, w986290, hxy⟩ := w838305 w570428
  obtain ⟨c, rfl⟩ := hB.v263823 c0 two_pos
  have hc : c ≠ 0 := fun h => w196225 (by simp [h])
  have w246440 : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.w224517 β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.w224517 β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at w986290
  have len : M'.v725453 β' = 2 * w553964 (b.1 c) := by rw [w289150.v725453, v2, w814998, Nat.cast_two]
  have mid : M'.w698470 b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr w246440) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [w289150.gen, if_pos w570428]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ w079641⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.w290733 L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.w672110 L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.w995748, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, w080042, -⟩ := W.w702814 L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : w753444 L) (M : w289150 Ω F S), w690427 b.1 M → ∀ i, M.w393737 X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.w393737 X n i q) (Finset.mem_univ i)).trans
      ((W.w460837 L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 w080042
  have w654381 : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.v129527 β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.w335429 _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [w080042 h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨w654381, fun h0 => ?_⟩
  rw [w573381] at v1
  rw [ho] at x1
  have w087246 : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.w978195 (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.w978195 v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.w041664 _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.w753029 L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [w289150.w785338, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [w573381, e, map_mul, w087246, g2, one_mul]
  have a2 := (K.w034263 L Ω F t hB X b S' M' h' β' w570428 _ w654381.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ w654381).1.resolve_left ((h'.tow398337.w978195 a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have w560602 : β'.2.v121985 (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.v121985 (M.w785338 X n q β.1 * S.gen β ^ n) := by
    have u := (hV.w978195 g1.le).mp g1
    rw [ho, e, hV.w574632 _ _ _ w087246.le g2.le, hV.w096968 g1, hC.w633397 _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.w633397 _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.w674486 hC.w633397 u, β.2.w674486 hC.w633397 s1,
      hV.w902229 v1.le d1, β.2.w620740 hC.w633397 ((hV.w978195 v1.le).mp v1) ((hV.w978195 d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.w381394 _ _ _ _ _ x1, x1, w289150.w785338]
    ring
  rw [w560602] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end w439130.w902588.w281130
