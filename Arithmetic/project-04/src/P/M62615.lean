import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w405701

theorem w574149 (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, w905247 f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have w795580 : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, w795580]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold w905247
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have w147078 : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp w147078
    exact ⟨⟨i, hi⟩, e⟩

theorem v388482 (α β q x w281531 : ℂ) (y : ℝ) (hy : 0 < y) (hyc : w281531 = y) (hx : x = q * w281531)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * w281531) * (x - β * w281531))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have w277753 : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left w277753 (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem v645221 (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end w405701

theorem w405701 : w563788 := by
  intro hS hT hD d ε hε
  obtain ⟨w062432, w240261⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := w240261 d
  set e : ℝ := ε / (3 * d + 1) with w878028
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set w971503 := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have w541066 : 0 < K := by positivity
  have w063200 : 0 < w971503 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * w971503 * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos w063200) (Real.rpow_pos_of_pos w541066 e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq w745568
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, w020330, w432456, -, w058869⟩ := hc f hfne rfl
  have w689728 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := w689728 α hα
  have hqb := w689728 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with w099048
  set y : ℤ := (q.den : ℤ) with w198322
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [w198322]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [w099048, w198322, Rat.cast_def]
    push_cast
    field_simp
  have w377417 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [w198322]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with w885043
  have w070712 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [w198322, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [w099048, w198322, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← w885043] at h1
    simpa [w198322] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← w070712, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, w752513, hmem⟩ := w405701.w574149 f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', w192123, w961830, w340659, w138574, w115519⟩ :=
    hT f f.natDegree x y V αs rfl w752513 hcop w885043 hV0
  have w800715 := w405701.v388482 α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 w377417 hxC w745568 hqa hqb
  have hdiff := w115519 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at w800715
  have w974735 := (hB g w192123 (by rw [w340659]; exact hdisc) (β' a) (w138574 a) (β' b) (w138574 b)).1
  have w634891 : w786390 g = w786390 f := by simp only [w786390, w340659, w192123]
  rw [w634891, w961830, w340659] at w974735
  have w313790 : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, w367731, -⟩ := w062432 (V * f.discr)
  have w343396 := w367731 w313790
  have w516914 : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := w432456 α hα
    have h2 := w432456 β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, w377417, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right w516914 hy0.le]
  have w383255 := w058869 x y
  rw [← w885043, hyR] at w383255
  have w415589 := w405701.v645221 c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR w383255 w020330
  have w148728 : w570589 (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc w570589 (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := w343396
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := w415589
  set T := size f * (q.den : ℝ) with w954161
  have w857782 : 1 ≤ T := by nlinarith
  have w462571 : w570589 (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc w570589 (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) w148728 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow w541066.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [w878028]
          push_cast
          field_simp
  have w061163 : 0 < w786390 f := by
    unfold w786390
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (w062432 f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have w430520 : 0 < K ^ e := Real.rpow_pos_of_pos w541066 e
  have w706548 : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ w971503 * w786390 f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * w786390 f * w570589 (V * f.discr) ^ e := w974735
      _ ≤ w971503 * w786390 f * w570589 (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) w061163.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ w971503 * w786390 f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left w462571 (mul_pos w063200 w061163).le
  have h2 := w800715.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos w063200) w430520)
    (mul_pos (mul_pos w061163 (pow_pos hy0 2)) w706548))]
  convert h2 using 1
  ring


end w439130.w705092.v746865
