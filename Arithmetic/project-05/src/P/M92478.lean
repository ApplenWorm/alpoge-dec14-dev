module

public import P.M89310
import P.M99728
import P.M74247
import P.M31153
import P.M47806
import P.M35996

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module Polynomial IntermediateField w351061 w439130.V.w618655 w387988.w514921

private theorem w021136 (z : ℂ) : 0 ≤ w636613 z := by
  unfold w636613
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional h.isIntegral
    have : NumberField ℚ⟮z⟯ := ⟨⟩
    exact w047952 _ _
  · exact le_rfl

private theorem w309570 {p : ℂ[X]} {w : ℂ}
    (hw : p.IsRoot w) : ‖p.leadingCoeff‖ * ‖w‖ ≤ p.mahlerMeasure := by
  rw [← mul_divByMonic_eq_iff_isRoot.2 hw, mahlerMeasure_mul, mahlerMeasure_X_sub_C,
    leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, mul_comm]
  exact mul_le_mul (le_max_right _ _) (leadingCoeff_le_mahlerMeasure _) (norm_nonneg _)
    (zero_le_one.trans (le_max_left _ _))

private theorem w513871 {r n d h L e a C : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (hnr : n ≤ r) (hh : 0 ≤ h) (hL : 0 ≤ L) (w998525 : L ≤ (r + 1) * r ^ 2 * h)
    (he : 3 * r * ((r + 1) * r ^ 2) + 1 ≤ e)
    (w137697 : e * h ≤ a + L + (n * (n - 1) * Real.log 2 + (2 * n - 2) * L) +
      (d - 1) * (Real.log 2 + L) + C) :
    L ≤ (r + 1) * r ^ 2 * (a + r ^ 2 * Real.log 2 + C) := by
  have hr : 0 ≤ r := by linarith
  have hK : 0 ≤ (r + 1) * r ^ 2 := by positivity
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h₁ : (n * (n - 1) + (d - 1)) * Real.log 2 ≤ r ^ 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) w463900
  have h₂ : (2 * n - 2 + d) * L ≤ 3 * r * L := mul_le_mul_of_nonneg_right (by linarith) hL
  have h₃ : 3 * r * L ≤ 3 * r * ((r + 1) * r ^ 2 * h) :=
    mul_le_mul_of_nonneg_left w998525 (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he hh
  have hA : h ≤ a + r ^ 2 * Real.log 2 + C := by nlinarith
  exact w998525.trans (mul_le_mul_of_nonneg_left hA hK)

private theorem w902679 {G G' : ℕ → ℕ} (hL : Lift G G') (r : ℕ) :
    6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G' r ∧
      3 ^ ((r + 1) * r ^ 2 * (r.factorial + r ^ 2 +
        G (6 * (r * ((r + 1) * r ^ 2)) + 6 + r))) ≤ G' r := by
  have h := hL.1
  have w850987 := h.w397981 r
  have hr : r + 2 ≤ G^[2] r := h.w877084 2 r
  have w367731 : r ^ 2 ≤ G^[3] r := h.v049081 (by omega) (by omega)
  have hs : (r + 1) * r ^ 2 ≤ G^[4] r := h.v904578 (h.up (i := 2) (by omega) (by norm_num)) w367731
  have hA : r * ((r + 1) * r ^ 2) ≤ G^[5] r := h.v904578 (h.up (i := 2) (by omega) (by norm_num)) hs
  have w911673 : 6 * (r * ((r + 1) * r ^ 2)) ≤ G^[6] r :=
    h.v904578 (h.up (i := 2) (by omega) (by norm_num)) hA
  have w513829 : 6 * (r * ((r + 1) * r ^ 2)) + 6 ≤ G^[7] r :=
    h.v707039 w911673 (h.up (i := 2) (by omega) (by norm_num))
  have hg : 6 * (r * ((r + 1) * r ^ 2)) + 6 + r ≤ G^[8] r :=
    h.v707039 w513829 (h.up (i := 2) (by omega) (by norm_num))
  have hC := h.v073861 hg
  have hf : r.factorial + r ^ 2 ≤ G^[4] r :=
    h.v707039 (h.v435866 (by omega)) w367731
  have hS := h.v707039 (h.up hf (by norm_num)) hC
  have hN := h.v904578 (h.up hs (by norm_num)) hS
  exact ⟨hL.le w513829 (by norm_num),
    hL.le (h.v049081 (h.up (i := 2) (by omega) (by norm_num)) hN) (by norm_num)⟩

theorem w566174 : w338904 := by
  intro G G' hL w051453 r f c hf w795580 hdisc hc w652731 w907166
  obtain ⟨w596238, w729139⟩ := w902679 hL r
  set J := 6 * (r * ((r + 1) * r ^ 2)) + 6 with w513829
  set N := (r + 1) * r ^ 2 * (r.factorial + r ^ 2 + G (J + r)) with hN
  have w596979 : (1 : ℝ) ≤ G' r := by
    exact_mod_cast hL.le (le_trans (by norm_num) (hL.1.w397981 r)) (by norm_num)
  set p := f.map (Int.castRingHom ℂ) with hp
  have w029106 : f ≠ 0 := hf.ne_zero
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℂ).injective_int).2 w029106
  have w646646 : 0 < p.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hp0
  have w763627 := w064194 f hf w029106
  rcases p.roots.empty_or_exists_mem with hr0 | ⟨z₀, hz₀⟩
  · rw [← hp, hr0, Multiset.map_zero, Multiset.sum_zero, mul_zero,
      Real.log_nonpos_iff w646646.le] at w763627
    exact w763627.trans w596979
  have w432456 (w : ℂ) : w ∈ p.roots ↔ aeval w f = 0 := by
    rw [mem_roots hp0, IsRoot, ← eval_map_algebraMap, algebraMap_int_eq]
  have halg (w : ℂ) (hw : aeval w f = 0) : IsAlgebraic ℚ w :=
    ⟨f.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 w029106,
      by rwa [aeval_map_algebraMap]⟩
  have w892007 (w : ℂ) (hw : aeval w f = 0) : (minpoly ℚ w).natDegree ≤ f.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f]
    refine natDegree_le_of_dvd (minpoly.dvd ℚ w ?_)
      ((Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 w029106)
    rwa [aeval_map_algebraMap]
  obtain ⟨β, hβ, hmax⟩ := p.roots.toFinset.exists_max_image w636613
    ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  have w409617 : aeval β f = 0 := (w432456 β).1 (Multiset.mem_toFinset.1 hβ)
  have w459184 : IsIntegral ℚ β := (halg β w409617).isIntegral
  have : FiniteDimensional ℚ ℚ⟮β⟯ := adjoin.finiteDimensional w459184
  have : NumberField ℚ⟮β⟯ := ⟨⟩
  set x := AdjoinSimple.gen ℚ β with hx
  have w774704 : ht x = w636613 β := by simp only [hx, w636613, halg β w409617, ↓reduceDIte]
  have key (φ : ℚ⟮β⟯ →+* ℂ) (y : ℚ⟮β⟯) : aeval (φ y) f = φ (aeval y f) :=
    aeval_algHom_apply φ.toIntAlgHom y f
  have hxf : aeval x f = 0 := by
    apply FaithfulSMul.algebraMap_injective ℚ⟮β⟯ ℂ
    rw [← key, hx, AdjoinSimple.algebraMap_gen ℚ β, w409617, map_zero]
  have w110546 : 1 ≤ finrank ℚ ℚ⟮β⟯ := finrank_pos
  have hdn : finrank ℚ ℚ⟮β⟯ ≤ f.natDegree := by
    rw [adjoin.finrank w459184]
    exact w892007 β w409617
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int f
  have w849331 : ‖p.leadingCoeff‖ = |(f.leadingCoeff : ℝ)| := by
    rw [hlc, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have w251248 : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 w029106)
  have hM1 : 1 ≤ p.mahlerMeasure :=
    w251248.trans (w849331 ▸ leadingCoeff_le_mahlerMeasure p)
  have hD0 : c * f.leadingCoeff * f.discr ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero.2 w029106)) hdisc
  have hH := w051453 (J + r) J ℚ⟮β⟯ (by omega) (by omega) f x (c * f.leadingCoeff * f.discr) hD0
    (Dvd.intro_left c (mul_assoc _ _ _).symm) hxf fun i hi => w907166 i (hi.trans_le w596238)
  have w945118 : adjoin ℚ {f.leadingCoeff • x} = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hxy : x ∈ adjoin ℚ {f.leadingCoeff • x} := by
      have hx' : x = ((f.leadingCoeff : ℚ⟮β⟯))⁻¹ * (f.leadingCoeff • x) := by
        rw [zsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀
          (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 w029106)), one_mul]
      have h := mul_mem (inv_mem (intCast_mem (adjoin ℚ {f.leadingCoeff • x}) f.leadingCoeff))
        (mem_adjoin_simple_self ℚ (f.leadingCoeff • x))
      rwa [← hx'] at h
    refine adjoin_simple_le_iff.2 hxy (algebra_adjoin_le_adjoin ℚ _ ?_)
    rw [hx, ← adjoin.powerBasis_gen w459184, (adjoin.powerBasis w459184).adjoin_gen_eq_top]
    trivial
  have hF := w493383 ℚ⟮β⟯ (f.leadingCoeff • x) p.mahlerMeasure hM1
    (isIntegral_leadingCoeff_smul f x hxf) w945118 fun φ => by
      rw [map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← w849331]
      exact w309570
        ((mem_roots hp0).1 ((w432456 _).2 (by rw [key, hxf, map_zero])))
  have hh : 0 ≤ w636613 β := w021136 β
  have hS : ∀ w ∈ p.roots, ((minpoly ℚ w).natDegree : ℝ) * w636613 w ≤ r * w636613 β :=
    fun w hw => mul_le_mul (by exact_mod_cast (w892007 w ((w432456 w).1 hw)).trans w795580)
      (hmax w (Multiset.mem_toFinset.2 hw)) (w021136 w) (Nat.cast_nonneg _)
  have hsum := Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 hS)
  have hcard : ((p.roots.map fun z => ((minpoly ℚ z).natDegree : ℝ) * w636613 z).card : ℝ) ≤
      r := by
    rw [Multiset.card_map]
    exact_mod_cast (card_roots' p).trans (natDegree_map_le.trans w795580)
  have w998525 : Real.log p.mahlerMeasure ≤ (r + 1) * r ^ 2 * ht x := by
    rw [w774704]
    calc Real.log p.mahlerMeasure ≤ ((f.natDegree : ℝ) + 1) * (_ • (r * w636613 β)) :=
          w763627.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ ≤ (r + 1) * (r * (r * w636613 β)) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast Nat.add_le_add_right w795580 1)
          (mul_le_mul_of_nonneg_right hcard (by positivity)) (by positivity) (by positivity)
      _ = (r + 1) * r ^ 2 * w636613 β := by ring
  have hcle : |(c : ℝ)| ≤ r.factorial := by
    exact_mod_cast Int.le_of_dvd (by exact_mod_cast r.factorial_pos) ((abs_dvd c _).2 w652731)
  have w727569 : Real.log |((c * f.leadingCoeff * f.discr : ℤ) : ℝ)| =
      Real.log |(c : ℝ)| + Real.log |(f.leadingCoeff : ℝ)| + Real.log |(f.discr : ℝ)| := by
    push_cast
    rw [abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have w846386 : Real.log |(c : ℝ)| ≤ Real.log r.factorial :=
    Real.log_le_log (by positivity) hcle
  have w856320 : Real.log |(f.leadingCoeff : ℝ)| ≤ Real.log p.mahlerMeasure :=
    Real.log_le_log (by positivity) (w849331 ▸ leadingCoeff_le_mahlerMeasure p)
  have w331450 := w603515 f (w110546.trans hdn)
  have hd : (0 : ℝ) < finrank ℚ ℚ⟮β⟯ := by exact_mod_cast w110546
  rw [Real.log_mul two_ne_zero w646646.ne'] at hF
  have hF' : Real.log |(NumberField.discr ℚ⟮β⟯ : ℝ)| / finrank ℚ ℚ⟮β⟯ ≤
      (finrank ℚ ℚ⟮β⟯ - 1) * (Real.log 2 + Real.log p.mahlerMeasure) := by
    rw [div_le_iff₀ hd]
    linarith
  rw [← hp] at w331450
  rw [w727569] at hH
  have w944725 := w513871 (r := r) (n := f.natDegree) (d := finrank ℚ ℚ⟮β⟯)
    (e := (J : ℝ) / 2 - 2) (a := Real.log r.factorial) (C := (G (J + r) : ℝ))
    (by exact_mod_cast w110546) (by exact_mod_cast hdn) (by exact_mod_cast w795580)
    (w047952 _ x) (Real.log_nonneg hM1) w998525
    (le_of_eq (by rw [w513829]; push_cast; ring)) (by linarith)
  have hfac : Real.log r.factorial ≤ r.factorial := Real.log_le_self (by positivity)
  have w203211 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w854536 : Real.log p.mahlerMeasure ≤ N := by
    rw [hN]
    push_cast
    refine w944725.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (r : ℝ)]
  have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc p.mahlerMeasure = Real.exp (Real.log p.mahlerMeasure) := (Real.exp_log w646646).symm
    _ ≤ Real.exp N := Real.exp_le_exp.2 w854536
    _ = Real.exp 1 ^ N := by rw [← Real.exp_one_pow]
    _ ≤ 3 ^ N := pow_le_pow_left₀ (Real.exp_pos 1).le h3 N
    _ ≤ G' r := by exact_mod_cast w729139

end w387988.w206840
