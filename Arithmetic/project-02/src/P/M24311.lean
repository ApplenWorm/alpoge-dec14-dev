import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w820052

theorem v578396 {c ε L D w506766 d a a0 H w802162 V h w751243 w442275 w765172 w608293 T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (w418463 : 0 < w506766) (w846645 : w506766 ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (w441559 : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (w057684 : 0 ≤ e1) (w061741 : 0 ≤ e2)
    (hQ : w506766 * H ≤ a * (L + D + 1)) (hb : w802162 ≤ a0 * (H + 1))
    (hV : w506766 * V ≤ h + w506766 * (e2 * w802162 + w751243)) (hR : w765172 ≤ w608293) (hT : T = w608293 + ε * L) :
    w506766 * (V + c * ((w765172 + (κ + e1) * D) / w506766 + e1 * H) + w442275) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |w751243| + d * |w442275|)) := by
  have key : w506766 * (V + c * ((w765172 + (κ + e1) * D) / w506766 + e1 * H) + w442275) =
      w506766 * V + c * (w765172 + (κ + e1) * D) + c * e1 * (w506766 * H) + w506766 * w442275 := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have w114902 : 0 ≤ L + D + 1 := by linarith
  have w344950 : e1 * a ≤ ε / 4 := by nlinarith
  have w689903 : e1 ≤ ε / 4 := by nlinarith
  have w233692 : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this w061741]
  have w023121 : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this w061741]
  have w047994 : w506766 * e2 * w802162 ≤ w506766 * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have w260135 : e2 * a0 * (w506766 * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have w645496 : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right w233692 w114902
  have w239012 : e2 * a0 * w506766 ≤ ε / 4 * d := mul_le_mul w023121 w846645 w418463.le (by positivity)
  have w210908 : c * e1 * (w506766 * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have w881752 : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w344950 hc0) w114902
  have w413376 : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w689903 hc0) hD
  have w921354 : w506766 * w751243 ≤ d * |w751243| := (mul_le_mul_of_nonneg_left (le_abs_self w751243) w418463.le).trans
    (mul_le_mul_of_nonneg_right w846645 (abs_nonneg _))
  have w247991 : w506766 * w442275 ≤ d * |w442275| := (mul_le_mul_of_nonneg_left (le_abs_self w442275) w418463.le).trans
    (mul_le_mul_of_nonneg_right w846645 (abs_nonneg _))
  have w733433 : c * w765172 ≤ c * w608293 := mul_le_mul_of_nonneg_left hR hc0
  have w825305 : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) w114902
  have w576013 : 0 ≤ ε * d := mul_nonneg hε.le (w418463.le.trans w846645)
  have w034071 : 0 ≤ c * ε * L := by positivity
  have w578869 : 0 ≤ c * ε * D := by positivity
  have w771512 : 0 ≤ c * ε := by positivity
  linarith

theorem v563462 {v w864189 w506766 w772004 X Y : ℝ} (w573381 : v ≤ w864189 * X) (hE : w864189 = w506766 * w772004) (heF : 0 ≤ w772004)
    (hk : w506766 * X ≤ Y) : v ≤ w772004 * Y := by
  rw [hE] at w573381
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem v918222 {E K : Type} [Field E] [NumberField E] [Algebra E w687479] [Field K] [Algebra w687479 K]
    (C : w285463 E) (j : C.field →+* K) (hl : w502244 C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem v254817 {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : w285463 F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (w483221 C m)) (hN : (w483221 C 1).Nonempty)
    (hmem : ∀ h ∈ w483221 C 1, h + B ∈ w483221 C m) : v838020 C m - v838020 C 1 ≤ B := by
  have : v838020 C m - B ≤ v838020 C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold v838020
    linarith
  linarith

theorem w683356 {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * v558972 l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v w573381 => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, v558972, FinitePlace.maximalIdeal_mk, w573381]

end w820052

theorem w820052 : w436322 := by
  intro w260811 w495959 w804405 w351038 w694619 w274997 w251088 w706663 hDF hSP w768197 g d m ε hg hm hε
  obtain ⟨n, w127151, w217862⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := w768197 g n hg
  have hpa : |w127151| + 1 ≠ 0 := by positivity
  have w688400 : (|A₀| + 1) * (|w127151| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|w127151| + 1)) * (|w127151| + 1) = ε / 4 := by field_simp
  have w441559 : ε / (4 * ((|A₀| + 1) * (|w127151| + 1))) * ((|A₀| + 1) * (|w127151| + 1)) = ε / 4 := by
    field_simp
  have w057684 : 0 < ε / (4 * (|w127151| + 1)) := by positivity
  have w061741 : 0 < ε / (4 * ((|A₀| + 1) * (|w127151| + 1))) := by positivity
  obtain ⟨w442275, w101730⟩ := hfb d m _ hm w057684
  obtain ⟨w751243, hc⟩ := w706663 N₀ g _ w061741
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |w751243| + d * |w442275|, ?_⟩
  intro F _ _ C S r hd hgen w926297 hS
  obtain ⟨z, G, w618899, w774704⟩ := w217862 F C S hd hgen w926297
  obtain ⟨K, _, _, _, _, j, P, w966771, w675291, hH, w152520, w775088⟩ := w694619 F C n z G w618899
  have hg' : w236986 w687479 K = g := w675291.trans hgen
  obtain ⟨Y, s, b, V, w934459, w510374, w079057, hvol⟩ := w101730 F K P hd hg'
  have w929447 : P.v542217 F Y.x := w934459.rat
  have hcmp := hc F K C j w966771 n P Y s b V w775088 w934459 w079057
  have w822889 : 2 ≤ C.w236986 := hgen ▸ hg
  have hg2 : 2 ≤ w236986 w687479 K := hg' ▸ hg
  have w418463 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w846645 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, w428503, w744013⟩ := w820052.w683356 S r
  have w797648 : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, w163250 P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have w872014 : R l = r l.maximalIdeal := by simp [w428503, hl]
      rw [w872014]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact w274997 F K C j w966771 n P Y l ν hg2 w775088 w929447 hν
    · refine Or.inr ⟨0, ?_, by simp [w428503, hl]⟩
      rw [← hg']
      exact w274997 F K C j w966771 n P Y l 0 hg2 w775088 w929447
        (w495959 F C _ (w820052.v254817 _) (w926297 _ hl))
  apply w820052.fin C m _ (hDF F C m w822889 (by omega)).2 (hDF F C 1 w822889 one_pos).1
  intro h hh E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] w687479 := IsAlgClosed.lift
  let _ : Algebra E w687479 := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', w651240, w584661⟩ := w251088 F K C j w966771 n P w775088 E C' p hcomp hp
  have w578706 : ∀ y, P.v542217 F y → P.v542217 E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have w504469 : ∀ y, P.v542217 F y → y ∈ Set.range j' := fun y hy => (w584661 y).1 (w578706 y hy)
  refine (w351038 E K C' j' w651240 Y m _ (w504469 _ w929447) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : w231743 F ≤ w231743 E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : v010040.v468383 P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (w804405 E K C' j' w651240 F n P Y σ m w504469 w929447 _
        (w820052.v918222 C' j' w651240 _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have w573381 := hvol E Y R N f γ γ' hIn w929447 w797648 hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have w271595 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine w820052.v563462 w573381 hEF (Nat.cast_nonneg _) ?_
  refine w820052.v578396 hc1 hε hL hD w418463 w846645 (abs_nonneg _) (abs_nonneg _) he1 w441559
    w057684.le w061741.le ?_ ?_ (hcmp h hh) w744013.le ?_
  · unfold w285463.bound at w774704
    try simp only [v010040.v341924]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self w127151) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self w127151) hD
    have h3 := le_abs_self w127151
    nlinarith
  · exact w510374.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end w439130.w893729.w303889
