module
public import P.M95141

@[expose] public section

namespace w387988

open w351061 Real Filter UpperHalfPlane CongruenceSubgroup Topology MeasureTheory
open scoped MatrixGroups ModularForm

private lemma w843396 {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : w669086 f a) {w : ℂ} (hw : 0 < w.im) :
    Summable fun n : ℕ => (a n : ℂ) / n * Function.Periodic.qParam 1 w ^ n := by
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos (by simp) (UpperHalfPlane.mk w hw)
  have hc : ∀ n : ℕ, (qExpansion 1 f).coeff n = a n := hf
  simp only [hc] at hs
  have hn : Summable fun n : ℕ => ‖(a n : ℂ) * Function.Periodic.qParam 1 w ^ n‖ :=
    summable_norm_iff.mpr hs.summable
  refine Summable.of_norm_bounded hn fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | w143865
  · simp
  · have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast w143865
    rw [norm_mul, norm_mul, norm_div]
    gcongr
    exact div_le_self (norm_nonneg _) h1

private lemma w205939 (a : ℕ → ℤ) : w944940 a 0 = 0 := by
  have h : (fun n : ℕ => (a n : ℂ) / n * (0 : ℂ) ^ n) = fun _ => 0 := by
    funext n; rcases n with _ | n <;> simp
  rw [w944940, h, tsum_zero]

private lemma w101771 {l : ℕ} (hl : l ≠ 0) (n : ℕ) (w : ℂ) :
    ∑ j ∈ Finset.range l, Function.Periodic.qParam 1 ((w + j) / l) ^ n =
      if l ∣ n then l * Function.Periodic.qParam 1 w ^ (n / l) else 0 := by
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hz : ∀ j : ℕ, Function.Periodic.qParam 1 ((w + j) / l) ^ n =
      Function.Periodic.qParam 1 (w / l) ^ n * (Complex.exp (2 * π * Complex.I / l) ^ n) ^ j := by
    intro j
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    field_simp
    push_cast
    ring
  simp_rw [hz, ← Finset.mul_sum]
  have hζ := Complex.isPrimitiveRoot_exp l hl
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have h1 : Complex.exp (2 * π * Complex.I / l) ^ (l * m) = 1 := by
      rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1, Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hl)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [mul_comm]
    congr 1
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · have w713276 : Complex.exp (2 * π * Complex.I / l) ^ n ≠ 1 :=
      fun h => hdvd ((hζ.pow_eq_one_iff_dvd n).mp h)
    rw [geom_sum_eq w713276, ← pow_mul, mul_comm n l, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div, mul_zero]

private lemma w569857 {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {l : ℕ}
    (hE : w352087 W a) (hl : l.Prime) : a l = w083312 W l := by
  have h := hE.2.2 l 1 hl
  have h1 : ¬ l ∣ 1 := fun h => hl.ne_one (Nat.dvd_one.mp h)
  simpa [hE.2.1, h1] using h

private lemma w788867 {W : WeierstrassCurve ℤ} {M : ℕ} {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} {l : ℕ} (hE : w352087 W a) (hf : w669086 f a) (hl : l.Prime)
    (w972350 : ¬ (l : ℤ) ∣ W.Δ) {w : ℂ} (hw : 0 < w.im) :
    ∑ j ∈ Finset.range l, w944940 a (Function.Periodic.qParam 1 ((w + j) / l)) +
      w944940 a (Function.Periodic.qParam 1 (l * w)) =
      a l * w944940 a (Function.Periodic.qParam 1 w) := by
  set q := Function.Periodic.qParam 1 w with hq
  have w377836 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have w588651 : ∀ j : ℕ, 0 < ((w + j) / l).im := by
    intro j
    rw [Complex.div_natCast_im]
    simp only [Complex.add_im, Complex.natCast_im, add_zero]
    positivity
  have w872261 : 0 < ((l : ℂ) * w).im := by simpa using mul_pos w377836 hw
  have hinj : Function.Injective (fun m : ℕ => l * m) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hl.pos h
  have w789970 : a l = w083312 W l := w569857 hE hl
  have w926297 : w264385 W l = 1 := by simp [w264385, w972350]
  have h1 : HasSum (fun m : ℕ => (l : ℂ) * ((a (l * m) : ℂ) / (l * m : ℕ)) * q ^ m)
      (∑ j ∈ Finset.range l, w944940 a (Function.Periodic.qParam 1 ((w + j) / l))) := by
    simp only [w944940]
    have hs := hasSum_sum fun j (_ : j ∈ Finset.range l) =>
      (w843396 hf (w588651 j)).hasSum
    rw [← hasSum_extend_zero hinj]
    convert hs using 1
    funext n
    rw [← Finset.mul_sum, w101771 hl.ne_zero]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      have he := hinj.extend_apply (fun m : ℕ => (l : ℂ) * ((a (l * m) : ℂ) / (l * m : ℕ)) * q ^ m)
        0 m
      rw [he, Nat.mul_div_cancel_left m hl.pos]
      ring
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨m, rfl⟩; exact hd (dvd_mul_right _ _))]
      simp
  have h2 : HasSum (Function.extend (fun m : ℕ => l * m) (fun m => (a m : ℂ) / m * q ^ (l * m)) 0)
      (w944940 a (Function.Periodic.qParam 1 (l * w))) := by
    simp only [w944940]
    rw [hasSum_extend_zero hinj]
    convert (w843396 hf w872261).hasSum using 1
    funext m
    congr 1
    simp only [hq, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have key : ∀ n : ℕ, (l : ℂ) * ((a (l * n) : ℂ) / (l * n : ℕ)) * q ^ n +
      Function.extend (fun m : ℕ => l * m) (fun m => (a m : ℂ) / m * q ^ (l * m)) 0 n =
      a l * ((a n : ℂ) / n * q ^ n) := by
    intro n
    by_cases hd : l ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hx := hinj.extend_apply (fun m : ℕ => (a m : ℂ) / m * q ^ (l * m)) 0 m
      rw [hx]
      have he := hE.2.2 l (l * m) hl
      simp only [dvd_mul_right l m, ↓reduceIte, w926297, Nat.mul_div_cancel_left m hl.pos, ← w789970]
        at he
      rw [he]
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
        have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
        push_cast
        field_simp
        ring
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨m, rfl⟩; exact hd (dvd_mul_right _ _))]
      have he := hE.2.2 l n hl
      simp only [hd, ↓reduceIte, sub_zero, ← w789970] at he
      have hn : (n : ℂ) ≠ 0 := by
        exact_mod_cast fun h : n = 0 => hd (h ▸ dvd_zero l)
      have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      rw [he]
      push_cast
      field_simp
      simp
  have h3 : HasSum (fun n : ℕ => (l : ℂ) * ((a (l * n) : ℂ) / (l * n : ℕ)) * q ^ n +
      Function.extend (fun m : ℕ => l * m) (fun m => (a m : ℂ) / m * q ^ (l * m)) 0 n)
      (a l * w944940 a q) := by
    simp only [key]
    exact (w843396 hf hw).hasSum.mul_left _
  exact (h1.add h2).unique h3

private lemma w289782 (g : SL(2, ℤ)) {j l : ℕ} (hj : g 0 1 = j) (hl : g 1 1 = l)
    (w308160 : l ≠ 0) (z : ℍ) (hz : 0 < (((z : ℂ) + (g 1 0 : ℂ)) / l).im) :
    ((g • (ModularGroup.S • UpperHalfPlane.mk (((z : ℂ) + (g 1 0 : ℂ)) / l) hz) : ℍ) : ℂ) =
      (((ModularGroup.S • z : ℍ) : ℂ) + j) / l := by
  have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have w591501 : (g 0 0 : ℂ) * l - j * g 1 0 = 1 := by
    have h := congrArg (Int.cast : ℤ → ℂ) w557112
    rw [hj, hl] at h
    push_cast at h
    exact h
  have w333658 : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have w100591 : (z : ℂ) + (g 1 0 : ℂ) ≠ 0 := fun h => by
    have h' := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at h'
    exact z.im_pos.ne' h'
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast w308160
  rw [coe_specialLinearGroup_apply, modular_S_smul, modular_S_smul]
  simp only [algebraMap_int_eq, eq_intCast, hj, hl, Complex.ofReal_intCast,
    Int.cast_natCast]
  field_simp
  push_cast
  have hden : -((g 1 0 : ℂ) * l) + ((z : ℂ) + (g 1 0 : ℂ)) * l = z * l := by ring
  rw [hden, div_eq_iff (mul_ne_zero w333658 hl')]
  linear_combination (-((z : ℂ) * l)) * w591501

private lemma w019152 {M l j : ℕ} (hl : l.Prime) (w104236 : ¬ l ∣ M) (hj0 : 0 < j)
    (hjl : j < l) : ∃ g ∈ Gamma0 M, g 0 1 = j ∧ g 1 1 = l := by
  have hcop : Nat.Coprime l (j * M) :=
    Nat.Coprime.mul_right
      ((Nat.Prime.coprime_iff_not_dvd hl).2 fun h => (Nat.not_lt.2 (Nat.le_of_dvd hj0 h)) hjl)
      ((Nat.Prime.coprime_iff_not_dvd hl).2 w104236)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  push_cast at huv
  refine ⟨(⟨!![u, (j : ℤ); -(v * M), l], ?_⟩ : SL(2, ℤ)), ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination huv
  · change (((-(v * (M : ℤ))) : ℤ) : ZMod M) = 0
    simp
  · simp
  · simp

private lemma w464804 {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    {G : ℂ → ℂ} {L : ℂ} (w595378 : w713818) (hM : 1 ≤ M) (hf : w669086 f a)
    (hG : w682200 a G) (hAn : AnalyticOnNhd ℂ (w944940 a) (Metric.ball 0 1))
    (w188932 : ∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => w924160 a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ)
    (hL : Tendsto (fun τ : ℍ => w924160 a (ModularGroup.S • τ)) atImInfty (𝓝 L)) :
    G 1 = L := by
  obtain ⟨hconv, w365541⟩ := (w595378 M f a hM hf).2 G hG 1
  set F : ℝ → ℂ := fun t => f (ofComplex (Complex.I * t)) with hF
  have hint : IntegrableOn F (Set.Ioi 0) := by
    simpa [MellinConvergent] using hconv
  have w596787 : mellin F 1 = ∫ t in Set.Ioi (0 : ℝ), F t := by simp [mellin]
  rw [w365541, w596787]
  set g : ℝ → ℂ := fun t => if 0 < t then w924160 a (ofComplex (Complex.I * t)) else L with hg
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-(2 * (π : ℂ)) * F x) x := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have w000881 : g =ᶠ[𝓝 x] fun t : ℝ => w924160 a (ofComplex (Complex.I * t)) := by
      filter_upwards [Ioi_mem_nhds hx'] with t ht
      simp [hg, show (0 : ℝ) < t from ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ w000881
    have hτ : 0 < (Complex.I * x).im := by simpa using hx'
    have w242877 : ((ofComplex (Complex.I * x) : ℍ) : ℂ) = Complex.I * x := by
      rw [ofComplex_apply_of_im_pos hτ]
    have h1 := w188932 1 (ofComplex (Complex.I * x))
    simp only [one_smul, SlashAction.slash_one] at h1
    rw [w242877] at h1
    have h2 := (h1.comp (x : ℂ) ((hasDerivAt_id (x : ℂ)).const_mul Complex.I)).comp_ofReal
    convert h2 using 1
    · rfl
    · change -(2 * (π : ℂ)) * f (ofComplex (Complex.I * (x : ℂ))) = _
      linear_combination (-(2 * (π : ℂ)) * f (ofComplex (Complex.I * (x : ℂ)))) * Complex.I_sq
  have hcont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hS : ∀ t : ℝ, 0 < t →
        ofComplex (Complex.I * t) = ModularGroup.S • ofComplex (Complex.I * (t⁻¹ : ℝ)) := by
      intro t ht
      have h1 : 0 < (Complex.I * t).im := by simpa using ht
      have h2 : 0 < (Complex.I * (t⁻¹ : ℝ)).im := by simpa using ht
      apply UpperHalfPlane.ext
      rw [modular_S_smul, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos h2]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast
      field_simp
      exact Complex.I_sq
    have hinv : Tendsto (fun t : ℝ => ofComplex (Complex.I * (t⁻¹ : ℝ))) (𝓝[>] 0) atImInfty := by
      rw [atImInfty, tendsto_comap_iff]
      refine tendsto_inv_nhdsGT_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h2 : 0 < (Complex.I * (t⁻¹ : ℝ)).im := by simpa using ht
      simp only [Function.comp_apply, ofComplex_apply_of_im_pos h2]
      simp
    have hlim := hL.comp hinv
    change Tendsto g (𝓝[>] 0) (𝓝 (g 0))
    have hg0 : g 0 = L := by simp [hg]
    rw [hg0]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [hg, ht, hS t ht]
  have htop : Tendsto g atTop (𝓝 0) := by
    have hq : Tendsto (fun t : ℝ => Function.Periodic.qParam 1 (Complex.I * t)) atTop (𝓝 0) := by
      refine ((Function.Periodic.qParam_tendsto (h := 1) one_pos).mono_right
        nhdsWithin_le_nhds).comp ?_
      rw [tendsto_comap_iff]
      refine tendsto_id.congr' (Eventually.of_forall fun t => ?_)
      simp
    have hc : ContinuousAt (w944940 a) 0 :=
      (hAn 0 (Metric.mem_ball_self one_pos)).continuousAt
    have h := hc.tendsto.comp hq
    rw [w205939] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h2 : 0 < (Complex.I * t).im := by simpa using ht
    simp [hg, ht, w924160, ofComplex_apply_of_im_pos h2]
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hint.const_mul _) htop
  rw [integral_const_mul] at hI
  have hg0 : g 0 = L := by simp [hg]
  rw [hg0, zero_sub] at hI
  simp only [Complex.cpow_one, Complex.Gamma_one, div_one]
  linear_combination -hI

theorem w405032 : w937430 := by
  intro w595378 w626537 W M l f a G hM hE hf hG hl w104236 w972350
  obtain ⟨hAn, w188932, w147258, w941772⟩ := w626537 M f a hM hf
  obtain ⟨L, hL⟩ := w941772 ModularGroup.S
  rw [w464804 w595378 hM hf hG hAn w188932 hL]
  have w789970 : a l = w083312 W l := w569857 hE hl
  have w377836 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  set P : ℂ → Prop := fun x => ∃ γ ∈ Gamma0 M,
    w924160 a (γ • UpperHalfPlane.I) - w924160 a UpperHalfPlane.I = x with hP
  have hP0 : P 0 := ⟨1, one_mem _, by simp⟩
  have w778964 : ∀ x y, P x → P y → P (x + y) := by
    rintro x y ⟨γ₁, h₁, rfl⟩ ⟨γ₂, h₂, rfl⟩
    refine ⟨γ₁ * γ₂, mul_mem h₁ h₂, ?_⟩
    rw [mul_smul]
    linear_combination w147258 γ₁ h₁ (γ₂ • UpperHalfPlane.I) UpperHalfPlane.I
  have w394905 : ∀ x, P x → P (-x) := by
    rintro x ⟨γ, h, rfl⟩
    refine ⟨γ⁻¹, inv_mem h, ?_⟩
    have h' := w147258 γ h (γ⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
    rw [smul_inv_smul] at h'
    linear_combination -h'
  have htend : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have w875488 : ∀ h : ℍ → ℍ, Tendsto (fun z => (h z).im) atImInfty atTop →
      Tendsto (fun z => w924160 a (ModularGroup.S • h z)) atImInfty (𝓝 L) := by
    intro h hh
    refine hL.comp ?_
    rw [atImInfty, tendsto_comap_iff]
    exact hh
  have w424931 : ∀ j ∈ Finset.range l, ∃ (h : ℍ → ℍ) (c : ℂ), P (-c) ∧
      Tendsto (fun z => (h z).im) atImInfty atTop ∧
      ∀ z : ℍ, w944940 a (Function.Periodic.qParam 1
        ((((ModularGroup.S • z : ℍ) : ℂ) + j) / l)) = w924160 a (ModularGroup.S • h z) + c := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨fun z => UpperHalfPlane.mk (l * z) (by simpa using mul_pos w377836 z.im_pos), 0,
        by simpa using hP0, ?_, ?_⟩
      · refine (htend.const_mul_atTop w377836).congr' (Eventually.of_forall fun z => ?_)
        change (l : ℝ) * z.im = ((l : ℂ) * (z : ℂ)).im
        simp
      · intro z
        rw [add_zero]
        change w944940 a _ =
          w944940 a (Function.Periodic.qParam 1 ((ModularGroup.S • _ : ℍ) : ℂ))
        congr 2
        rw [modular_S_smul, modular_S_smul]
        simp only [Nat.cast_zero, add_zero]
        field_simp
    · obtain ⟨g, hg, w163131, hgl⟩ := w019152 hl w104236 hj0 hj
      have hpos : ∀ z : ℍ, 0 < (((z : ℂ) + (g 1 0 : ℂ)) / l).im := by
        intro z
        rw [Complex.div_natCast_im]
        simp only [Complex.add_im, Complex.intCast_im, add_zero, UpperHalfPlane.coe_im]
        exact div_pos z.im_pos w377836
      refine ⟨fun z => UpperHalfPlane.mk (((z : ℂ) + (g 1 0 : ℂ)) / l) (hpos z),
        w924160 a (g • UpperHalfPlane.I) - w924160 a UpperHalfPlane.I, w394905 _ ⟨g, hg, rfl⟩,
        ?_, ?_⟩
      · refine (htend.atTop_div_const w377836).congr' (Eventually.of_forall fun z => ?_)
        change z.im / l = (((z : ℂ) + (g 1 0 : ℂ)) / l).im
        rw [Complex.div_natCast_im]
        simp
      · intro z
        rw [← w289782 g w163131 hgl hl.ne_zero z (hpos z)]
        have h' := w147258 g hg (ModularGroup.S • UpperHalfPlane.mk (((z : ℂ) + (g 1 0 : ℂ)) / l)
          (hpos z)) UpperHalfPlane.I
        change w924160 a _ = _
        linear_combination h'
  choose! h c hPc hT w214820 using w424931
  have w940057 : Tendsto (fun z : ℍ => ∑ j ∈ Finset.range l, w944940 a (Function.Periodic.qParam 1
      ((((ModularGroup.S • z : ℍ) : ℂ) + j) / l)) + w944940 a (Function.Periodic.qParam 1
      (l * ((ModularGroup.S • z : ℍ) : ℂ)))) atImInfty
      (𝓝 (∑ j ∈ Finset.range l, (L + c j) + L)) := by
    refine Tendsto.add (tendsto_finsetSum _ fun j hj => ?_) ?_
    · have w990265 : (fun z : ℍ => w944940 a (Function.Periodic.qParam 1
          ((((ModularGroup.S • z : ℍ) : ℂ) + j) / l))) =
          fun z => w924160 a (ModularGroup.S • h j z) + c j := funext (w214820 j hj)
      rw [w990265]
      exact (w875488 _ (hT j hj)).add_const _
    · have hpos : ∀ z : ℍ, 0 < ((z : ℂ) / l).im := fun z => by
        rw [Complex.div_natCast_im]
        exact div_pos z.im_pos w377836
      have w990265 : (fun z : ℍ => w944940 a (Function.Periodic.qParam 1
          (l * ((ModularGroup.S • z : ℍ) : ℂ)))) =
          fun z : ℍ => w924160 a (ModularGroup.S • UpperHalfPlane.mk ((z : ℂ) / l) (hpos z)) := by
        funext z
        change _ = w944940 a _
        congr 2
        rw [modular_S_smul, modular_S_smul]
        field_simp
      rw [w990265]
      refine w875488 _ ((htend.atTop_div_const w377836).congr' (Eventually.of_forall fun z => ?_))
      change z.im / l = ((z : ℂ) / l).im
      rw [Complex.div_natCast_im]
      simp
  have w760475 : Tendsto (fun z : ℍ => (a l : ℂ) * w944940 a (Function.Periodic.qParam 1
      ((ModularGroup.S • z : ℍ) : ℂ))) atImInfty (𝓝 (a l * L)) := hL.const_mul _
  have heq : ∑ j ∈ Finset.range l, (L + c j) + L = a l * L := by
    refine tendsto_nhds_unique (w940057.congr fun z => ?_) w760475
    refine w788867 hE hf hl w972350 ?_
    rw [UpperHalfPlane.coe_im]
    exact (ModularGroup.S • z).im_pos
  have w077374 : P (∑ j ∈ Finset.range l, -c j) :=
    Finset.sum_induction _ P w778964 hP0 fun j hj => hPc j hj
  obtain ⟨γ, hγ, w609581⟩ := w077374
  refine ⟨γ, hγ, ?_⟩
  rw [w609581, ← w789970, Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at heq
  push_cast
  linear_combination heq

end w387988
