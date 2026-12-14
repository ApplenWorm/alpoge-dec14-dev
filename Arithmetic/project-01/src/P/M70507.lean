module
public import P.M87805

noncomputable section

namespace w439130.w611278

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Height Module
open scoped IntermediateField Classical

variable {L : Type} [Field L] [NumberField L]

private lemma w190378 :
    minkowskiBound L 1 ≤ (((2 : NNReal) ^ finrank ℚ L * NNReal.sqrt ‖discr L‖₊ : NNReal) :
      ENNReal) := by
  classical
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
    mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul,
    ENNReal.coe_pow, ENNReal.coe_ofNat, mul_comm ((2 : ENNReal) ^ finrank ℚ L)]
  gcongr
  calc _ ≤ (1 : ENNReal) * (NNReal.sqrt ‖discr L‖₊ : ENNReal) := by
        gcongr
        exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.2 one_le_two)
    _ = _ := one_mul _

private lemma w380968 :
    ∃ θ : 𝓞 L, ℚ⟮(θ : L)⟯ = ⊤ ∧ ∀ w : InfinitePlace L,
      w θ ≤ 2 ^ finrank ℚ L * Real.sqrt |(discr L : ℝ)| + 2 := by
  set B : NNReal := (2 : NNReal) ^ finrank ℚ L * NNReal.sqrt ‖discr L‖₊ + 1 with w332491
  have w816854 : (B : ℝ) = 2 ^ finrank ℚ L * Real.sqrt |(discr L : ℝ)| + 1 := by
    simp [w332491, Int.norm_eq_abs]
  have hlt : minkowskiBound L 1 < (B : ENNReal) :=
    lt_of_le_of_lt w190378 (ENNReal.coe_lt_coe.2 (by simp [w332491]))
  have hB0 : (0 : ℝ) ≤ 2 ^ finrank ℚ L * Real.sqrt |(discr L : ℝ)| := by positivity
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace L) := inferInstance
  rcases w₀.isReal_or_isComplex with h | h
  · obtain ⟨θ, hθ, hb⟩ := exists_primitive_element_lt_of_isReal L h (B := B)
      (hlt.trans_le (by
        calc (B : ENNReal) = 1 * B := (one_mul _).symm
          _ ≤ _ := by gcongr; exact_mod_cast one_le_convexBodyLTFactor L))
    refine ⟨θ, hθ, fun w => (hb w).le.trans ?_⟩
    rw [NNReal.coe_max, w816854, NNReal.coe_one]
    exact max_le (by linarith) (by linarith)
  · obtain ⟨θ, hθ, hb⟩ := exists_primitive_element_lt_of_isComplex L h (B := B)
      (hlt.trans_le (by
        calc (B : ENNReal) = 1 * B := (one_mul _).symm
          _ ≤ _ := by gcongr; exact_mod_cast one_le_convexBodyLT'Factor L))
    refine ⟨θ, hθ, fun w => (hb w).le.trans ?_⟩
    have hB : (0 : ℝ) ≤ B := B.2
    calc Real.sqrt (1 + (B : ℝ) ^ 2) ≤ Real.sqrt (((B : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = B + 1 := Real.sqrt_sq (by positivity)
      _ = _ := by rw [w816854]; ring

private lemma w077114 (w : InfinitePlace L) (v : mixedSpace L) :
    normAtPlace w v ≤ ‖v‖ := by
  classical
  rw [norm_eq_sup'_normAtPlace]
  exact Finset.le_sup' (fun w => normAtPlace w v) (Finset.mem_univ w)

private lemma w959606 {κ : Type*} (v : κ → L)
    (w573381 : Submodule.span ℚ (Set.range v) = ⊤) :
    ⊤ ≤ Submodule.span ℝ (Set.range fun i => mixedEmbedding L (v i)) := by
  classical
  have hmem : ∀ x : L,
      mixedEmbedding L x ∈ Submodule.span ℝ (Set.range fun i => mixedEmbedding L (v i)) := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range v) := w573381 ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul q y _ hy =>
      rw [map_rat_smul (mixedEmbedding L) q y]
      exact Submodule.smul_of_tower_mem _ q hy
  rw [← (latticeBasis L).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact hmem _

private lemma w715227 (θ : 𝓞 L) (hθ : ℚ⟮(θ : L)⟯ = ⊤) :
    ∃ (m : ℕ) (b : Basis (Fin m) ℝ (mixedSpace L)), m = finrank ℚ L ∧
      ∀ j, b j = mixedEmbedding L ((θ : L) ^ (j : ℕ)) := by
  let pb := (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ)
    (θ : L))).map ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have hgen : pb.gen = θ := by simp [pb]
  have w477261 : Submodule.span ℚ (Set.range fun j : Fin pb.dim => (θ : L) ^ (j : ℕ)) = ⊤ := by
    rw [← pb.basis.span_eq]
    congr 1
    ext j
    simp [PowerBasis.coe_basis, hgen]
  have hcard : Fintype.card (Fin pb.dim) = finrank ℝ (mixedSpace L) := by
    rw [Fintype.card_fin, mixedEmbedding.finrank, pb.finrank]
  refine ⟨pb.dim, basisOfTopLeSpanOfCardEqFinrank _ (w959606 _ w477261) hcard,
    pb.finrank.symm, fun j => ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

private lemma w409602 (θ : 𝓞 L) (hθ : ℚ⟮(θ : L)⟯ = ⊤) {β : ℝ} (w195375 : 1 ≤ β)
    (hβ : ∀ w : InfinitePlace L, w θ ≤ β) (n : ℕ) (hn : n ≠ 0) (x : mixedSpace L) :
    ∃ p : 𝓞 L, ∀ w : InfinitePlace L,
      normAtPlace w (mixedEmbedding L ((n : L) * p) - x) ≤ n * finrank ℚ L * β ^ finrank ℚ L := by
  obtain ⟨m, b, hm, hb⟩ := w715227 θ hθ
  set y : mixedSpace L := (n : ℝ)⁻¹ • x with hy
  refine ⟨∑ j, ⌊b.repr y j⌋ • θ ^ (j : ℕ), fun w => ?_⟩
  have w017495 : mixedEmbedding L ((∑ j, ⌊b.repr y j⌋ • θ ^ (j : ℕ) : 𝓞 L) : L) =
      (ZSpan.floor b y : mixedSpace L) := by
    simp [ZSpan.floor, hb]
  have hx : x = (n : ℝ) • y := by
    rw [hy, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  have w036682 : mixedEmbedding L ((n : L) * ((∑ j, ⌊b.repr y j⌋ • θ ^ (j : ℕ) : 𝓞 L) : L)) - x =
      -((n : ℝ) • ZSpan.fract b y) := by
    rw [← nsmul_eq_mul, map_nsmul, w017495, ZSpan.fract_apply, hx,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, neg_sub]
  have hnorm : ∀ j, ‖b j‖ ≤ β ^ m := by
    intro j
    rw [hb, norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun v _ => ?_
    rw [normAtPlace_apply, map_pow]
    calc v (θ : L) ^ (j : ℕ) ≤ β ^ (j : ℕ) := pow_le_pow_left₀ (by positivity) (hβ v) _
      _ ≤ β ^ m := pow_le_pow_right₀ w195375 j.2.le
  rw [w036682, normAtPlace_neg, normAtPlace_smul, abs_of_nonneg (by positivity), ← hm, mul_assoc]
  gcongr
  calc normAtPlace w (ZSpan.fract b y) ≤ ‖ZSpan.fract b y‖ := w077114 w _
    _ ≤ ∑ j, ‖b j‖ := ZSpan.norm_fract_le b y
    _ ≤ ∑ _j : Fin m, β ^ m := Finset.sum_le_sum fun j _ => hnorm j
    _ = m * β ^ m := by simp

private lemma w280772 : Real.log (3 / 2) ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  linarith

private lemma w238755 (d : ℕ) (ι : Type) [Fintype ι] (hd : finrank ℚ L ≤ d)
    (t : ι → L) (ht : t ≠ 0) (H : ℝ)
    (hH : ((Fintype.card ι : ℝ) + ((d : ℝ) + 2) ^ 2 + 1) *
      (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H) :
    ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
      ∀ φ : L →+* ℂ, ∃ a,
        H - ((Fintype.card ι : ℝ) + ((d : ℝ) + 2) ^ 2 + 1) ≤ Real.log ‖φ (s * t a)‖ ∧
        ∀ a', Real.log ‖φ (s * t a')‖ ≤ H + ((Fintype.card ι : ℝ) + ((d : ℝ) + 2) ^ 2 + 1) := by
  set C : ℝ := (Fintype.card ι : ℝ) + ((d : ℝ) + 2) ^ 2 + 1 with hC
  obtain ⟨a₀, ha₀⟩ : ∃ a, t a ≠ 0 := Function.ne_iff.mp ht
  have : Nonempty ι := ⟨a₀⟩
  set u : ι → L := (t a₀)⁻¹ • t with hu
  have hua : ∀ a, u a = t a * (t a₀)⁻¹ := fun a => by simp [hu, mul_comm]
  have hu0 : u a₀ = 1 := by rw [hua, mul_inv_cancel₀ ha₀]
  have w235109 : u ≠ 0 := fun h => by simpa [hu0] using congrFun h a₀
  set h := logHeight t with hh
  have w463900 : logHeight u = h := logHeight_smul_eq_logHeight t (inv_ne_zero ha₀)
  have w767044 : 0 ≤ h := Real.log_nonneg (one_le_mulHeight t)
  have w527116 : mulHeight u = Real.exp h := by
    rw [← w463900, logHeight_eq_log_mulHeight, Real.exp_log (mulHeight_pos u)]
  have hden : ∀ a, ∃ k : ℕ, k ≠ 0 ∧ (k : ℝ) ≤ mulHeight u ∧ IsIntegral ℤ ((k : L) * u a) := by
    intro a
    obtain ⟨k, hk, hkle, hki⟩ := NumberField.exists_nat_le_mulHeight₁ (u a)
    refine ⟨k, hk, hkle.trans ?_, hki⟩
    rw [mulHeight₁_eq_mulHeight]
    have := mulHeight_comp_le ![a, a₀] u
    convert this using 2
    ext i
    fin_cases i <;> simp [hu0]
  choose k w532320 hkle w778764 using hden
  set n : ℕ := ∏ a, k a with hn
  have w143865 : n ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => w532320 a
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero w143865
  have hnle : (n : ℝ) ≤ Real.exp (Fintype.card ι * h) := by
    rw [hn, Nat.cast_prod]
    calc ∏ a, (k a : ℝ) ≤ ∏ _a : ι, mulHeight u :=
          by gcongr with a; exact hkle a
      _ = Real.exp (Fintype.card ι * h) := by
          rw [Finset.prod_const, Finset.card_univ, w527116, ← Real.exp_nat_mul]
  have w603886 : ∀ a, IsIntegral ℤ ((n : L) * u a) := by
    intro a
    have hsplit : (n : L) = ((∏ b ∈ Finset.univ.erase a, k b : ℕ) : L) * k a := by
      rw [hn, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
    rw [hsplit, mul_assoc]
    exact (isIntegral_natCast _).mul (w778764 a)
  have hbdd : ∀ w : InfinitePlace L, BddAbove (Set.range fun a => w (u a)) :=
    fun w => (Set.finite_range _).bddAbove
  have hM1 : ∀ w : InfinitePlace L, 1 ≤ ⨆ a, w (u a) := fun w => by
    simpa [hu0] using le_ciSup (hbdd w) a₀
  have w625586 : ∀ w : InfinitePlace L, (⨆ a, w (u a)) ≤ mulHeight u := by
    intro w
    rw [NumberField.mulHeight_eq w235109]
    have hfin : 1 ≤ ∏ᶠ v : FinitePlace L, ⨆ i, v (u i) := one_le_finprod fun v => by
      simpa [hu0] using le_ciSup (Set.finite_range fun i => v (u i)).bddAbove a₀
    have hinf : (⨆ a, w (u a)) ≤ ∏ v : InfinitePlace L, (⨆ i, v (u i)) ^ v.mult := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      calc (⨆ a, w (u a)) ≤ (⨆ a, w (u a)) ^ w.mult := le_self_pow₀ (hM1 w) w.mult_ne_zero
        _ ≤ _ := le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (hM1 w)) _)
              (Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hM1 v))
    calc _ ≤ _ := hinf
      _ ≤ _ := le_mul_of_one_le_right
        (Finset.prod_nonneg fun v _ => pow_nonneg (zero_le_one.trans (hM1 v)) _) hfin
  obtain ⟨θ, hθ, w511358⟩ := w380968 (L := L)
  set D : ℝ := |(discr L : ℝ)| with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  set m := finrank ℚ L with hm
  set β : ℝ := 2 ^ m * Real.sqrt D + 2 with hβ
  have w907545 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.2 hD1
  have w195375 : 1 ≤ β := by
    have : (0 : ℝ) ≤ 2 ^ m * Real.sqrt D := by positivity
    linarith
  set T : InfinitePlace L → ℝ := fun w => Real.exp H / ⨆ a, w (u a) with hT
  have w735590 : ∀ w, 0 < T w := fun w => div_pos (Real.exp_pos _) (by linarith [hM1 w])
  let x : mixedSpace L := (fun w => T w.1, fun w => (T w.1 : ℂ))
  have hxw : ∀ w, normAtPlace w x = T w := by
    intro w
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]; exact Real.norm_of_nonneg (w735590 w).le
    · rw [normAtPlace_apply_of_isComplex hw]; exact Complex.norm_of_nonneg (w735590 w).le
  obtain ⟨p, hp⟩ := w409602 θ hθ w195375 (fun w => w511358 w) n w143865 x
  set r : L := (n : L) * p with hr
  have hE : 2 * ((n : ℝ) * m * β ^ m) ≤ Real.exp (H - h) := by
    have w155656 : 0 < m := Module.finrank_pos
    have w424745 : (m : ℝ) ≤ d := by exact_mod_cast hd
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast w155656
    have w727569 : 0 ≤ Real.log D := Real.log_nonneg hD1
    have w869705 : 0 < β := by linarith
    have w054397 : β ≤ 2 ^ (d + 2) * Real.sqrt D := by
      have w271595 : (2 : ℝ) ^ m ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
      have h4 : (2 : ℝ) ^ (d + 2) = 4 * 2 ^ d := by ring
      have w477685 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
      rw [hβ, h4]
      nlinarith [mul_le_mul_of_nonneg_right w271595 (zero_le_one.trans w907545)]
    have w331395 : Real.log β ≤ (d + 2) + Real.log D / 2 := by
      calc Real.log β ≤ Real.log (2 ^ (d + 2) * Real.sqrt D) := Real.log_le_log w869705 w054397
        _ = (d + 2) * Real.log 2 + Real.log D / 2 := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt
            (by linarith)]
          push_cast; ring
        _ ≤ (d + 2) + Real.log D / 2 := by
          have := Real.log_two_lt_d9
          have : (0 : ℝ) ≤ d := by positivity
          nlinarith
    have w885282 : 0 ≤ Real.log β := Real.log_nonneg w195375
    have w555781 : Real.log n ≤ Fintype.card ι * h := by
      calc Real.log n ≤ Real.log (Real.exp (Fintype.card ι * h)) := Real.log_le_log hnpos hnle
        _ = _ := Real.log_exp _
    have w496657 : Real.log m ≤ d := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)
      linarith
    have hQ : 0 < 2 * ((n : ℝ) * m * β ^ m) := by positivity
    have w119461 : Real.log (2 * ((n : ℝ) * m * β ^ m)) =
        Real.log 2 + (Real.log n + Real.log m + m * Real.log β) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have w265939 : m * Real.log β ≤ d * ((d + 2) + Real.log D / 2) :=
      mul_le_mul w424745 w331395 w885282 (by positivity)
    have hcard : (0 : ℝ) ≤ Fintype.card ι := by positivity
    have w837062 : C * (h + Real.log D + 1) ≤ H := hH
    have w036682 : Real.log (2 * ((n : ℝ) * m * β ^ m)) ≤ H - h := by
      rw [w119461]
      have := Real.log_two_lt_d9
      have w579870 : (0 : ℝ) ≤ d := by positivity
      rw [hC] at w837062
      nlinarith [mul_nonneg hcard w767044, mul_nonneg hcard w727569,
        mul_nonneg (sq_nonneg ((d : ℝ) + 2)) w767044, mul_nonneg (sq_nonneg ((d : ℝ) + 2)) w727569,
        mul_nonneg w579870 w727569]
    calc 2 * ((n : ℝ) * m * β ^ m) = Real.exp (Real.log (2 * ((n : ℝ) * m * β ^ m))) :=
          (Real.exp_log hQ).symm
      _ ≤ Real.exp (H - h) := Real.exp_le_exp.2 w036682
  have w307376 : ∀ w, Real.exp (H - h) ≤ T w := by
    intro w
    rw [Real.exp_sub, ← w527116]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [hM1 w]) (w625586 w)
  have w337904 : ∀ w : InfinitePlace L, T w / 2 ≤ w r ∧ w r ≤ 3 / 2 * T w := by
    intro w
    have h1 := hp w
    have h2 : normAtPlace w (mixedEmbedding L r) ≤
        normAtPlace w (mixedEmbedding L r - x) + normAtPlace w x := by
      simpa using normAtPlace_add_le w (mixedEmbedding L r - x) x
    have h3 : normAtPlace w x ≤
        normAtPlace w (mixedEmbedding L r - x) + normAtPlace w (mixedEmbedding L r) := by
      have := normAtPlace_add_le w (-(mixedEmbedding L r - x)) (mixedEmbedding L r)
      rw [normAtPlace_neg] at this
      simpa using this
    rw [normAtPlace_apply] at h2 h3
    rw [hxw] at h2 h3
    have := w307376 w
    constructor <;> nlinarith
  have w821773 : 1 ≤ C := by
    have : (0 : ℝ) ≤ Fintype.card ι + ((d : ℝ) + 2) ^ 2 := by positivity
    rw [hC]; linarith
  have w615430 : 0 ≤ H := by
    have : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by rw [← hD]; exact hD1)
    exact le_trans (mul_nonneg (by linarith) (by linarith)) hH
  have hr0 : r ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace L) := inferInstance
    intro h0
    have := (w337904 w).1
    rw [h0, map_zero] at this
    linarith [w735590 w]
  refine ⟨r * (t a₀)⁻¹, mul_ne_zero hr0 (inv_ne_zero ha₀), fun a => ?_, fun φ => ?_⟩
  · have : r * (t a₀)⁻¹ * t a = (p : L) * ((n : L) * u a) := by rw [hua, hr]; ring
    rw [this]
    exact p.isIntegral_coe.mul (w603886 a)
  · set w := InfinitePlace.mk φ with hw
    have hφ : ∀ a, ‖φ (r * (t a₀)⁻¹ * t a)‖ = w r * w (u a) := by
      intro a
      have : r * (t a₀)⁻¹ * t a = r * u a := by rw [hua]; ring
      rw [this, ← map_mul, hw, InfinitePlace.apply]
    have w646646 : (⨆ a, w (u a)) ≠ 0 := by linarith [hM1 w]
    have hwr : 0 ≤ w r := by linarith [(w337904 w).1, w735590 w]
    obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a => w (u a))
    refine ⟨a, ?_, fun a' => ?_⟩
    · rw [hφ]
      rw [ha]
      have w800715 : Real.exp H / 2 ≤ w r * ⨆ a, w (u a) := by
        calc Real.exp H / 2 = T w / 2 * ⨆ a, w (u a) := by rw [hT]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (w337904 w).1 (by linarith [hM1 w])
      calc H - C ≤ H - Real.log 2 := by linarith [Real.log_two_lt_d9]
        _ = Real.log (Real.exp H / 2) := by
          rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
        _ ≤ _ := Real.log_le_log (by positivity) w800715
    · rw [hφ]
      have w974735 : w r * w (u a') ≤ 3 / 2 * Real.exp H := by
        calc w r * w (u a') ≤ (3 / 2 * T w) * ⨆ a, w (u a) :=
              mul_le_mul (w337904 w).2 (le_ciSup (hbdd w) a') (by positivity)
                (by linarith [w735590 w])
          _ = 3 / 2 * Real.exp H := by rw [hT]; field_simp
      rcases (mul_nonneg hwr (by positivity) : 0 ≤ w r * w (u a')).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; linarith
      · calc Real.log (w r * w (u a')) ≤ Real.log (3 / 2 * Real.exp H) := Real.log_le_log h0 w974735
          _ = Real.log (3 / 2) + H := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ H + C := by linarith [w280772]

private def w996650 (N : ℕ) : ℕ := N + (N + 2) * (N + 2) + 1

private lemma w481244 : Computable w996650 := by
  refine Primrec.to_comp ?_
  unfold w996650
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id
    (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))) (Primrec.const 1)

public theorem w034875 : w807728 := by
  refine ⟨w996650, w481244, ?_⟩
  intro N d ι _ w490760 w840964 L _ _ hd t ht H hH
  have hCF : (Fintype.card ι : ℝ) + ((d : ℝ) + 2) ^ 2 + 1 ≤ (w996650 N : ℝ) := by
    have h1 : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast w840964
    have h2 : (d : ℝ) ≤ N := by exact_mod_cast w490760
    have h0 : (0 : ℝ) ≤ d := d.cast_nonneg
    rw [w996650]
    push_cast
    nlinarith
  have hX : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
    have h1 : 0 ≤ logHeight t := Real.log_nonneg (one_le_mulHeight t)
    have h2 : 0 ≤ Real.log |(discr L : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
    linarith
  obtain ⟨s, hs, hint, hφ⟩ :=
    w238755 d ι hd t ht H ((mul_le_mul_of_nonneg_right hCF hX).trans hH)
  refine ⟨s, hs, hint, fun φ => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hφ φ
  exact ⟨a, by linarith, fun a' => by linarith [ha' a']⟩

end w439130.w611278
