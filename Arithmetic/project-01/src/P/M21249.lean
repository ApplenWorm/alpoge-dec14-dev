import P.M36312

noncomputable section
namespace w439130.w906888
open NumberField Module
open scoped nonZeroDivisors

section w991617
variable (F : Type) [Field F] [NumberField F]

private lemma w220405 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

private lemma w678574 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma w904142 : 0 ≤ w836812 F :=
  div_nonneg (Real.log_nonneg (w678574 F)) (Nat.cast_nonneg _)

private lemma w250581 :
    Real.exp (w740804 F) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * w836812 F) := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  unfold w740804 w640820
  rw [Real.exp_add, Real.exp_log (by positivity),
    show 2 * w836812 F = w836812 F + w836812 F by ring, Real.exp_add]
  ring

private lemma w116965 : 1 ≤ w740804 F := by
  have hd : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 :=
    one_le_pow₀ (Nat.one_le_cast.mpr finrank_pos)
  have he : 1 ≤ Real.exp (2 * w836812 F) :=
    Real.one_le_exp (by linarith [w904142 F])
  have w911673 : (6 : ℝ) ≤ Real.exp (w740804 F) := by
    rw [w250581]
    nlinarith
  by_contra h
  have := Real.exp_lt_exp.mpr (lt_of_not_ge h)
  linarith [Real.exp_one_lt_d9]

private lemma w825729 : w640820 F ≤ Real.exp (w740804 F) := by
  rw [w250581]
  unfold w640820
  have h1 : Real.exp (w836812 F) ≤ Real.exp (2 * w836812 F) :=
    Real.exp_le_exp.mpr (by linarith [w904142 F])
  have h2 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by positivity
  nlinarith [Real.exp_pos (w836812 F)]

private lemma w119756 : ∃ δ : 𝓞 F, δ ≠ 0 ∧ δ ∈ differentIdeal ℤ (𝓞 F) ∧
    house (δ : F) ≤ Real.exp (w740804 F) := by
  classical
  have w713276 : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  set I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ w713276 with hI
  set d := finrank ℚ F with w760176
  have hd : 0 < d := finrank_pos
  set D : ℝ := |(discr F : ℝ)| with w527052
  have hD : 1 ≤ D := w678574 F
  set t : ℝ := 3 * Real.exp (2 * w836812 F) with w467053
  have w846707 : 0 ≤ t := by positivity
  have htd : t ^ d = 3 ^ d * D ^ 2 := by
    have w579870 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h2 : (d : ℝ) * (2 * w836812 F) = Real.log (D ^ 2) := by
      rw [Real.log_pow]
      unfold w836812
      rw [← w760176, ← w527052]
      field_simp
      push_cast
      ring
    rw [w467053, mul_pow, ← Real.exp_nat_mul, h2, Real.exp_log (by positivity)]
  have hN : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = D := by
    rw [hI, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F]
    simp [w527052, Nat.cast_natAbs]
  have w062960 : mixedEmbedding.minkowskiBound F I ≤ ENNReal.ofReal (D * D * 2 ^ d) := by
    rw [mixedEmbedding.minkowskiBound,
      mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
      mixedEmbedding.volume_fundamentalDomain_latticeBasis, NumberField.mixedEmbedding.finrank,
      hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← w760176]
    gcongr
    calc _ ≤ (1 : ENNReal) * ((NNReal.sqrt ‖discr F‖₊ : NNReal) : ENNReal) := by
          gcongr
          exact pow_le_one₀ (by positivity) (ENNReal.inv_le_one.mpr (by norm_num))
      _ ≤ ENNReal.ofReal D := by
          rw [one_mul, ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  set w975862 : NNReal := ⟨t, w846707⟩ with w187204
  have hvol : ENNReal.ofReal (t ^ d) ≤
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => w975862) := by
    rw [mixedEmbedding.convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      ← w760176]
    calc ENNReal.ofReal (t ^ d) = ((w975862 : ENNReal) ^ d) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
          rfl
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)
  have hlt : mixedEmbedding.minkowskiBound F I <
      MeasureTheory.volume (mixedEmbedding.convexBodyLT F fun _ => w975862) := by
    refine lt_of_le_of_lt w062960 (lt_of_lt_of_le ?_ hvol)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), htd]
    have h23 : (2 : ℝ) ^ d < 3 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) hd.ne'
    have w750152 : 0 < D * D := by positivity
    nlinarith
  obtain ⟨a, ha, ha0, hlt'⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt F I hlt
  rw [hI, Units.val_mk0, FractionalIdeal.mem_coeIdeal] at ha
  obtain ⟨δ, hδ, rfl⟩ := ha
  refine ⟨δ, ?_, hδ, ?_⟩
  · rintro rfl
    simp at ha0
  · have h1 : house (algebraMap (𝓞 F) F δ) ≤ t := w220405 F fun w => (hlt' w).le
    refine h1.trans ?_
    rw [w250581, w467053]
    have w469865 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hd)
    nlinarith [Real.exp_pos (2 * w836812 F)]

private lemma w795113 : finrank ℚ F ≤ 2 ^ v436608 F :=
  (Nat.le_pow_clog one_lt_two _).trans
    (Nat.pow_le_pow_right (by norm_num) (by unfold v436608; omega))

private lemma w155573 : 2 ≤ v436608 F := by
  unfold v436608; omega

end w991617

section Bounds

private lemma w913789 {m n r g : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) (hr : r ≤ 9 * g) (hg : 2 ≤ g) :
    40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ (100 * n * g) ^ (n + 3) := by
  have h1 : (r + 1) ^ m ≤ (10 * g) ^ n :=
    (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) hm)
  have h2 : m ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hm 4
  have h3 : n ≤ (10 * n) ^ n := (by omega : n ≤ 10 * n).trans (Nat.le_self_pow (by omega) _)
  have h4 : (100 * n * g) ^ (n + 3) = (10 * g) ^ n * (10 * n) ^ n * (100 * n * g) ^ 3 := by
    rw [pow_add, show 100 * n * g = 10 * g * (10 * n) by ring, mul_pow]
  have h5 : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
  have w911673 : 400 * n ^ 4 * g ≤ n * (100 * n * g) ^ 3 := by
    calc 400 * n ^ 4 * g ≤ 1000000 * (n ^ 4 * g ^ 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) h5
      _ = n * (100 * n * g) ^ 3 := by ring
  rw [h4]
  calc 40 * m ^ 4 * (r + g) * (r + 1) ^ m ≤ 40 * n ^ 4 * (10 * g) * (10 * g) ^ n := by
        gcongr; omega
    _ = (10 * g) ^ n * (400 * n ^ 4 * g) := by ring
    _ ≤ (10 * g) ^ n * (n * (100 * n * g) ^ 3) := Nat.mul_le_mul_left _ w911673
    _ ≤ (10 * g) ^ n * ((10 * n) ^ n * (100 * n * g) ^ 3) := by gcongr
    _ = _ := by ring

private lemma w681702 {n g : ℕ} (hn : 1 ≤ n) (hg : 2 ≤ g) :
    2 * g + 3 ≤ (100 * n * g) ^ (n + 3) := by
  have h : 100 * g ≤ 100 * n * g := by nlinarith
  exact (by omega : 2 * g + 3 ≤ 100 * g).trans (h.trans (Nat.le_self_pow (by omega) _))

private lemma w034061 {m n : ℕ} {g X Λ : ℝ} (hm : m ≤ n) (hn : 1 ≤ n) (hg : 2 ≤ g)
    (hX : 1 ≤ X) (hΛ : Λ = 2 * 10 ^ 6 * g ^ 2 * X) :
    500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * g ^ 2 * X := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ 2 * n := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h1 : ((m : ℝ) + 1) ^ 5 ≤ 32 * (n : ℝ) ^ 5 := by
    calc ((m : ℝ) + 1) ^ 5 ≤ (2 * (n : ℝ)) ^ 5 := pow_le_pow_left₀ (by positivity) hm' 5
      _ = 32 * (n : ℝ) ^ 5 := by ring
  have hY : g ≤ g ^ 2 * X := by nlinarith
  have h2 : Λ + g ≤ (2 * 10 ^ 6 + 1) * (g ^ 2 * X) := by rw [hΛ]; nlinarith
  have h3 : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn' (by norm_num)
  have w597482 : 0 ≤ g ^ 2 * X := by positivity
  calc 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g)
      ≤ 500 * (32 * (n : ℝ) ^ 5) * ((2 * 10 ^ 6 + 1) * (g ^ 2 * X)) := by
        gcongr
        rw [hΛ]; positivity
    _ ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (g ^ 2 * X) := by
        nlinarith [mul_le_mul_of_nonneg_right h3 w597482,
          mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 6) w597482]
    _ = _ := by ring

end Bounds

section w662055
variable {F : Type} [Field F] [NumberField F]

private lemma w519980 {r m : ℕ} {s : Fin r → 𝓞 F} {ℓ H E H' E' : ℝ} (hH : H ≤ H') (hE : E ≤ E')
    (f : Nonempty (w579768 s m ℓ H E)) : Nonempty (w579768 s m ℓ H' E') := by
  obtain ⟨f⟩ := f
  refine ⟨⟨f.g, f.unit, f.adapted, f.rank, f.rank_inj, f.step,
    fun I => ⟨(f.w589762 I).1, (f.w589762 I).2.trans (Real.exp_le_exp.mpr hH)⟩, f.wt,
    fun I => (f.w569586 I).trans hH, fun I N => ?_, f.total.trans hE⟩⟩
  obtain ⟨c, h0, h1, h2, h3⟩ := f.shift I N
  exact ⟨c, h0, h1, h2, fun J => (h3 J).trans (by gcongr)⟩

end w662055

private lemma w837408 {F : Type} [Field F] {r k : ℕ} (hk : 0 < k) (s : Fin r → 𝓞 F)
    {ℓ B : ℝ} (hB : 0 ≤ B) (c : Finset (Fin r) → ℤ) (hc : w548576 ℓ c B) :
    ∃ c' : Finset (Fin (r * k)) → ℤ,
      v080867 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c' = v080867 s c ∧
        w548576 ℓ c' B := by
  classical
  let e : Fin r ↪ Fin (r * k) := ⟨fun i => finProdFinEquiv (i, ⟨0, hk⟩), fun i j h => by
    simpa using finProdFinEquiv.injective h⟩
  let g : Finset (Fin r) → Finset (Fin (r * k)) := fun J => J.map e
  have hg : Function.Injective g := Finset.map_injective e
  have he : ∀ i, s (finProdFinEquiv.symm (e i)).1 = s i := fun i => by
    change s (finProdFinEquiv.symm (finProdFinEquiv (i, ⟨0, hk⟩))).1 = s i
    rw [Equiv.symm_apply_apply]
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · unfold v080867
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨g, hg⟩)) fun J' _ hJ' => ?_,
      Finset.sum_map]
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp only [Function.Embedding.coeFn_mk, hg.extend_apply, w733528, Finset.empty_subset,
        ite_true, Finset.sdiff_empty, g, Finset.prod_map, he]
    · have h : ¬ ∃ J, g J = J' := fun ⟨J, w513829⟩ => hJ' (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, w513829⟩)
      simp [Function.extend_apply' _ _ _ h]
  · intro J'
    by_cases h : ∃ J, g J = J'
    · obtain ⟨J, rfl⟩ := h
      rw [hg.extend_apply]
      simpa [g] using hc J
    · rw [Function.extend_apply' _ _ _ h]
      simpa using hB


theorem w364831 : w500057 := by
  unfold w500057 w894115
  intro w877461 w914813 w782524 w465796 w418621 w944823 F _ _ n K hn
  obtain ⟨δ, w522544, w348522, w649866⟩ := w119756 F
  obtain ⟨θ, w534937, hθ⟩ := w465796 F δ w522544
  have hS := w116965 F
  have w425588 : house (θ : F) ≤ Real.exp (3 * w740804 F) := by
    have h1 := w825729 F
    calc house (θ : F) ≤ w640820 F * house (δ : F) ^ 2 := w534937
      _ ≤ Real.exp (w740804 F) * Real.exp (w740804 F) ^ 2 := by
          gcongr
          exact house_nonneg _
      _ = Real.exp (3 * w740804 F) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
  obtain ⟨r, s, i₁, i₂, v, ℓ, hr, hi, w401429, hoff, hP⟩ := w877461 F K θ w425588
  set g : ℕ := v436608 F with w697879
  have hg : 2 ≤ g := w155573 F
  have hg1 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : 0 ≤ Real.log ((K : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
  set X : ℝ := w740804 F + Real.log ((K : ℝ) + 1) with w591429
  have hX : 1 ≤ X := by linarith
  set Λ : ℝ := 2 * 10 ^ 6 * (g : ℝ) ^ 2 * X with w610340
  have w711106 : 0 ≤ (g : ℝ) ^ 2 * X := by positivity
  have w600442 : X ≤ Λ := by
    have h4 : (1 : ℝ) ≤ 2 * 10 ^ 6 * (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ X)]
  have w222472 : w740804 F ≤ Λ := by linarith
  have hsurj : Function.Surjective (v080867 s) := fun x => (hP.w215121.lift x).imp fun c hc => hc.1
  have hrel := w782524 F r s ℓ Λ δ hP w348522 (w649866.trans (Real.exp_le_exp.mpr w222472))
  have w792096 : ∀ i, ∃ P, w923389 2 (w576920 s P)
      (MvPolynomial.C δ * (MvPolynomial.X i : MvPolynomial (Fin r) (𝓞 F))) :=
    fun i => (hrel i).imp fun P h => h.1
  have hax := hθ r s i₁ v w401429 hsurj w792096
  have w431676 := fun m => w418621 F r m s i₁ i₂ ℓ Λ δ hP hi w522544 w649866 w792096 hax
  have w122429 : 0 ≤ ℓ := hP.size.1
  have w302672 : ℓ * r ≤ Λ := hP.size.2.1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Fin.pos i₁
  have w726492 : ℓ ≤ Λ := by nlinarith
  have hn1 : 1 ≤ n := hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w727210 : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn' (by norm_num)
  have hk : 0 < 4 * n := by omega
  have w922230 : 4 * n * Λ ≤ w618856 F n K := by
    unfold w618856
    rw [← w697879, ← w591429, w610340]
    nlinarith [mul_le_mul_of_nonneg_right w727210 w711106, mul_nonneg (Nat.cast_nonneg n) w711106]
  have w775326 : 2 * Λ ≤ w618856 F n K := by
    have : 0 ≤ Λ := by positivity
    nlinarith
  have hT : ((2 * g + 3 : ℕ) : ℝ) ≤ w213190 F n := by
    unfold w213190
    rw [← w697879]
    exact_mod_cast w681702 hn1 hg
  have w376869 : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp (w213190 F n) := by
    have hd : (finrank ℚ F : ℝ) ≤ 2 ^ g := by exact_mod_cast w795113 F
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have w462571 : (2 : ℝ) ^ (2 * g + 3) ≤ Real.exp ((2 * g + 3 : ℕ) : ℝ) := by
      rw [show ((2 * g + 3 : ℕ) : ℝ) = ((2 * g + 3 : ℕ) : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2 _
    calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ 8 * ((2 : ℝ) ^ g) ^ 2 := by gcongr
      _ = 2 ^ (2 * g + 3) := by ring
      _ ≤ _ := w462571.trans (Real.exp_le_exp.mpr hT)
  have w859452 : ∀ m, m ≤ n → Nonempty (w579768 (fun j : Fin (r * (4 * n)) =>
      s (finProdFinEquiv.symm j).1) m ℓ (w618856 F n K)
        (n ^ 5 * w740804 F + w213190 F n)) := by
    intro m hm
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    have w390114 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 5 :=
      (by linarith : (m : ℝ) ≤ m + 1).trans
        (le_self_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by norm_num))
    refine w519980 ?_ ?_
      (w944823 F r m (4 * n) (4 * m) s ℓ _ _ (by omega) (by omega) w122429 ?_ (w431676 m))
    · unfold w618856
      rw [← w697879, ← w591429]
      exact w034061 hm hn1 hg1 hX w610340
    · have h1 : (m : ℝ) ^ 5 * w740804 F ≤ (n : ℝ) ^ 5 * w740804 F := by
        gcongr
      have h2 : 40 * (m : ℝ) ^ 4 * (r + g) * (r + 1) ^ m ≤ w213190 F n := by
        unfold w213190
        rw [← w697879]
        exact_mod_cast w913789 hm hn1 hr hg
      linarith
    · have hA : 0 ≤ ((m : ℝ) + 1) ^ 5 * (Λ + g) := by positivity
      calc ℓ * m ≤ Λ * m := mul_le_mul_of_nonneg_right w726492 (Nat.cast_nonneg m)
        _ ≤ (Λ + g) * ((m : ℝ) + 1) ^ 5 :=
          mul_le_mul (by linarith) w390114 (Nat.cast_nonneg _) (by positivity)
        _ ≤ 500 * ((m : ℝ) + 1) ^ 5 * (Λ + g) := by nlinarith
  refine ⟨⟨r * (4 * n), ?_, fun j => s (finProdFinEquiv.symm j).1, ℓ, fun j => hP.w671160 _, ?_,
    fun j u hu => hoff _ u hu, ?_, fun m hm => Classical.choice (w859452 m hm)⟩⟩
  · calc r * (4 * n) ≤ 9 * g * (4 * n) := Nat.mul_le_mul_right _ hr
      _ = 36 * (n * g) := by ring
      _ ≤ 40 * (n * g) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 40 * n * g := by ring
  · refine ⟨w122429, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right w302672 (by positivity : (0 : ℝ) ≤ 4 * n)]
  · intro x
    obtain ⟨c, hc, w351557⟩ := w914813 F r s ℓ Λ hP x
    obtain ⟨c', hc', w053284⟩ := w837408 hk s
      (add_nonneg (mul_nonneg (by positivity) (house_nonneg _)) (Real.exp_pos _).le) c w351557
    refine ⟨c', hc'.trans hc, fun J => (w053284 J).trans ?_⟩
    have h0 := house_nonneg ((x : 𝓞 F) : F)
    have := Real.exp_le_exp.mpr w775326
    nlinarith [mul_le_mul_of_nonneg_right w376869 h0]

end w439130.w906888
