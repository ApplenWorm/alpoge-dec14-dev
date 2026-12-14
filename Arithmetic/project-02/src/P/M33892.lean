module
public import P.M88690
import P.M00253
import P.M94214
import P.M44843

@[expose] public section

noncomputable section
namespace w387988.w430892.w698835.v861911
open NumberField Height Module MvPolynomial w439130.V.w618655

private lemma w795075 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma w671962 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have w094685 : q = -1 := by linear_combination h0
      simp [w094685] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma w842301 {F : Type} [Field F] {r : ℕ} (abv : AbsoluteValue F ℝ) (x : Fin (r + 1) → F)
    (o : Fin (r + 1)) (hxo : x o = 1) : ∃ b, x b ≠ 0 ∧ ∀ l, abv (x l) ≤ abv (x b) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => abv (x l)) Finset.univ_nonempty
  refine ⟨b, fun h0 => ?_, fun l => hb l (Finset.mem_univ _)⟩
  have h1 := hb o (Finset.mem_univ _)
  rw [hxo, map_one, h0, map_zero] at h1
  linarith

private lemma w357706 {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (i : ι) :
    a i ≤ Real.exp (∑ j, Real.posLog (a j)) := by
  have hs : Real.posLog (a i) ≤ ∑ j, Real.posLog (a j) :=
    Finset.single_le_sum (f := fun j => Real.posLog (a j)) (fun j _ => Real.posLog_nonneg) (Finset.mem_univ i)
  rcases (ha i).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc a i = Real.exp (Real.log (a i)) := (Real.exp_log h).symm
      _ ≤ Real.exp (∑ j, Real.posLog (a j)) :=
        Real.exp_le_exp.2 ((le_max_right 0 (Real.log (a i))).trans hs)

private lemma w549380 {F : Type} [Field F] [NumberField F] (z : F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, Real.posLog (w z) = 0) :
    logHeight₁ z = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) + ∑ w ∈ S, Real.posLog (w z) := by
  rw [NumberField.logHeight₁_eq, finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
    by_contra h'
    exact hw (h w h'))]

private lemma w043107 {F : Type} [Field F] [NumberField F] (z : F) : 0 ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq]
  exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
    (finsum_nonneg fun w => Real.posLog_nonneg)

private lemma w167424 {F : Type} [Field F] [NumberField F] (z : F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, Real.posLog (w z) = 0) :
    ∑ w ∈ S, Real.posLog (w z) ≤ logHeight₁ z := by
  rw [w549380 z S h]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v z) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  linarith

private lemma w022495 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (c : ι → F)
    (S : Finset (FinitePlace F)) (h : ∀ w ∉ S, ∀ j, Real.posLog (w (c j)) = 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) + ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) =
      ∑ j, logHeight₁ (c j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (w549380 _ _ fun w hw => h w hw j).symm

private lemma w190417 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (c : ι → F) (hc : ∀ j, c j ≠ 0) (V : Finset (FinitePlace F)) (D : FinitePlace F → Prop)
    (inst : DecidablePred D) (hD : ∀ w, D w → w ∈ V ∨ ∃ j, w (c j) ≠ 1) :
    ∑ᶠ w : FinitePlace F, @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 ≤
      ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + 2 * ∑ j, logHeight₁ (c j) := by
  classical
  have hE : (⋃ j, (Function.support (fun w : FinitePlace F => Real.posLog (w (c j))) ∪
      Function.support (fun w : FinitePlace F => Real.posLog (w (c j)⁻¹)))).Finite :=
    Set.finite_iUnion fun j => (w387988.w607049.w618655.v803488.w257126 _).union
      (w387988.w607049.w618655.v803488.w257126 _)
  set S := V ∪ hE.toFinset
  have hout : ∀ w ∉ S, w ∉ V ∧ ∀ j, Real.posLog (w (c j)) = 0 ∧ Real.posLog (w (c j)⁻¹) = 0 := by
    intro w hw
    refine ⟨fun h => hw (Finset.mem_union_left _ h), fun j => ?_⟩
    have h' : w ∉ hE.toFinset := fun h => hw (Finset.mem_union_right _ h)
    rw [Set.Finite.mem_toFinset] at h'
    simp only [Set.mem_iUnion, Set.mem_union, Function.mem_support, not_exists, not_or, not_not] at h'
    exact h' j
  have hN : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  set G : FinitePlace F → ℝ := fun w => (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
    ∑ j, (Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹)) with hG
  have w310810 : ∀ (j : ι) (w : FinitePlace F), 0 ≤ Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹) := fun _ _ =>
    add_nonneg Real.posLog_nonneg Real.posLog_nonneg
  have w167635 : ∀ w, @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 ≤ G w := by
    intro w
    have hsum := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w310810 j w
    by_cases w188873 : D w
    · rw [if_pos w188873]
      rcases hD w w188873 with hV | ⟨j, hj⟩
      · simp only [hG, if_pos hV]
        linarith
      · have hj' : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
            Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹) := by
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · have h1 : 1 < w (c j)⁻¹ := by
              rw [map_inv₀]
              exact (one_lt_inv₀ ((FinitePlace.pos_iff (w := w)).2 (hc j))).2 hlt
            have h2 := w387988.w607049.w618655.v803488.w659212 w h1
            have h3 : Real.log (w (c j)⁻¹) ≤ Real.posLog (w (c j)⁻¹) := le_max_right _ _
            have h4 : 0 ≤ Real.posLog (w (c j)) := Real.posLog_nonneg
            linarith
          · have h2 := w387988.w607049.w618655.v803488.w659212 w hgt
            have h3 : Real.log (w (c j)) ≤ Real.posLog (w (c j)) := le_max_right _ _
            have h4 : 0 ≤ Real.posLog (w (c j)⁻¹) := Real.posLog_nonneg
            linarith
        have hsj := Finset.single_le_sum (f := fun j => Real.posLog (w (c j)) + Real.posLog (w (c j)⁻¹))
          (fun j _ => w310810 j w) (Finset.mem_univ j)
        have hV0 : 0 ≤ (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
          split_ifs
          · exact hN w
          · exact le_rfl
        simp only [hG]
        linarith
    · rw [if_neg w188873]
      have hV0 : 0 ≤ (if w ∈ V then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact hN w
        · exact le_rfl
      simp only [hG]
      linarith
  have w909262 : ∀ w ∉ S, G w = 0 := by
    intro w hw
    obtain ⟨hwV, hj⟩ := hout w hw
    simp only [hG, if_neg hwV, zero_add]
    exact Finset.sum_eq_zero fun j _ => by rw [(hj j).1, (hj j).2, add_zero]
  have hnn : ∀ w, 0 ≤ @ite _ (D w) (inst w) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 := by
    intro w
    split_ifs
    · exact hN w
    · exact le_rfl
  rw [finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
    by_contra h'
    have h1 := w167635 w
    rw [w909262 w h'] at h1
    exact hw (le_antisymm h1 (hnn w)))]
  refine (Finset.sum_le_sum fun w _ => w167635 w).trans ?_
  simp only [hG]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.sum_comm, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add (w167424 _ S fun w hw => (hout w hw).2 j |>.1) ?_
  rw [← logHeight₁_inv (c j)]
  exact w167424 _ S fun w hw => (hout w hw).2 j |>.2

private lemma w952772 (r g n : ℕ) (hr : r + 1 ≤ g) (S : ℝ) :
    (((r : ℝ) + 1) * 2 ^ (g + 1) * Real.exp S ^ g) ^ n ≤ Real.exp (n * (2 * g + 1) + g * n * S) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2g : (2 : ℝ) ^ (g + 1) ≤ Real.exp ((g : ℝ) + 1) := by
    calc (2 : ℝ) ^ (g + 1) ≤ Real.exp 1 ^ (g + 1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((g : ℝ) + 1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hr1 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have w840286 : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr
  have h0 : ((r : ℝ) + 1) * 2 ^ (g + 1) ≤ Real.exp (2 * g + 1) := by
    calc ((r : ℝ) + 1) * 2 ^ (g + 1) ≤ Real.exp r * Real.exp ((g : ℝ) + 1) :=
          mul_le_mul hr1 h2g (by positivity) (Real.exp_pos _).le
      _ = Real.exp (r + (g + 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * g + 1) := Real.exp_le_exp.2 (by linarith)
  have hE : Real.exp (n * (2 * g + 1) + g * n * S) = (Real.exp (2 * g + 1) * Real.exp S ^ g) ^ n := by
    rw [← Real.exp_nat_mul S g, ← Real.exp_add, ← Real.exp_nat_mul]
    ring_nf
  rw [hE]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h0 (by positivity)) _

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : v861911 r p γ K)

private theorem w725992 (hq : ∀ i b l, v992012 g (X.q i b l)) {F : Type} [Field F]
    (abv : AbsoluteValue F ℝ) (c : γ → F) (x : Fin (r + 1) → F) (b : Fin (r + 1)) (hxb : x b ≠ 0)
    (hb : ∀ l, abv (x l) ≤ abv (x b)) (hΛ : ∀ l ∈ X.Λ b, x l ≠ 0) {M : ℝ} (hM : 1 ≤ M)
    (hcM : ∀ j, abv (c j) ≤ M) (y : Option X.T → F) (hy0 : y none ≠ 0)
    (w957165 : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)) → F)
    (w759487 : ∀ ε s, y s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) * w957165 (b, ε, φ)) :
    ∃ (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)), w957165 (b, ε, φ) ≠ 0 ∧ (∀ l, X.w823159 x b ε l ≠ 0) ∧
      (IsNonarchimedean abv → ∀ l ∉ X.Λ b, abv (X.w823159 x b ε l) = 1) ∧
      ∀ s, abv (y s) ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (w957165 (b, ε, φ)) ∧
        (IsNonarchimedean abv → abv (y s) ≤ M ^ (g * Fintype.card X.T) * abv (w957165 (b, ε, φ))) := by
  classical
  have w646646 : 0 ≤ M := zero_le_one.trans hM
  have w291390 : 0 < abv (x b) := abv.pos hxb
  have w502249 (l) : abv (w577403 x b l) ≤ 1 := by
    rw [w577403, map_div₀, div_le_one w291390]
    exact hb l
  choose ε hε using fun l => w671962 abv (w502249 l)
  have w984976 (l) (hl : l ∉ X.Λ b) :
      X.w823159 x b ε l = bif ε l then 1 + w577403 x b l else w577403 x b l := by
    unfold w823159
    cases h : ε l <;> simp [hl]
  have w659216 (l) : X.w823159 x b ε l ≠ 0 := by
    by_cases hl : l ∈ X.Λ b
    · have : X.w823159 x b ε l = w577403 x b l := by simp [w823159, hl]
      rw [this, w577403]
      exact div_ne_zero (hΛ l hl) hxb
    · rw [w984976 l hl]
      exact (hε l).1
  have hwt (l) : abv (X.w586339 x b ε l) ≤ 2 ∧ (IsNonarchimedean abv → abv (X.w586339 x b ε l) ≤ 1) := by
    by_cases hl : l ∈ X.Λ b
    · have : X.w586339 x b ε l = 1 := by simp [w586339, hl]
      rw [this, map_one]
      exact ⟨by norm_num, fun _ => le_rfl⟩
    · have : X.w586339 x b ε l = X.w823159 x b ε l := by simp [w586339, hl]
      rw [this, w984976 l hl]
      exact ⟨(hε l).2.1, fun hna => ((hε l).2.2 hna).le⟩
  have w734129 (i l) : abv (X.w112503 c x b i l) ≤ 2 ^ g * M ^ g ∧
      (IsNonarchimedean abv → abv (X.w112503 c x b i l) ≤ M ^ g) := by
    have hu : ∀ a, abv (Sum.elim c (w577403 x b) a) ≤ M := fun a => by
      rcases a with j | l
      · exact hcM j
      · exact (w502249 l).trans hM
    exact ⟨w387988.w607049.w782690.w908925 abv (hq i b l) _ hM hu, fun hna =>
      w387988.w607049.w782690.w843095 abv hna (hq i b l) _ hM hu⟩
  obtain ⟨φm, -, w584886⟩ :=
    Finset.exists_max_image Finset.univ (fun φ : X.T → Fin (r + 1) => abv (w957165 (b, ε, φ))) Finset.univ_nonempty
  have w671926 : 0 ≤ 2 ^ (g + 1) * M ^ g := mul_nonneg (by positivity) (pow_nonneg w646646 _)
  have w220495 (s : Option X.T) (φ : X.T → Fin (r + 1)) :
      abv (∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) ≤
          (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T ∧
        (IsNonarchimedean abv → abv (∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) ≤
          (M ^ g) ^ Fintype.card X.T) := by
    rw [map_prod]
    refine ⟨?_, fun hna => ?_⟩
    · calc ∏ t, abv (X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t))
            ≤ ∏ _t : X.T, 2 ^ (g + 1) * M ^ g := by
            refine Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) fun t _ => ?_
            rw [map_mul]
            calc _ ≤ 2 ^ g * M ^ g * 2 :=
                  mul_le_mul (w734129 _ _).1 (hwt _).1 (abv.nonneg _) (mul_nonneg (by positivity) (pow_nonneg w646646 _))
              _ = _ := by ring
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    · calc ∏ t, abv (X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t))
            ≤ ∏ _t : X.T, M ^ g := by
            refine Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) fun t _ => ?_
            rw [map_mul]
            calc _ ≤ M ^ g * 1 := mul_le_mul ((w734129 _ _).2 hna) ((hwt _).2 hna) (abv.nonneg _) (pow_nonneg w646646 _)
              _ = _ := mul_one _
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  have hbound (s : Option X.T) :
      abv (y s) ≤ (((r : ℝ) + 1) * 2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (w957165 (b, ε, φm)) ∧
        (IsNonarchimedean abv → abv (y s) ≤ M ^ (g * Fintype.card X.T) * abv (w957165 (b, ε, φm))) := by
    rw [w759487 ε s]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ φ : X.T → Fin (r + 1),
            abv ((∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) * w957165 (b, ε, φ)) :=
            abv.sum_le _ _
        _ ≤ ∑ _φ : X.T → Fin (r + 1), (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T * abv (w957165 (b, ε, φm)) := by
          refine Finset.sum_le_sum fun φ _ => ?_
          rw [map_mul]
          exact mul_le_mul (w220495 s φ).1 (w584886 φ (Finset.mem_univ _)) (abv.nonneg _) (pow_nonneg w671926 _)
        _ = ((r + 1 : ℕ) : ℝ) ^ Fintype.card X.T * (2 ^ (g + 1) * M ^ g) ^ Fintype.card X.T *
              abv (w957165 (b, ε, φm)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, mul_assoc]
        _ = _ := by
          push_cast
          simp only [mul_pow]
          ring
    · refine w795075 hna _ _ (mul_nonneg (pow_nonneg w646646 _) (abv.nonneg _))
        fun φ _ => ?_
      rw [map_mul, pow_mul]
      exact mul_le_mul ((w220495 s φ).2 hna) (w584886 φ (Finset.mem_univ _)) (abv.nonneg _)
        (pow_nonneg (pow_nonneg w646646 _) _)
  have w173450 : w957165 (b, ε, φm) ≠ 0 := by
    intro h0
    have h1 := (hbound none).1
    rw [h0, map_zero, mul_zero] at h1
    exact hy0 (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  have w828628 : IsNonarchimedean abv → ∀ l ∉ X.Λ b, abv (X.w823159 x b ε l) = 1 := fun hna l hl => by
    rw [w984976 l hl]
    exact (hε l).2.2 hna
  exact ⟨ε, φm, w173450, w659216, w828628, hbound⟩

theorem w584027 {F : Type} [Field F] [NumberField F]
    (hcard : Fintype.card γ + r + p + 1 ≤ g) (hq : ∀ i b l, v992012 g (X.q i b l))
    (c : γ → F) (x : Fin (r + 1) → F) (hxo : x X.o = 1) (hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0)
    (hc : ∀ j : X.U, c j ≠ 0) (fs : Option X.T → F) (w596599 : fs none ≠ 0)
    (w957165 : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)) → F)
    (w759487 : ∀ b, x b ≠ 0 → ∀ ε s, fs s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) * (∏ j : X.U, c j) * w957165 (b, ε, φ))
    (V : Finset (FinitePlace F)) (hV : ∀ u ∉ V, w142145 X.Λ u x) :
    ∃ (a : InfinitePlace F → Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)))
      (w202979 : FinitePlace F → Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))),
      (∀ v, w957165 (a v) ≠ 0) ∧ (∀ w, w957165 (w202979 w) ≠ 0) ∧
      logHeight fs ≤ w439130.V.w449595 w957165 (fun β => X.w930586 c x β.1 β.2.1 β.2.2) a w202979 +
        (g + 3) ^ 3 * (finrank ℚ F : ℝ) + (g + 3) ^ 2 * ∑ j, logHeight₁ (c j) +
        ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) := by
  classical
  have hP : (∏ j : X.U, c j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hc j
  obtain ⟨y, hy⟩ : ∃ y : Option X.T → F, ∀ s, y s = (∏ j : X.U, c j)⁻¹ * fs s := ⟨_, fun _ => rfl⟩
  have w157985 : logHeight y = logHeight fs := by
    have : y = (∏ j : X.U, c j)⁻¹ • fs := funext fun s => by rw [hy]; rfl
    rw [this]
    exact logHeight_smul_eq_logHeight _ (inv_ne_zero hP)
  have hy0 : y none ≠ 0 := by
    rw [hy]
    exact mul_ne_zero (inv_ne_zero hP) w596599
  have w303391 : ∀ b, x b ≠ 0 → ∀ ε s, y s = ∑ φ : X.T → Fin (r + 1),
      (∏ t, X.w112503 c x b (X.J s t) (φ t) * X.w586339 x b ε (φ t)) * w957165 (b, ε, φ) := by
    intro b hb ε s
    rw [hy, w759487 b hb ε s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [show ∀ A B C : F, C⁻¹ * (A * C * B) = (C⁻¹ * C) * (A * B) from fun A B C => by ring,
      inv_mul_cancel₀ hP, one_mul]
  set n := Fintype.card X.T with hn
  have hnr : n ≤ r + 1 := by
    rw [hn, Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  have w840286 : r + 1 ≤ g := by omega
  have hA : ∀ v : InfinitePlace F, ∃ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      w957165 β ≠ 0 ∧ ∀ s, v (y s) ≤ Real.exp (n * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))) * v (w957165 β) := by
    intro v
    obtain ⟨b, hxb, hb⟩ := w842301 v.1 x X.o hxo
    obtain ⟨ε, φ, hj, -, -, w700477⟩ := w725992 X hq v.1 c x b hxb hb (hΛ b hxb)
      (M := Real.exp (∑ j, Real.posLog (v (c j))))
      (Real.one_le_exp (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
      (fun j => w357706 (fun j => v (c j)) (fun _ => apply_nonneg _ _) j) y hy0 w957165 (w303391 b hxb)
    refine ⟨(b, ε, φ), hj, fun s => (w700477 s).1.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (w952772 r g n w840286 _) (apply_nonneg _ _)
  have hB : ∀ w : FinitePlace F, ∃ β : Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1)),
      w957165 β ≠ 0 ∧ (∀ i, X.w930586 c x β.1 β.2.1 β.2.2 i ≠ 0) ∧
      ((∃ i, w (X.w930586 c x β.1 β.2.1 β.2.2 i) ≠ 1) → w ∈ V ∨ ∃ j : X.U, w (c j) ≠ 1) ∧
      ∀ s, w (y s) ≤ Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n) * w (w957165 β) := by
    intro w
    have hna : IsNonarchimedean w.1 := fun p q => FinitePlace.add_le w p q
    obtain ⟨b, hxb, hb, w632953⟩ : ∃ b, x b ≠ 0 ∧ (∀ l, w (x l) ≤ w (x b)) ∧ (w ∉ V → X.Λ b = ∅) := by
      by_cases hw : w ∈ V
      · obtain ⟨b, hxb, hb⟩ := w842301 w.1 x X.o hxo
        exact ⟨b, hxb, hb, fun h => (h hw).elim⟩
      · obtain ⟨o', ho', w151711, hmax⟩ := hV w hw
        exact ⟨o', w151711, hmax, fun _ => ho'⟩
    obtain ⟨ε, φ, hj, w713276, hunit, w700477⟩ := w725992 X hq w.1 c x b hxb hb (hΛ b hxb)
      (M := Real.exp (∑ j, Real.posLog (w (c j))))
      (Real.one_le_exp (Finset.sum_nonneg fun _ _ => Real.posLog_nonneg))
      (fun j => w357706 (fun j => w (c j)) (fun _ => apply_nonneg _ _) j) y hy0 w957165 (w303391 b hxb)
    refine ⟨(b, ε, φ), hj, fun i => ?_, fun ⟨i, hi⟩ => ?_, fun s => (w700477 s).2 hna⟩
    · rcases i with j | t
      · exact hc j
      · exact w713276 (φ t)
    · by_cases hw : w ∈ V
      · exact Or.inl hw
      · right
        rcases i with j | t
        · exact ⟨j, hi⟩
        · exact (hi (hunit hna (φ t) (by rw [w632953 hw]; exact Finset.notMem_empty _))).elim
  choose a ha using hA
  choose w202979 hbw using hB
  have hE : (⋃ j, Function.support (fun w : FinitePlace F => Real.posLog (w (c j)))).Finite :=
    Set.finite_iUnion fun j => w387988.w607049.w618655.v803488.w257126 _
  set S := hE.toFinset
  have hout : ∀ w ∉ S, ∀ j, Real.posLog (w (c j)) = 0 := by
    intro w hw j
    by_contra h
    exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_iUnion.2 ⟨j, h⟩))
  have w022392 : ∀ w ∉ S, ∑ j, Real.posLog (w (c j)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun j _ => hout w hw j
  have w452133 : (Function.mulSupport fun w : FinitePlace F =>
      Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n)).Finite := by
    refine (Set.Finite.subset (s := (S : Set (FinitePlace F))) (Finset.finite_toSet S)) fun w hw => ?_
    by_contra h
    apply hw
    simp only [w022392 w h, Real.exp_zero, one_pow]
  have w453131 : ∀ (ψ : AbsoluteValue F ℝ), 0 ≤ ∑ j, Real.posLog (ψ (c j)) := fun _ =>
    Finset.sum_nonneg fun _ _ => Real.posLog_nonneg
  have w572634 := w387988.w430892.w782690.w714941 y none hy0 w957165
    (fun β => X.w930586 c x β.1 β.2.1 β.2.2) a w202979 (fun v => (ha v).1) (fun w => (hbw w).1)
    (fun w t => (hbw w).2.1 t)
    (fun v : InfinitePlace F => Real.exp (n * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))))
    (fun v => Real.one_le_exp (add_nonneg (by positivity) (mul_nonneg (by positivity) (w453131 v.1))))
    (fun v i => (ha v).2 i)
    (fun w : FinitePlace F => Real.exp (∑ j, Real.posLog (w (c j))) ^ (g * n))
    (fun w => one_le_pow₀ (Real.one_le_exp (w453131 w.1))) w452133 (fun w i => (hbw w).2.2.2 i)
  beta_reduce at w572634
  simp only [Real.log_exp, Real.log_pow] at w572634
  have hC := w190417 (fun j : X.U => c j) hc V
    (fun w => ∃ t, w (X.w930586 c x (w202979 w).1 (w202979 w).2.1 (w202979 w).2.2 t) ≠ 1) (fun _ => Classical.propDecidable _)
    (fun w hw => (hbw w).2.2.1 hw)
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w666939 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((n : ℝ) * (2 * g + 1) + g * n * ∑ j, Real.posLog (v (c j))) =
      (n : ℝ) * (2 * g + 1) * finrank ℚ F +
        g * n * ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) := by
    rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w734527 : ∑ᶠ w : FinitePlace F, ((g * n : ℕ) : ℝ) * ∑ j, Real.posLog (w (c j)) =
      g * n * ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ (fun w hw => by
      by_contra h
      exact hw (by simp only [w022392 w h, mul_zero])), ← Finset.mul_sum]
    push_cast
    ring
  have hX := w022495 c S hout
  have hU : ∑ j : X.U, logHeight₁ (c j) ≤ ∑ j, logHeight₁ (c j) := by
    rw [Finset.sum_coe_sort X.U (fun j => logHeight₁ (c j))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => w043107 _
  have hng : (n : ℝ) ≤ g := by exact_mod_cast hnr.trans (by omega : r + 1 ≤ g)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w152520 : 0 ≤ ∑ j, logHeight₁ (c j) := Finset.sum_nonneg fun j _ => w043107 _
  have e1 : (n : ℝ) * (2 * g + 1) * finrank ℚ F ≤ (g + 3) ^ 3 * finrank ℚ F := by
    refine mul_le_mul_of_nonneg_right ?_ w579870
    have h1 : (n : ℝ) * (2 * g + 1) ≤ g * (2 * g + 1) := mul_le_mul_of_nonneg_right hng (by positivity)
    nlinarith [mul_nonneg hg0 (sq_nonneg (g : ℝ))]
  have e2 : (g : ℝ) * n * ∑ j, logHeight₁ (c j) + 2 * ∑ j, logHeight₁ (c j) ≤
      (g + 3) ^ 2 * ∑ j, logHeight₁ (c j) := by
    have h1 : (g : ℝ) * n ≤ g * g := mul_le_mul_of_nonneg_left hng hg0
    have h2 : (g : ℝ) * n + 2 ≤ (g + 3) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 w152520
    linarith
  have w694113 : (g : ℝ) * n * ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.posLog (v (c j)) +
      g * n * ∑ w ∈ S, ∑ j, Real.posLog (w (c j)) = g * n * ∑ j, logHeight₁ (c j) := by
    rw [← hX]
    ring
  rw [← w157985]
  refine ⟨a, w202979, fun v => (ha v).1, fun w => (hbw w).1, ?_⟩
  rw [w666939, w734527] at w572634
  linarith

end w387988.w430892.w698835.v861911
