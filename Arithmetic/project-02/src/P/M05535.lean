import P.M01964

noncomputable section

namespace w439130.w893729.v010040

open Module NumberField w848704 MvPolynomial
open scoped Classical

theorem w817755 {s : ℕ} (x y : Fin s → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ Real.exp c * max 1 (⨆ j, y j)) :
    Real.log (max 1 (⨆ i, x i)) ≤ Real.log (max 1 (⨆ j, y j)) + c := by
  have hM : 1 ≤ max 1 (⨆ j, y j) := le_max_left _ _
  have w646646 : 0 < max 1 (⨆ j, y j) := lt_of_lt_of_le one_pos hM
  have he := Real.one_le_exp hc
  have h1 : 1 ≤ Real.exp c * max 1 (⨆ j, y j) := by nlinarith
  have hle : max 1 (⨆ i, x i) ≤ Real.exp c * max 1 (⨆ j, y j) :=
    max_le h1 (Real.iSup_le h (by linarith))
  calc Real.log (max 1 (⨆ i, x i)) ≤ Real.log (Real.exp c * max 1 (⨆ j, y j)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = _ := by rw [Real.log_mul (Real.exp_pos c).ne' w646646.ne', Real.log_exp]; ring

theorem w738357 : w843903 := by
  intro w459411 w226473 w175482 d s
  obtain ⟨w450218, w759814, hCB⟩ := w175482 d s
  refine ⟨w450218 + 1, by linarith, ?_⟩
  intro F _ _ _ hd b r u η hη hP hM a
  obtain ⟨S, w956764, w393154⟩ := hCB F hd b hP
  obtain ⟨P⟩ := w459411.w473136 F
  obtain ⟨w736239, w322555⟩ := w459411.w023846 F P
  have w700286 : 0 ≤ v341924 F := (w459411.plain F).2.2.2.1
  obtain ⟨E, _, _, _, hFE, w512847⟩ :=
    (w459411.plain F).2.1 (Finset.univ.image b ∪ Finset.univ.image (u a))
  have w639603 : ∀ i, w231743 E (b i) := fun i => w512847 _ (by simp)
  have w281942 : ∀ i, w231743 E (u a i) := fun i => w512847 _ (by simp)
  obtain ⟨T, hT⟩ := w459411.ext E
  obtain ⟨w197264⟩ := w459411.below F E T hFE
  obtain ⟨-, w630177, w699611⟩ := w459411.sum E T (Fin s) (u a) w281942
  obtain ⟨-, w688720, w929023⟩ := w459411.sum E T (Fin s) b w639603
  simp only [Ext.v333875] at w699611 w929023
  obtain ⟨φ, hφ⟩ : ∃ φ : FinitePlace F → ℝ,
      ∀ l, φ l = P.w444202 l + (↑S : Set (FinitePlace F)).indicator v558972 l := ⟨_, fun l => rfl⟩
  have w435532 : ∀ l, 0 ≤ P.w444202 l := by
    intro l
    have hp := P.prime l
    have w675870 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have w493342 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 w675870
    have hle : 1 ≤ l (P.π l / P.p l) := by
      rw [map_div₀, le_div_iff₀ w493342, one_mul]; exact P.top l _ (P.lt l)
    exact Real.log_nonneg hle
  have w391875 : ∀ l, 0 ≤ v558972 l := fun l =>
    le_trans (Real.log_nonneg (by exact_mod_cast (P.prime l).one_lt.le)) (P.le l)
  have w018247 : ∀ l, 0 ≤ φ l := fun l => by
    rw [hφ]; exact add_nonneg (w435532 l) (Set.indicator_nonneg (fun l _ => w391875 l) l)
  have w486224 : (Function.support φ).Finite := by
    apply (w736239.union S.finite_toSet).subset
    intro l hl
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not, Finset.mem_coe] at hc
    apply hl
    rw [hφ, hc.1, Set.indicator_of_notMem (by simpa using hc.2)]
    simp
  have w732988 : ∑ᶠ l, φ l ≤ v341924 F + w450218 * (ht b + 1) := by
    rw [finsum_congr hφ, finsum_add_distrib w736239
      (S.finite_toSet.subset Set.support_indicator_subset), ← finsum_mem_def,
      finsum_mem_coe_finset]
    linarith
  have w890107 : (Function.support fun w => w197264.t w * φ (w197264.fin w)).Finite := by
    refine (w486224.preimage' fun l _ => w197264.fibre l).subset ?_
    intro w hw
    simp only [Set.mem_preimage, Function.mem_support] at hw ⊢
    intro h0
    exact hw (by rw [h0, mul_zero])
  have hinf : ∀ v : InfinitePlace E, Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      Real.log (max 1 (⨆ i, T.inf v (b i))) + η := by
    intro v
    obtain ⟨σ, hσ⟩ := hT.inf v
    apply w817755 _ _ η hη
    intro i
    have hs := ((hM.inf σ) a).1 i
    have e1 : T.inf v (u a i) = T.inf v (u a i / b i) * T.inf v (b i) := by
      rw [← AbsoluteValue.map_mul, div_mul_cancel₀ _ (hP.ne i)]
    have hle : T.inf v (b i) ≤ max 1 (⨆ j, T.inf v (b j)) :=
      le_trans (le_ciSup (f := fun j => T.inf v (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    rw [e1, hσ (u a i / b i)]
    calc ‖σ (u a i / b i)‖ * T.inf v (b i) ≤ Real.exp η * T.inf v (b i) :=
          mul_le_mul_of_nonneg_right hs (AbsoluteValue.nonneg _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos η).le
  have hfin : ∀ w : FinitePlace E, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      Real.log (max 1 (⨆ i, T.fin w (b i))) + w197264.t w * φ (w197264.fin w) := by
    intro w
    set l := w197264.fin w with hl
    have w038255 : 1 ≤ w197264.t w := w197264.pos w
    have w448920 : w652623 (T.fin w) l := ⟨hT.fin w, w197264.t w, by linarith, w197264.w427449 w⟩
    have hp := P.prime l
    have w675870 : ((P.p l : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have w493342 : 0 < l (P.p l) := NumberField.FinitePlace.pos_iff.2 w675870
    have w911415 : l (P.p l) < 1 := P.lt l
    have w567376 : l (P.π l) = Real.exp (-v558972 l) := P.size l
    have w452736 : P.π l ≠ 0 :=
      NumberField.FinitePlace.pos_iff.1 (by rw [w567376]; exact Real.exp_pos _)
    have w092302 : P.w444202 l = Real.log (l (P.π l)) - Real.log (l (P.p l)) := by
      unfold v185051.w444202
      rw [map_div₀, Real.log_div (by rw [w567376]; exact (Real.exp_pos _).ne') w493342.ne']
    have w534393 : T.fin w (P.p l : w687479) = l (P.p l) ^ w197264.t w := by
      rw [← w197264.w427449 w, up, map_natCast (algebraMap F w687479)]
    have hM1 : 1 ≤ max 1 (⨆ j, T.fin w (b j)) := le_max_left _ _
    have w774095 : ∀ i, T.fin w (b i) ≤ max 1 (⨆ j, T.fin w (b j)) := fun i =>
      le_trans (le_ciSup (f := fun j => T.fin w (b j)) (Set.finite_range _).bddAbove i)
        (le_max_right _ _)
    by_cases hS : l ∈ S
    · have w916524 : φ l = P.w444202 l + v558972 l := by
        rw [hφ, Set.indicator_of_mem (by simpa using hS)]
      rw [w916524]
      apply w817755 _ _ _
        (mul_nonneg (by linarith) (add_nonneg (w435532 l) (w391875 l)))
      intro i
      have w800729 := hM.fin (T.fin w) (hT.fin w) (P.p l) hp
        (by rw [w534393]; exact Real.rpow_lt_one w493342.le w911415 (by linarith))
      have hc := w800729.coord a i
      rw [AbsoluteValue.map_mul, w534393] at hc
      have w036682 : Real.exp (w197264.t w * (P.w444202 l + v558972 l)) * l (P.p l) ^ w197264.t w = 1 := by
        rw [Real.rpow_def_of_pos w493342, ← Real.exp_add, w092302, w567376, Real.log_exp, ← Real.exp_zero]
        congr 1
        ring
      calc T.fin w (u a i)
          = Real.exp (w197264.t w * (P.w444202 l + v558972 l)) * (l (P.p l) ^ w197264.t w * T.fin w (u a i)) := by
            rw [← mul_assoc, w036682, one_mul]
        _ ≤ Real.exp (w197264.t w * (P.w444202 l + v558972 l)) * T.fin w (b i) :=
            mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
        _ ≤ _ := mul_le_mul_of_nonneg_left (w774095 i) (Real.exp_pos _).le
    · have w916524 : φ l = P.w444202 l := by
        rw [hφ, Set.indicator_of_notMem (by simpa using hS), add_zero]
      rw [w916524]
      apply w817755 _ _ _ (mul_nonneg (by linarith) (w435532 l))
      intro i
      have hU := w226473 F P s r b u η (T.fin w) l hP hM w448920 (w393154 l hS (T.fin w) w448920) a i
      rw [w197264.w427449 w] at hU
      have hpos : 0 < l (P.π l / P.p l) :=
        NumberField.FinitePlace.pos_iff.2 (div_ne_zero w452736 w675870)
      have e2 : l (P.π l / P.p l) ^ w197264.t w = Real.exp (w197264.t w * P.w444202 l) := by
        rw [Real.rpow_def_of_pos hpos, v185051.w444202, mul_comm]
      calc T.fin w (u a i) ≤ Real.exp (w197264.t w * P.w444202 l) := hU.trans_eq e2
        _ ≤ _ := le_mul_of_one_le_right (Real.exp_pos _).le hM1
  have w098827 : ∑ v : InfinitePlace E, (v.mult : ℝ) = (finrank ℚ E : ℝ) := by
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq
  have w752375 : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (u a i))) ≤
      (finrank ℚ E : ℝ) * η +
        ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) := by
    calc _ ≤ ∑ v : InfinitePlace E,
          ((v.mult : ℝ) * Real.log (max 1 (⨆ i, T.inf v (b i))) + (v.mult : ℝ) * η) :=
          Finset.sum_le_sum fun v _ => by
            have h1 := hinf v
            have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
            nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, w098827]; ring
  have w495274 : ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (u a i))) ≤
      ∑ᶠ w, Real.log (max 1 (⨆ i, T.fin w (b i))) + ∑ᶠ w, w197264.t w * φ (w197264.fin w) := by
    rw [← finsum_add_distrib w688720 w890107]
    exact finsum_le_finsum w630177 (Function.HasFiniteSupport.fun_add w688720 w890107) hfin
  have hg0 : 0 ≤ ∑ᶠ w, w197264.t w * φ (w197264.fin w) :=
    finsum_nonneg fun w => mul_nonneg (by linarith [w197264.pos w]) (w018247 _)
  have hDF : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have w596599 := w197264.w424332 φ w486224
  have w854347 := mul_le_mul_of_nonneg_left w732988 hDE.le
  have hg1 : ∑ᶠ w, w197264.t w * φ (w197264.fin w) ≤ (finrank ℚ E : ℝ) * (v341924 F + w450218 * (ht b + 1)) := by
    nlinarith
  have key : (finrank ℚ E : ℝ) * ht (u a) ≤
      (finrank ℚ E : ℝ) * (η + ht b + (v341924 F + w450218 * (ht b + 1))) := by
    nlinarith
  have h2 := le_of_mul_le_mul_left key hDE
  nlinarith [mul_nonneg w759814 w700286]

end w439130.w893729.v010040
