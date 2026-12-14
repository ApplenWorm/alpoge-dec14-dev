import P.M91932

noncomputable section
namespace w439130.v861911.w071360
open Finset NumberField Height Module w313156 V V.v878938 V.v878938.w339702

theorem w848314 : w169627 := by
  intro w394650 w045833 S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => w394650 S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => w045833 S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu w917417 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => w544777 Λ x v p.1.1 p.1.2 with hm
  have w371883 : w495671 S Λ x v = logHeight m := rfl
  obtain ⟨T1, w857782⟩ := w267053 x
  obtain ⟨w074002, w944431⟩ := w267053 m
  obtain ⟨w561525, w828013⟩ := w267053 (fun k : S.Frame => S.w105166 lead x v k)
  set T := T1 ∪ w074002 ∪ w561525 with hT
  have w902941 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have w870312 : ∀ w ∉ T, w ∉ w074002 := fun w hw h2 => hw (by simp [hT, h2])
  have w599381 : ∀ w ∉ T, w ∉ w561525 := fun w hw h3 => hw (by simp [hT, h3])
  have w759487 : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have w573381 := h.2.2.1
    have w557112 : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [w573381, Matrix.one_apply]
    show w544777 Λ x v Sum.inl Sum.inl = 1
    rw [w544777, w557112, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, w355081, l', -, hlt⟩
    rw [w857782 w (w902941 w hw) l (hΛ l w355081)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [w857782 w (w902941 w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set w990159 : InfinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (a w))) with w353089
  set w003597 : FinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (b w))) with w607588
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.w794167 lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set w361913 : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with w810971
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    w142139 m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ w759487 T fun w hw i hi => w944431 w (w870312 w hw) i hi
  have hB : ∀ s, w485692 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    w142139 (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => w857782 w (w902941 w hw) l hl'
  have hF : w449595 (S.w105166 lead x v) (S.w794167 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w + ∑ w ∈ T, (w003597 w - ind w) := by
    rw [w449595]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra w738511
    apply hw
    have hu : ¬ ∃ t, w (S.w794167 lead x (b w) t) ≠ 1 := fun hu => hnone w w738511 (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [w828013 w (w599381 w w738511) (b w) (hb w).1, Real.log_one]
  have hC : w743146 S.β Λ x = ∑ w ∈ T, w361913 w := by
    rw [w743146]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra w738511
    apply hw
    simp only [hnone w w738511, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ w990159 w + ∑ s, M s w + c0 := by
    intro w
    have w281186 : 0 < w (S.w105166 lead x v (a w)) := w.1.pos (ha w).1
    have w931902 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have w094430 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [w759487, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have w728137 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => w931902 s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have w463900 := Real.log_le_log w094430 hle
    rw [Real.log_mul hK.ne' (mul_pos w728137 w281186).ne', Real.log_mul w728137.ne' w281186.ne',
      Real.log_prod (fun s _ => (w931902 s).ne'), ← mul_pow, Real.log_pow] at w463900
    simp only [hP, w353089, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ w003597 w + ∑ s, M' s w := by
    intro w
    have w281186 : 0 < w (S.w105166 lead x v (b w)) := w.1.pos (hb w).1
    have w931902 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have w094430 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [w759487, map_one]))
    have w728137 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => w931902 s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (b w)) :=
      Real.iSup_le (fun J => w917417 w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have w463900 := Real.log_le_log w094430 hle
    rw [Real.log_mul w728137.ne' w281186.ne', Real.log_prod (fun s _ => (w931902 s).ne')] at w463900
    simp only [hP', w607588, hM']
    linarith
  have hic : ∀ w, ind w ≤ w361913 w := by
    intro w
    simp only [hind, w810971]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * w990159 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, w098827,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (w003597 w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, w361913 w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((w003597 w - ind w) + ∑ s, M' s w + w361913 w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have w694113 : ∑ s, w485692 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [w371883, hH, hF, w694113, hC]
  linarith

end w439130.v861911.w071360
