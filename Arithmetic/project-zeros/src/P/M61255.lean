module

public import P.M26907
public import P.M39691
public import P.M46463
public import P.M33625
public import P.M79877
public import P.M11702
public import P.M43692
public import P.M74081
public import P.M56903
public import P.M42764

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w017958

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w068136 (E : w541013 L) {m : ℕ} {s Λ : ℝ} (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ)
    (hA : 0 < (E.A : ℝ)) (w732630 : ∀ V j, 0 ≤ σ V j) (hσ : ∀ V j, σ V j ≤ ((m / 2 : ℕ) : ℝ) * Λ / E.P)
    (w786050 : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ E.A) (hs : ((m / 2 : ℕ) : ℝ) * Λ / E.P ≤ s)
    (w408410 : w354910.w662836 E.g m (E.w740982 (E.w409180 σ (m / 2)))) :
    E.w933530 m s (E.w409180 σ (m / 2)) := by
  classical
  have w573381 : ∀ τ j d, ((E.w409180 σ (m / 2) τ j d : ℝ≥0) : ℝ) =
      if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ d < m / 2 then σ (τ, j) d / (E.A : ℝ) else 0 := by
    intro τ j d
    unfold w541013.w409180
    split_ifs with h
    · exact Real.coe_toNNReal _ (div_nonneg (w732630 _ _) hA.le)
    · rfl
  refine ⟨fun τ j d => ?_, fun τ j d hd => ?_, fun τ j d => ?_, w408410, ?_⟩
  · rw [← NNReal.coe_le_coe, w573381, NNReal.coe_one]
    split_ifs
    · rw [div_le_one hA]
      exact (hσ _ _).trans w786050
    · norm_num
  · unfold w541013.w409180
    rw [if_neg]
    rintro ⟨-, -, h⟩
    have := Nat.div_le_self m 2
    omega
  · rw [w573381]
    split_ifs
    · rw [mul_div_cancel₀ _ hA.ne']
      exact (hσ _ _).trans hs
    · rw [mul_zero]
      exact ((w732630 (τ, j) d).trans (hσ _ _)).trans hs
  · refine ⟨fun τ j => if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) then m / 2 else 0, fun τ j => ?_,
      fun τ k μ => ?_, fun V => ?_⟩
    · dsimp only
      split_ifs
      · exact Nat.div_le_self m 2
      · exact Nat.zero_le _
    · unfold w541013.w740982 w541013.v500975
      dsimp only
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) ∧ k < m / 2
      · rw [if_pos (show k < (if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) then m / 2 else 0) by
          rw [if_pos ⟨hj.1, hj.2.1⟩]; exact hj.2.2)]
        have h1 : E.w409180 σ (m / 2) τ j k ≤ 1 := by
          rw [← NNReal.coe_le_coe, w573381, if_pos hj, NNReal.coe_one, div_le_one hA]
          exact (hσ _ _).trans w786050
        calc E.w409180 σ (m / 2) τ j k * (E.w317654 j).indicator 1 μ
            ≤ 1 * (E.w317654 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 bot_le
          _ = _ := one_mul _
      · have h0 : E.w409180 σ (m / 2) τ j k = 0 := by rw [← NNReal.coe_eq_zero, w573381, if_neg hj]
        rw [h0, zero_mul]
        exact bot_le
    · unfold w541013.w454603
      dsimp only
      calc ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = V),
            (if x.2 < E.w646443 ∧ E.w889942 (x.1, x.2) = (x.1, x.2) then m / 2 else 0)
          ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = V),
              (if x = V then m / 2 else 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxV := (Finset.mem_filter.1 hx).2
            split_ifs with h1 h2
            · exact le_refl _
            · exact absurd (by rw [← hxV]; exact h1.2.symm) h2
            · exact Nat.zero_le _
            · exact le_refl _
        _ ≤ m / 2 := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_refl _
            · exact Nat.zero_le _

theorem w470335 (E : w541013 L) {s : ℝ} {v : w541013.w556548 L} (hs : 0 ≤ s)
    (w573381 : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.w740982 v τ k μ : ℝ) ≤ s := by
  classical
  by_cases h : ∃ j ∈ Finset.range E.w646443, μ ∈ E.w317654 j
  · obtain ⟨j, hj, hμ⟩ := h
    have he : E.w740982 v τ k μ = v τ j k := by
      unfold w541013.w740982
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      · intro j' _ w713276
        have hn : μ ∉ E.w317654 j' := fun h' => w713276 (w541013.w777362.w528179.w845413 E h' hμ)
        rw [Set.indicator_of_notMem hn, mul_zero]
    rw [he]
    exact w573381 τ j k
  · push_neg at h
    have he : E.w740982 v τ k μ = 0 := by
      unfold w541013.w740982
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Set.indicator_of_notMem (h j hj), mul_zero]
    rw [he, NNReal.coe_zero, mul_zero]
    exact hs

end w920300.w017958

end

namespace w920300.w560429

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v384309 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ p : R.supp, (∀ k, (R.L' p).w323743 w231743.w246276 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q) ∧
    ∀ b : Fin w231743.I, ∃ v : w541013.w556548 L,
      (R.L' p).w933530 w231743.w246276 (w231743.w226739 p.1) v ∧
      (R.L' p).w328791 w231743.w246276 (w231743.w246276 / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).w740982 v) ∧
      (∀ τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).w740982 v τ j μ : ℝ) ≤ w231743.w226739 p.1) ∧
      ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
        haveI := w231743.w107780
        ((R.L' p).A : ℝ) * w850857 w231743.w246276 ((R.L' p).w740982 v) + (R.L' p).v167553 (R.w147888 p.1 p.2 b) -
            w231743.w226739 p.1 * w231743.x ^ (-8 : ℝ) / 2 ≤
          ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
            (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
              ((R.w120706 p.1).v885041 ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 v) w231743.q (X k))) := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨w151872, hI⟩ := w541013.index hH 1 k'
  obtain ⟨c₁, h₁⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := w017958.w800670 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := w017958.w957703 hH k' β₀ A a K₀ Q cH
  refine ⟨max (max w151872 c₁) (max c₂ c₃), fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  obtain ⟨x₂, hx₂⟩ := h₂ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  obtain ⟨x₃, hx₃⟩ := h₃ w402844 (le_trans (by omega) hc) w908345 w066321 c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun w231743 R hx p => ?_⟩
  have hx1 : x₁ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have w501123 : (1 : ℝ) ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨w332825, w480175, -, -, w223311, -, w930558, -, -, -, w735342, -⟩ := hx₁ w231743 R hx1
  obtain ⟨hm1, w677183, w671926, w864700, hpc⟩ := hx₂ w231743 R hx2 p
  have w034648 : (R.L' p).v364617 w151872 := w541013.v364617.mono (le_trans (by omega) hc) (R.w487660 p.1 p.2)
  have hmn : w231743.w246276 ≤ (R.L' p).sc.n := by exact_mod_cast w677183.trans (R.L' p).w941426
  have w293533 : 1 ≤ w231743.w246276 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (b : Fin w231743.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range ((R.L' p).w646443 + 1),
      ∑ k : {k : R.w558414 // R.w600635 k = b}, R.S k.1 ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤
        (w231743.w246276 : ℝ) / 2 := by
    intro b τ u
    calc _ = ∑ i ∈ Finset.range ((R.L' p).w646443 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
          R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P) :=
          Finset.sum_congr rfl fun i _ => (w317590.w173056 R.w600635 b
            (fun k => R.S k ((R.L' p).w196953 ^ i * τ) (u + i * Real.log (R.L' p).P))).symm
      _ ≤ _ := w480175 p b τ u
  have w646646 : (0 : ℝ) ≤ (w231743.w246276 : ℝ) / 2 := by positivity
  have w858944 : ∀ (k : R.w558414) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat w231743.a₀ (R.S k) τ j ≤ w231743.w246276 / 2 := by
    intro k τ j
    have h : ((R.L' p).flat w231743.a₀ (R.S k) τ j : ℝ) ≤ (w231743.w246276 : ℝ) / 2 :=
      w317590.w276304 (w332825 p (R.w600635 k)) w646646 (hM (R.w600635 k)) ⟨k, rfl⟩ τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).flat w231743.a₀ (R.S k) τ j : ℝ) * 2 ≤ w231743.w246276)
  have w604799 : ∀ k, (R.L' p).w323743 w231743.w246276 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q := fun k =>
    ⟨w293533, hmn, w677183, w541013.w481474.w680212 (R.L' p) (fun τ j => (w858944 k τ j).trans (Nat.div_le_self _ _)), w223311⟩
  refine ⟨w604799, fun b => ?_⟩
  have hh : 0 < w231743.h := lt_of_lt_of_le (pow_pos (by linarith [R.w472339]) _) R.w723118
  have ha₀ : 0 ≤ w231743.a₀ := by
    show 0 ≤ w231743.h * w231743.x
    exact mul_nonneg hh.le (by linarith)
  have w437587 : 0 ≤ 2 * w231743.a₀ := by linarith
  have hcard : (Fintype.card {k : R.w558414 // R.w600635 k = b} : ℝ) ≤ (R.L' p).Z ^ 1 := by
    rw [pow_one]
    exact le_trans (by exact_mod_cast Fintype.card_subtype_le _) w735342
  have hdisj : ∀ k k' : {k : R.w558414 // R.w600635 k = b}, k ≠ k' → ∀ τ j,
      (R.L' p).flat w231743.a₀ (R.S k.1) τ j = 0 ∨ (R.L' p).flat w231743.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' w058584 τ j
    by_cases h : (R.L' p).flat w231743.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (w317590.w146585 (w332825 p b) w058584 τ j h)
  have w730263 : ∀ k : {k : R.w558414 // R.w600635 k = b}, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ,
      (R.L' p).flat w231743.a₀ (R.S k.1) x.1 x.2 ≠ 0 → (R.L' p).flat w231743.a₀ (R.S k.1) y.1 y.2 ≠ 0 →
        (R.L' p).w889942 x = (R.L' p).w889942 y → x = y :=
    fun k x y hx hy ht => w541013.w283400 (w332825 p b) k hx hy ht
  have w020157 : ∀ V, (R.L' p).w454603
      (w541013.w755153 fun k : {k : R.w558414 // R.w600635 k = b} => (R.L' p).flat w231743.a₀ (R.S k.1)) V ≤
        w231743.w246276 / 2 := by
    intro V
    have h : ((R.L' p).w454603
        (w541013.w755153 fun k : {k : R.w558414 // R.w600635 k = b} => (R.L' p).flat w231743.a₀ (R.S k.1)) V : ℝ) ≤
          (w231743.w246276 : ℝ) / 2 := w317590.w233219 (w332825 p b) (hM b) V
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : ((R.L' p).w454603
      (w541013.w755153  fun k : {k : R.w558414 // R.w600635 k = b} => (R.L' p).flat w231743.a₀ (R.S k.1)) V : ℝ) * 2 ≤
        w231743.w246276)
  obtain ⟨σ, w732630, w040943, w408410, w918993, w137697⟩ := hI (R.L' p) w034648 (ι := {k : R.w558414 // R.w600635 k = b})
    (w231743.w246276 / 2) w231743.w246276 (w231743.w246276 / 2) (fun k => (R.L' p).flat w231743.a₀ (R.S k.1)) (2 * w231743.a₀) hcard hm1
    (Nat.div_le_self _ _) (Nat.div_le_self _ _) w677183 hmn (fun k τ j => w858944 k.1 τ j)
    (fun k τ j h => (hpc k.1 τ j h).1) hdisj w730263 w020157 (fun k τ j h => (hpc k.1 τ j h).2) w864700 w437587
  have hP : (0 : ℝ) < (R.L' p).P := by
    have h5 : 5 ≤ (R.L' p).P := (R.L' p).w982104
    exact_mod_cast (by omega : 0 < (R.L' p).P)
  have hs : ((w231743.w246276 / 2 : ℕ) : ℝ) * (2 * w231743.a₀) / (R.L' p).P ≤ w231743.w226739 p.1 := by
    have h2 : ((w231743.w246276 / 2 : ℕ) : ℝ) * 2 ≤ w231743.w246276 := by exact_mod_cast Nat.div_mul_le_self w231743.w246276 2
    show _ ≤ (w231743.w246276 : ℝ) * w231743.a₀ / (R.L' p).P
    rw [div_le_div_iff_of_pos_right hP]
    nlinarith
  have w089278 := w017958.w068136 (R.L' p) σ w671926 w732630 w040943 w864700 hs w408410
  refine ⟨(R.L' p).w409180 σ (w231743.w246276 / 2), w089278, w918993,
    w017958.w470335 (R.L' p) (le_trans (le_trans (w732630 (1, 0) 0) (w040943 _ _)) hs) w089278.2.2.1,
    fun X w698149 w073787 => ?_⟩
  haveI := w231743.w107780
  have w123109 : ∀ k, w369767 (X k) := by
    have h1 : w369767 fun o k => X k o := (w250976.1 w073787).1
    exact ((w834876 (E := X)).1 h1).1
  obtain ⟨w214124, w966046, -⟩ := w264918 (w778835 w231743.w.D w231743.q) (v724198.w307206 ())
  have w042653 : (R.L' p).w323743 w231743.w246276 ((R.L' p).w740982 ((R.L' p).w409180 σ (w231743.w246276 / 2))) w231743.q :=
    ⟨w293533, hmn, w677183, w408410, w223311⟩
  have w517307 : (R.L' p).w450967 w231743.w246276 (2 * (w231743.w246276 / 2)) w231743.q := by
    have h := ((w930558 p).1)
    refine ⟨h.1, le_trans ?_ h.2.1, h.2.2⟩
    gcongr
    · have h5 : 5 ≤ (R.L' p).P := (R.L' p).w982104
      exact_mod_cast (by omega : 1 ≤ (R.L' p).P)
    · exact Nat.mul_div_le w231743.w246276 2
  have hm := w137697 w231743.q w214124 w223311 w517307 (w930558 p).2.2.2 w966046
  have hl := hx₃ w231743 R hx3 p b σ w732630 w040943 w214124 w966046
  have hsum : (∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b),
      (R.w120706 p.1).b (R.ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k))) w231743.q (X k))
        ((R.w120706 p.1).v885041 ((R.L' p).A • R.ℛ.w293067 ((R.L' p).w740982 ((R.L' p).w409180 σ (w231743.w246276 / 2))) w231743.q (X k)))) =
      ∑ k : {k : R.w558414 // R.w600635 k = b},
        (R.L' p).S.b ((R.L' p).ℛ.w293067 ((R.L' p).v500975 ((R.L' p).flat w231743.a₀ (R.S k.1))) w231743.q w214124)
          ((R.L' p).S.v885041 ((R.L' p).A • (R.L' p).ℛ.w293067 ((R.L' p).w740982 ((R.L' p).w409180 σ (w231743.w246276 / 2))) w231743.q w214124)) := by
    rw [w317590.w173056 R.w600635 b]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact v008408 (R.L' p) (w604799 k.1) w042653 (R.L' p).A w966046 (w123109 k.1)
  have hidx : (R.L' p).v167553 (R.w147888 p.1 p.2 b) = (R.L' p).v167553
      (w541013.w755153 fun k : {k : R.w558414 // R.w600635 k = b} => (R.L' p).flat w231743.a₀ (R.S k.1)) := by
    congr 1
    funext τ j
    exact w317590.w173056 R.w600635 b _
  rw [hidx, hsum]
  refine le_trans ?_ hm
  linarith [hl]

end w920300.w560429
