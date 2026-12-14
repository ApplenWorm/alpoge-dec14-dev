module

public import P.M16860
public import P.M76837
public import P.M76681

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Module w351061 w439130.V.w618655 w533159

variable {F : Type} [Field F] [NumberField F]

private theorem w843610 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem w949976 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (w843610 y⁻¹).subset fun v w573381 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at w573381 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 w573381

private theorem w855733 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : w831729 v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [w831729, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold w831729 at h
  omega

private theorem w215098 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : w725331 v y ≠ 0) : 1 < v.valuation F y := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [w725331, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold w725331 at h
  omega

private theorem w343669 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (w831729 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * w429849 y := by
  rw [w429849, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v w573381 => hT v ?_).symm
  exact w855733 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul w573381))

private theorem w126795 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (w725331 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * w177803 y := by
  rw [w177803, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v w573381 => hT v ?_).symm
  exact w215098 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul w573381))

private noncomputable def w405940 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F)
    (z w : F) : ℕ :=
  ∑ i, w831729 v (z - p i) + w725331 v z + ∑ i, w831729 v (w - q i) + w725331 v w

open scoped Classical in
private theorem w817268 {M : ℕ} {p q : Fin M → F} (hM : 1 ≤ M)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (w926297 : ∀ v ∉ S, w451769 v p q) {z w : F}
    (w042980 : ∀ i, z ≠ p i) (hwq : ∀ i, w ≠ q i) (hsq : ∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) :
    w579739 (Finset.univ.image p) (Finset.univ.image q) z w ≤
      ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + w698540 S := by
  have hz (i : Fin M) : z - p i ≠ 0 := sub_ne_zero.2 (w042980 i)
  have hw (i : Fin M) : w - q i ≠ 0 := sub_ne_zero.2 (hwq i)
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have w512847 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1}.Finite := by
    simp only [Set.ofPred_or, Set.ofPred_exists]
    exact (w843610 z).union ((w843610 w).union
      ((Set.finite_iUnion fun i => w949976 (hz i)).union
        (Set.finite_iUnion fun i => w949976 (hw i))))
  set T := w512847.toFinset
  have w911907 : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
      (∃ a ∈ Finset.univ.image p, v.valuation F (z - a) < 1) ∨
        ∃ b ∈ Finset.univ.image q, v.valuation F (w - b) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F w ∨
        (∃ i, v.valuation F (z - p i) < 1) ∨ ∃ i, v.valuation F (w - q i) < 1} := by
    intro v w573381
    simpa only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and] using w573381
  have hK := w512847.subset w911907
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S →
      Real.log (Ideal.absNorm v.asIdeal) ≤
        (w405940 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) / 2 := by
    intro v w118537 w651042
    have h2 : (2 : ℝ) ≤ w405940 v p q z w := by
      exact_mod_cast w175347 F M p q v z w hM (w926297 v w651042) w042980 hwq hsq
        (w911907 (hK.mem_toFinset.1 w118537))
    nlinarith [hL v]
  have w725415 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (∑ v ∈ T, (w405940 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) / 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S), Finset.sum_div]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v w573381 => (Finset.mem_filter.1 w573381).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v w573381 => hlocal v (Finset.mem_filter.1 w573381).1
      (Finset.mem_filter.1 w573381).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hL v)) zero_le_two)
    intro v w573381
    exact w512847.mem_toFinset.2 (w911907 (hK.mem_toFinset.1 (Finset.mem_filter.1 w573381).1))
  have hsplit : ∑ v ∈ T, (w405940 v p q z w : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (∑ i, w429849 (z - p i) + w177803 z + ∑ i, w429849 (w - q i) +
        w177803 w) := by
    simp only [w405940, Nat.cast_add, Nat.cast_sum, add_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T), mul_add, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => w343669 fun v h => ?_)
      (w126795 fun v h => ?_))
      (Finset.sum_congr rfl fun i _ => w343669 fun v h => ?_))
      (w126795 fun v h => ?_)
    exacts [w512847.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨i, h⟩))), w512847.mem_toFinset.2 (Or.inl h),
      w512847.mem_toFinset.2 (Or.inr (Or.inr (Or.inr ⟨i, h⟩))), w512847.mem_toFinset.2 (Or.inr (Or.inl h))]
  have w579418 : ∑ i, w429849 (z - p i) + w177803 z + ∑ i, w429849 (w - q i) +
      w177803 w ≤ ∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w := by
    gcongr with i _ i _
    exacts [(w838943 F _).2 (hz i), (w838943 F z).1,
      (w838943 F _).2 (hw i), (w838943 F w).1]
  have hmul := mul_le_mul_of_nonneg_left w579418 hd.le
  calc w579739 (Finset.univ.image p) (Finset.univ.image q) z w
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (finrank ℚ F * ((∑ i, ht (z - p i) + ht z + ∑ i, ht (w - q i) + ht w) / 2) +
          ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        gcongr
        linarith
    _ = _ := by
        rw [add_div, mul_div_cancel_left₀ _ hd.ne', w698540]

private theorem w776512 (g : ℕ) :
    2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ 1000 * g * g * g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · nlinarith [Nat.mul_le_mul hg hg]

open scoped Classical in
theorem w825265 : w638816 := by
  intro G G' hG w967068 g F _ _ M p q hM hMg hp hq hpg w377427 z w w042980 hwq hsq
  set Y : Finset F := Finset.univ.image p ∪ Finset.univ.image q ∪
    Finset.univ.image (fun w842588 : Fin M × Fin M => p w842588.1 - p w842588.2) ∪
    Finset.univ.image (fun w842588 : Fin M × Fin M => q w842588.1 - q w842588.2) with hY
  have w463900 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have w774704 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    intro y hy
    simp only [hY, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hy
    rcases hy with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · linarith [hpg i, w552000 (p i)]
    · linarith [w377427 i, w552000 (q i)]
    · linarith [w727055 (p i) (p j), hpg i, hpg j]
    · linarith [w727055 (q i) (q j), w377427 i, w377427 j]
  obtain ⟨S, hS, hunit⟩ := w967068 F Y (2 * g + 1) w774704
  have w107972 {y : F} (hy : y ∈ Y) {v : HeightOneSpectrum (𝓞 F)} (w573381 : v ∉ S) :
      v.valuation F y ≤ 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · exact (hunit v w573381 y hy hy0).le
  have hsep : ∀ v ∉ S, w451769 v p q := fun v w573381 =>
    ⟨fun i => w107972 (by simp [hY]) w573381, fun i => w107972 (by simp [hY]) w573381,
      fun i j hij => hunit v w573381 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inl (Or.inr ⟨i, j, rfl⟩))
        (sub_ne_zero.2 (hp.ne hij)),
      fun i j hij => hunit v w573381 _ (by simp only [hY, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Prod.exists]; exact Or.inr ⟨i, j, rfl⟩)
        (sub_ne_zero.2 (hq.ne hij))⟩
  have hcard : Y.card ≤ 2 * g + 2 * g ^ 2 := by
    have h1 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q ∪
      Finset.univ.image (fun w842588 : Fin M × Fin M => p w842588.1 - p w842588.2))
      (Finset.univ.image (fun w842588 : Fin M × Fin M => q w842588.1 - q w842588.2))
    have h2 := Finset.card_union_le (Finset.univ.image p ∪ Finset.univ.image q)
      (Finset.univ.image (fun w842588 : Fin M × Fin M => p w842588.1 - p w842588.2))
    have h3 := Finset.card_union_le (Finset.univ.image p) (Finset.univ.image q)
    have hp' := (Finset.card_image_le (s := Finset.univ) (f := p)).trans_eq (Finset.card_fin M)
    have hq' := (Finset.card_image_le (s := Finset.univ) (f := q)).trans_eq (Finset.card_fin M)
    have hpp : (Finset.univ.image fun w842588 : Fin M × Fin M => p w842588.1 - p w842588.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have w985840 : (Finset.univ.image fun w842588 : Fin M × Fin M => q w842588.1 - q w842588.2).card ≤ M * M :=
      Finset.card_image_le.trans (by simp)
    have w432643 : M * M ≤ g ^ 2 := by nlinarith
    rw [hY]
    omega
  have hG' : 2 * (2 * g + 2 * g ^ 2) * (2 * g + 1) ≤ G' g := by
    have h2 := hG.1.w397981 g
    have hg2 : g ≤ G^[2] g := hG.1.w016201 2 g
    have h3 := hG.1.v904578 h2 hg2
    have h4 := hG.1.v904578 h3 (hG.1.w016201 3 g)
    have h5 := hG.1.v904578 h4 (hG.1.w016201 4 g)
    exact (w776512 g).trans (hG.le h5 (by norm_num))
  have w903318 : w698540 S ≤ G' g := by
    refine hS.trans (le_trans ?_ (Nat.cast_le.2 hG'))
    push_cast
    gcongr
    exact_mod_cast hcard
  exact (w817268 hM S hsep w042980 hwq hsq).trans (by linarith)

end w387988.w206840
