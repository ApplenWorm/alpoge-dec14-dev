module
public import P.M03278

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

private def w559071 {g : ℕ} (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun j k ↦ Y j.succ k.succ - Y 0 j.succ * Y 0 k.succ / Y 0 0

private theorem w789173 {g : ℕ}
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ w559071 Y *ᵥ x = ∑ i, x i * ∑ j, Y i.succ j.succ * x j -
      (∑ j, Y 0 j.succ * x j) ^ 2 / Y 0 0 := by
  simp only [dotProduct, mulVec, w559071, of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem w752254 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) (t : ℝ) (x : Fin g → ℝ) :
    (Fin.cons t x : Fin (g + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.cons t x : Fin (g + 1) → ℝ) =
      Y 0 0 * (t + (∑ j, Y 0 j.succ * x j) / Y 0 0) ^ 2 + x ⬝ᵥ w559071 Y *ᵥ x := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  rw [w789173]
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hs, mul_add,
    Finset.sum_add_distrib]
  have e : ∑ i, x i * (Y 0 i.succ * t) = t * ∑ j, Y 0 j.succ * x j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  field_simp
  ring

private theorem w875501 {g : ℕ}
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Yᵀ = Y) (h0 : Y 0 0 ≠ 0) :
    Y.det = Y 0 0 * (w559071 Y).det := by
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hY 0) j.succ
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ :=
    1 - Matrix.of fun i j ↦ if j = 0 ∧ i ≠ 0 then Y i 0 / Y 0 0 else 0 with hL
  have w788170 : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hji : i < j := hij
    have hj : j ≠ 0 := fun h ↦ by simp [h] at hji
    simp [hL, hj, one_apply, hji.ne]
  have w546845 : L.det = 1 := by
    rw [det_of_isLowerTriangular L w788170]
    exact Finset.prod_eq_one fun i _ ↦ by simp [hL]
  have w396579 : ∀ i k, (L * Y) i k = Y i k - if i ≠ 0 then Y i 0 / Y 0 0 * Y 0 k else 0 := by
    intro i k
    rw [hL, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, mul_apply]
    congr 1
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi]
  have h1 : (L * Y).det = Y.det := by rw [det_mul, w546845, one_mul]
  rw [← h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin g, (L * Y) i.succ 0 = 0 := fun i ↦ by
    rw [w396579]; simp [hs]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero]
  congr 1
  · simp [w396579]
  · congr 1
    ext j k
    simp [w396579, w559071, hs]
    ring

private theorem w469721 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : (w559071 Y).PosDef := by
  have hT : Yᵀ = Y := by
    have := hY.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hs : ∀ j : Fin g, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    simpa [transpose_apply] using congrFun (congrFun hT 0) j.succ
  have h0 : 0 < Y 0 0 := hY.diag_pos
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext j k
    simp only [transpose_apply, w559071, of_apply]
    rw [show Y k.succ j.succ = Y j.succ k.succ by
      simpa [transpose_apply] using congrFun (congrFun hT j.succ) k.succ]
    ring
  · have w573381 : (Fin.cons (-(∑ j, Y 0 j.succ * x j) / Y 0 0) x : Fin (g + 1) → ℝ) ≠ 0 := by
      intro h
      apply hx
      funext j
      simpa using congrFun h j.succ
    have hp := hY.dotProduct_mulVec_pos w573381
    rw [star_trivial, w752254 hT h0.ne'] at hp
    rw [star_trivial]
    have : -(∑ j, Y 0 j.succ * x j) / Y 0 0 + (∑ j, Y 0 j.succ * x j) / Y 0 0 = 0 := by ring
    simpa [this] using hp

private def w273028 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 r) fun i ↦ Fin.cons 0 (W i))

private theorem w128297 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (w273028 r W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [w273028, of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem w418375 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (fun i ↦ (w273028 r W i 0 : ℝ)) = Fin.cons 1 0 := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [w273028]

private theorem w436280 {g : ℕ} (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (j : Fin g) :
    (fun i ↦ (w273028 r W i j.succ : ℝ)) = Fin.cons (r j : ℝ) (fun i ↦ (W i j : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [w273028]

private theorem w644119 {g : ℕ} {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hY : Y.PosDef) : ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∀ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det → ∀ k,
        w844885 Y U 0 0 ≤ w844885 Y V k k := by
  classical
  obtain ⟨K, hK⟩ := w862503 hY (Y 0 0)
  let f : (Fin (g + 1) → ℤ) → ℝ := fun v ↦ (fun i ↦ (v i : ℝ)) ⬝ᵥ Y *ᵥ (fun i ↦ (v i : ℝ))
  have hcol : ∀ (V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) k,
      w844885 Y V k k = f (fun i ↦ V i k) := fun V k ↦ w027888 Y V k k
  let T : Set (Fin (g + 1) → ℤ) :=
    {v | (∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ ∃ k, (fun i ↦ V i k) = v) ∧
      f v ≤ Y 0 0}
  have hT : T.Finite := (Set.finite_Icc (fun _ ↦ -K) (fun _ ↦ K)).subset fun v w573381 ↦
    ⟨fun i ↦ neg_le_of_abs_le (hK v w573381.2 i), fun i ↦ le_of_abs_le (hK v w573381.2 i)⟩
  have h1 : w844885 Y 1 0 0 = Y 0 0 := by simp [w844885]
  have w713276 : hT.toFinset.Nonempty := ⟨fun i ↦ (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) i 0, by
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨1, by simp, 0, rfl⟩, by rw [← hcol, h1]⟩⟩
  obtain ⟨v₀, hv₀, w159613⟩ := hT.toFinset.exists_min_image f w713276
  rw [Set.Finite.mem_toFinset] at hv₀
  obtain ⟨⟨V₀, w846249, k₀, rfl⟩, hle⟩ := hv₀
  refine ⟨V₀.submatrix id (Equiv.swap 0 k₀), ?_, fun V hV k ↦ ?_⟩
  · rw [det_permute']
    refine IsUnit.mul ?_ w846249
    simp
  · have h0 : w844885 Y (V₀.submatrix id (Equiv.swap 0 k₀)) 0 0 = f (fun i ↦ V₀ i k₀) := by
      rw [w072494, submatrix_apply, Equiv.swap_apply_left, hcol]
    rw [h0, hcol]
    by_cases w573381 : f (fun i ↦ V i k) ≤ Y 0 0
    · exact w159613 _ ((Set.Finite.mem_toFinset hT).2 ⟨⟨V, hV, k, rfl⟩, w573381⟩)
    · exact hle.trans (le_of_not_ge w573381)

private theorem w949641 {g : ℕ} {C : ℝ}
    (hA : ∀ S : Matrix (Fin g) (Fin g) ℝ, S.PosDef →
      ∃ W : Matrix (Fin g) (Fin g) ℤ, IsUnit W.det ∧ ∏ i, w844885 S W i i ≤ C * S.det)
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U.det ∧
      ∏ i, w844885 Y U i i ≤ (4 / 3) ^ g * C * Y.det := by
  classical
  obtain ⟨U₁, hU₁, w159613⟩ := w644119 hY
  set Y₁ := w844885 Y U₁ with w918510
  have w019538 : Y₁.PosDef := w070572 hY hU₁
  have hsymm : Y₁ᵀ = Y₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact w019538.isHermitian.eq
  set a := Y₁ 0 0 with w112074
  have ha : 0 < a := w019538.diag_pos
  set S := w559071 Y₁ with w677583
  have hS : S.PosDef := w469721 w019538
  obtain ⟨W, hW, w728137⟩ := hA S hS
  set β : Fin g → ℝ := fun j ↦ (∑ k, Y₁ 0 k.succ * (W k j : ℝ)) / a with hβ
  set r : Fin g → ℤ := fun j ↦ -round (β j) with hr
  set V := w273028 r W with w885043
  have hV : IsUnit V.det := by rw [w885043, w128297]; exact hW
  have hUV : IsUnit (U₁ * V).det := by rw [det_mul]; exact hU₁.mul hV
  have w156420 : w844885 Y (U₁ * V) = w844885 Y₁ V := w048407 Y U₁ V
  have h0 : w844885 Y₁ V 0 0 = a := by
    rw [w027888, w418375, w752254 hsymm ha.ne']
    simp [w112074]
  have hsucc : ∀ j, w844885 Y₁ V j.succ j.succ = a * ((r j : ℝ) + β j) ^ 2 + w844885 S W j j := by
    intro j
    rw [w027888, w436280, w752254 hsymm ha.ne',
      w027888]
  have hq : ∀ j, ((r j : ℝ) + β j) ^ 2 ≤ 1 / 4 := by
    intro j
    have h := abs_sub_round (β j)
    have h' : |(r j : ℝ) + β j| ≤ 1 / 2 := by
      rw [hr]; push_cast; rw [neg_add_eq_sub]; exact h
    nlinarith [abs_nonneg ((r j : ℝ) + β j), sq_abs ((r j : ℝ) + β j)]
  have hs : ∀ j, 0 < w844885 S W j j := fun j ↦ (w070572 hS hW).diag_pos
  have hdiag : ∀ j, w844885 Y₁ V j.succ j.succ ≤ 4 / 3 * w844885 S W j j := by
    intro j
    have hm := w159613 (U₁ * V) hUV j.succ
    rw [w156420, hsucc] at hm
    rw [hsucc]
    nlinarith [hq j, hs j]
  have w914221 : ∀ j : Fin g, 0 ≤ w844885 Y₁ V j.succ j.succ := by
    intro j; rw [hsucc]; nlinarith [hs j, sq_nonneg ((r j : ℝ) + β j)]
  refine ⟨U₁ * V, hUV, ?_⟩
  rw [w156420, Fin.prod_univ_succ, h0]
  have w352776 : Y.det = a * S.det := by
    rw [← w307444 Y hU₁, ← w918510, w875501 hsymm ha.ne']
  have hle : ∏ j : Fin g, w844885 Y₁ V j.succ j.succ ≤ (4 / 3) ^ g * (C * S.det) := by
    calc ∏ j : Fin g, w844885 Y₁ V j.succ j.succ
        ≤ ∏ j : Fin g, (4 / 3 * w844885 S W j j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ w914221 j) (fun j _ ↦ hdiag j)
      _ = (4 / 3) ^ g * ∏ j : Fin g, w844885 S W j j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 / 3) ^ g * (C * S.det) := by gcongr
  rw [w352776]
  calc a * ∏ j : Fin g, w844885 Y₁ V j.succ j.succ ≤ a * ((4 / 3) ^ g * (C * S.det)) := by
        gcongr
    _ = (4 / 3) ^ g * C * (a * S.det) := by ring

private theorem w811025 (g : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, w844885 Y U i i ≤ C * Y.det := by
  induction g with
  | zero => exact ⟨1, one_pos, fun Y _ ↦ ⟨1, by simp, by simp⟩⟩
  | succ g ih =>
    obtain ⟨C, hC, hA⟩ := ih
    exact ⟨(4 / 3) ^ g * C, by positivity, fun Y hY ↦ w949641 hA hY⟩

private theorem w089513 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → ∀ k, δ ≤ w844885 Y U k k := by
  obtain ⟨ε, hε, hle⟩ := w479744 hY
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun U hU k ↦ ?_⟩
  have hcol : (fun i ↦ U i k) ≠ 0 := by
    intro h
    exact hU.ne_zero (det_eq_zero_of_column_eq_zero k fun i ↦ congrFun h i)
  rw [w027888]
  exact (min_le_left _ _).trans (hle _ hcol)

private theorem w319453 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef)
    (P : ℝ) :
    {U : Matrix (Fin g) (Fin g) ℤ | IsUnit U.det ∧ ∏ i, w844885 Y U i i ≤ P}.Finite := by
  obtain ⟨δ, hδ, hδ1, hle⟩ := w089513 hY
  obtain ⟨K, hK⟩ := w862503 hY (P / δ ^ g)
  refine (Set.finite_Icc (-(fun _ _ ↦ K) : Fin g → Fin g → ℤ) (fun _ _ ↦ K)).subset ?_
  rintro (U : Matrix (Fin g) (Fin g) ℤ) ⟨hU, hP⟩
  have hentry : ∀ k, w844885 Y U k k ≤ P / δ ^ g := by
    intro k
    rw [le_div_iff₀ (pow_pos hδ g)]
    have h1 : δ ^ g ≤ ∏ i ∈ Finset.univ.erase k, w844885 Y U i i := by
      calc δ ^ g ≤ δ ^ (Finset.univ.erase k).card :=
            pow_le_pow_of_le_one hδ.le hδ1 (Finset.card_erase_le.trans (by simp))
        _ = ∏ i ∈ Finset.univ.erase k, δ := (Finset.prod_const δ).symm
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) (fun i _ ↦ hle U hU i)
    calc w844885 Y U k k * δ ^ g
        ≤ w844885 Y U k k * ∏ i ∈ Finset.univ.erase k, w844885 Y U i i :=
          mul_le_mul_of_nonneg_left h1 (hδ.le.trans (hle U hU k))
      _ = ∏ i, w844885 Y U i i :=
          Finset.mul_prod_erase Finset.univ (fun i ↦ w844885 Y U i i) (Finset.mem_univ k)
      _ ≤ P := hP
  have hb : ∀ i k, |U i k| ≤ K := fun i k ↦
    hK (fun i ↦ U i k) (by have := hentry k; rwa [w027888] at this) i
  refine Set.mem_Icc.2 ⟨fun i k ↦ ?_, fun i k ↦ ?_⟩
  · simpa using (abs_le.1 (hb i k)).1
  · exact (abs_le.1 (hb i k)).2

private theorem w445897 {g : ℕ} {G : Matrix (Fin g) (Fin g) ℝ}
    (hG : Gᵀ = G) {i j : Fin g} (hij : i ≠ j) (c : ℤ) (k : Fin g) :
    w844885 G (transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
  have hji : G j i = G i j := by simpa using congrFun (congrFun hG i) j
  rw [w027888]
  split_ifs with hk
  · subst hk
    have hcol : (fun l ↦ ((transvection i k c l k : ℤ) : ℝ)) =
        Pi.single k 1 + (c : ℝ) • Pi.single i 1 := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [transvection, hij]
      · by_cases hli : l = i
        · subst hli
          simp [transvection, hl]
        · simp [transvection, one_apply, hl, hli, Ne.symm hli]
    rw [hcol]
    simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, dotProduct_smul,
      smul_dotProduct, mulVec_single_one, single_dotProduct, col_apply, smul_eq_mul, one_mul]
    rw [hji]
    ring
  · have hcol : (fun l ↦ ((transvection i j c l k : ℤ) : ℝ)) = Pi.single k 1 := by
      funext l
      simp [transvection, one_apply, Pi.single_apply, Ne.symm hk]
    rw [hcol]
    simp

private theorem w068043 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) {U₀ : Matrix (Fin g) (Fin g) ℤ} (hU₀ : IsUnit U₀.det) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∏ i, w844885 Y U i i ≤ ∏ i, w844885 Y U₀ i i ∧
        ∀ i j, i ≠ j → 2 * |w844885 Y U i j| ≤ w844885 Y U i i := by
  have hfin := w319453 hY (∏ i, w844885 Y U₀ i i)
  obtain ⟨U, w612980, w159613⟩ := hfin.toFinset.exists_min_image (fun U ↦ ∏ i, w844885 Y U i i)
    ⟨U₀, hfin.mem_toFinset.2 ⟨hU₀, le_rfl⟩⟩
  obtain ⟨hU, w600352⟩ := hfin.mem_toFinset.1 w612980
  refine ⟨U, hU, w600352, fun i j hij ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have w367211 : (w844885 Y U).PosDef := w070572 hY hU
  have w391614 : (w844885 Y U)ᵀ = w844885 Y U := by
    have := w367211.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  set G := w844885 Y U with w281082
  set c : ℤ := if 0 ≤ G i j then -1 else 1 with hc
  have w344235 : 2 * (c : ℝ) * G i j = -(2 * |G i j|) := by
    rw [hc]
    split_ifs with h
    · rw [abs_of_nonneg h]; push_cast; ring
    · rw [abs_of_neg (not_le.1 h)]; push_cast; ring
  have w009678 : (c : ℝ) ^ 2 = 1 := by
    rw [hc]; split_ifs <;> norm_num
  have hU' : IsUnit (U * transvection i j c).det := by
    rw [det_mul, det_transvection_of_ne _ _ hij, mul_one]
    exact hU
  have hdiag : ∀ k, w844885 Y (U * transvection i j c) k k =
      if k = j then G j j + 2 * (c : ℝ) * G i j + (c : ℝ) ^ 2 * G i i else G k k := by
    intro k
    rw [w048407]
    exact w445897 w391614 hij c k
  have w350317 : w844885 Y (U * transvection i j c) j j < G j j := by
    simp only [hdiag, ↓reduceIte, w344235, w009678]
    linarith
  have w220781 : ∏ k ∈ Finset.univ.erase j, w844885 Y (U * transvection i j c) k k =
      ∏ k ∈ Finset.univ.erase j, G k k :=
    Finset.prod_congr rfl fun k hk ↦ by simp [hdiag, Finset.ne_of_mem_erase hk]
  have hpos : 0 < ∏ k ∈ Finset.univ.erase j, G k k := Finset.prod_pos fun k _ ↦ w367211.diag_pos
  have hlt' : ∏ k, w844885 Y (U * transvection i j c) k k < ∏ k, G k k := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun k ↦ G k k) (Finset.mem_univ j), w220781]
    exact mul_lt_mul_of_pos_right w350317 hpos
  have hmem : U * transvection i j c ∈ hfin.toFinset :=
    hfin.mem_toFinset.2 ⟨hU', hlt'.le.trans w600352⟩
  exact absurd (w159613 _ hmem) (not_le.2 hlt')

theorem w476814 : w614485 := by
  intro g
  obtain ⟨C, hC, hA⟩ := w811025 g
  refine ⟨1 / (C * (g.factorial * g + 1)), by positivity, fun Y hY ↦ ?_⟩
  obtain ⟨U₀, hU₀, w321685⟩ := hA Y hY
  obtain ⟨U₁, hU₁, w591070, w418967⟩ := w068043 hY hU₀
  set σ := Tuple.sort (fun i ↦ w844885 Y U₁ i i) with hσ
  have hU : IsUnit (U₁.submatrix id σ).det := by
    rw [det_permute']
    exact IsUnit.mul (by simp) hU₁
  refine ⟨U₁.submatrix id σ, hU, ?_⟩
  have hY' : w844885 Y (U₁.submatrix id σ) = (w844885 Y U₁).submatrix σ σ :=
    w072494 Y U₁ σ
  show (∀ i j, i ≤ j → w844885 Y (U₁.submatrix id σ) i i ≤ w844885 Y (U₁.submatrix id σ) j j) ∧
    (∀ i j, i < j →
      2 * |w844885 Y (U₁.submatrix id σ) i j| ≤ w844885 Y (U₁.submatrix id σ) i i) ∧
    ∀ m : Fin g → ℝ, 1 / (C * (g.factorial * g + 1)) *
      ∑ i, w844885 Y (U₁.submatrix id σ) i i * m i ^ 2 ≤
        m ⬝ᵥ w844885 Y (U₁.submatrix id σ) *ᵥ m
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun m ↦ ?_⟩
  · rw [hY']
    exact Tuple.monotone_sort (fun i ↦ w844885 Y U₁ i i) hij
  · rw [hY']
    exact w418967 (σ i) (σ j) (σ.injective.ne hij.ne)
  · have w728137 : ∏ i, w844885 Y (U₁.submatrix id σ) i i ≤
        C * (w844885 Y (U₁.submatrix id σ)).det := by
      rw [w307444 Y hU, hY']
      calc ∏ i, (w844885 Y U₁).submatrix σ σ i i = ∏ i, w844885 Y U₁ i i :=
            Equiv.prod_comp σ (fun i ↦ w844885 Y U₁ i i)
        _ ≤ _ := w591070.trans w321685
    have h := w161174 (w070572 hY hU) hC w728137 m
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h
      _ = _ := by ring

end w439130.w611278

