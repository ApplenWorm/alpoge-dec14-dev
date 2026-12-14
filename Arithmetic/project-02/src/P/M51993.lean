import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField Filter Topology
open scoped NNReal Classical

section Approx

variable {F : Type} [Field F]

private def w315050 (z : F) (m : ℕ) : F := z ^ m / (1 + z ^ m)

private lemma w433415 (w : Valuation F ℝ≥0) {z : F} (hz : w z < 1) {m : ℕ} (hm : 1 ≤ m) :
    w (w315050 z m) = w z ^ m := by
  have h1 : w (z ^ m) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le hz (by omega)
  rw [w315050, map_div₀, w.map_one_add_of_lt h1, div_one, map_pow]

private lemma w520140 (w : Valuation F ℝ≥0) {z : F} (hz : w z < 1) :
    Tendsto (fun m => w (w315050 z m)) atTop (𝓝 0) := by
  refine (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hz).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm using (w433415 w hz hm).symm

private lemma w708794 (w : Valuation F ℝ≥0) {z : F} (hz : 1 < w z) :
    Tendsto (fun m => w (w315050 z m - 1)) atTop (𝓝 0) := by
  have h : ∀ m : ℕ, 1 ≤ m → w (w315050 z m - 1) = (w z)⁻¹ ^ m := by
    intro m hm
    have h1 : w 1 < w (z ^ m) := by
      rw [map_one, map_pow]; exact one_lt_pow₀ hz (by omega)
    have h2 : w (1 + z ^ m) = w z ^ m := by rw [w.map_add_eq_of_lt_right h1, map_pow]
    have h3 : (1 + z ^ m) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h2
      exact pow_ne_zero m (zero_lt_one.trans hz).ne' h2.symm
    have h4 : w315050 z m - 1 = -(1 + z ^ m)⁻¹ := by
      rw [w315050]; field_simp; ring
    rw [h4, Valuation.map_neg, map_inv₀, h2, inv_pow]
  refine (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ hz)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm using (h m hm).symm

private lemma w469428 (w : Valuation F ℝ≥0) {z : F} (hz : 1 < w z) :
    ∀ᶠ m in atTop, w (w315050 z m) = 1 := by
  filter_upwards [(w708794 w hz).eventually (eventually_lt_nhds zero_lt_one)] with m hm
  have : w315050 z m = 1 + (w315050 z m - 1) := by ring
  rw [this, w.map_one_add_of_lt hm]

private lemma w177282 {ι : Type} (v : ι → Valuation F ℝ≥0)
    (w921398 : ∀ i j (x : F), v i x < v j x → ∃ e : F, e ≠ 0 ∧ v i x < v i e ∧ v j e < v j x)
    {i j : ι} (hij : v i ≠ v j) : ∃ y, 1 < v i y ∧ v j y < 1 := by
  obtain ⟨x, hx⟩ : ∃ x, v j x < v i x := by
    by_contra! h
    refine hij (Valuation.ext fun x => ?_)
    by_cases hx0 : x = 0
    · simp [hx0]
    · apply le_antisymm (h x)
      have := h x⁻¹
      rw [map_inv₀, map_inv₀] at this
      exact (inv_le_inv₀ ((v i).pos_iff.2 hx0) ((v j).pos_iff.2 hx0)).1 this
  obtain ⟨e, he, hxe, hex⟩ := w921398 j i x hx
  refine ⟨x / e, ?_, ?_⟩
  · rw [map_div₀, one_lt_div ((v i).pos_iff.2 he)]; exact hex
  · rw [map_div₀, div_lt_one ((v j).pos_iff.2 he)]; exact hxe

private lemma w550652 {ι : Type} (v : ι → Valuation F ℝ≥0) (i : ι)
    (hnt : ∃ y, 1 < v i y) (w286148 : ∀ j, j ≠ i → ∃ y, 1 < v i y ∧ v j y < 1) :
    ∀ T : Finset ι, i ∉ T → ∃ z, 1 < v i z ∧ ∀ j ∈ T, v j z < 1 := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; obtain ⟨y, hy⟩ := hnt; exact ⟨y, hy, by simp⟩
  | insert k T w602379 ih =>
    intro hi
    have hik : k ≠ i := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨z, hzi, w650175⟩ := ih (fun h => hi (Finset.mem_insert_of_mem h))
    obtain ⟨y, hyi, hyk⟩ := w286148 k hik
    have hT : ∀ᶠ m : ℕ in atTop, ∀ j ∈ T, v j z ^ m * v j y < 1 := by
      refine (eventually_all_finset T).2 fun j hj => ?_
      have := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (w650175 j hj)).mul_const (v j y)
      rw [zero_mul] at this
      exact this.eventually (eventually_lt_nhds zero_lt_one)
    rcases le_or_gt (v k z) 1 with hk | hk
    · obtain ⟨m, hm⟩ := hT.exists
      refine ⟨z ^ m * y, ?_, fun j hj => ?_⟩
      · rw [map_mul, map_pow]
        exact lt_of_lt_of_le hyi (le_mul_of_one_le_left zero_le (one_le_pow₀ hzi.le))
      · rw [map_mul, map_pow]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hk)) hyk
        · exact hm j hj
    · obtain ⟨m, hm, hm1, hmi, w062960⟩ :=
        (hT.and ((eventually_ge_atTop 1).and ((w469428 (v i) hzi).and (w469428 (v k) hk)))).exists
      refine ⟨w315050 z m * y, ?_, fun j hj => ?_⟩
      · rw [map_mul, hmi, one_mul]; exact hyi
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [map_mul, w062960, one_mul]; exact hyk
        · rw [map_mul, w433415 (v j) (w650175 j hj) hm1]; exact hm j hj

end Approx

theorem w340131 : w622455 := by
  intro hP L Ω F _ _ _ _ _ b hb ι _ v w573381 w855606 a s hs
  have hK := hP L Ω b hb
  obtain ⟨_⟩ := nonempty_fintype ι
  have w921398 : ∀ i j (x : F), v i x < v j x → ∃ e : F, e ≠ 0 ∧ v i x < v i e ∧ v j e < v j x := by
    intro i j x hx
    obtain ⟨c₁, hc₁⟩ := (w855606 i).2 x
    obtain ⟨c₂, hc₂⟩ := (w855606 j).2 x
    rw [hc₁, hc₂] at hx
    obtain ⟨e, he₁, he₂⟩ := hK.between c₁ c₂ hx
    refine ⟨algebraMap Ω F e, ?_, ?_, ?_⟩
    · intro h0
      have := (w855606 i).1 e
      rw [h0, map_zero] at this
      exact (lt_of_le_of_lt zero_le he₁).ne' this.symm
    · rw [hc₁, (w855606 i).1]; exact he₁
    · rw [hc₂, (w855606 j).1]; exact he₂
  have hnt : ∀ i, ∃ y, 1 < v i y := by
    intro i
    obtain ⟨c, hc0, hc⟩ := hb.small
    refine ⟨algebraMap Ω F c⁻¹, ?_⟩
    rw [(w855606 i).1, map_inv₀]
    exact (one_lt_inv₀ (b.pos_iff.2 hc0)).2 hc
  have hz : ∀ i, ∃ z, 1 < v i z ∧ ∀ j, j ≠ i → v j z < 1 := by
    intro i
    obtain ⟨z, h1, h2⟩ := w550652 v i (hnt i)
      (fun j hj => w177282 v w921398 (w573381.ne (Ne.symm hj))) (Finset.univ.erase i) (by simp)
    exact ⟨z, h1, fun j hj => h2 j (by simp [hj])⟩
  choose z w922698 hz2 using hz
  have hlim : ∀ i j, Tendsto (fun m => v i (a j * w315050 (z j) m - if j = i then a i else 0))
      atTop (𝓝 0) := by
    intro i j
    by_cases hji : j = i
    · subst hji
      have h := (w708794 (v j) (w922698 j)).const_mul (v j (a j))
      rw [mul_zero] at h
      refine h.congr fun m => ?_
      simp only [ite_true]
      rw [← map_mul, mul_sub, mul_one]
    · have h := (w520140 (v i) (hz2 j i (Ne.symm hji))).const_mul (v i (a j))
      rw [mul_zero] at h
      refine h.congr fun m => ?_
      simp only [hji, ite_false, sub_zero, map_mul]
  have w000881 : ∀ᶠ m : ℕ in atTop, ∀ i j,
      v i (a j * w315050 (z j) m - if j = i then a i else 0) < s := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    exact (hlim i j).eventually (eventually_lt_nhds hs)
  obtain ⟨m, hm⟩ := w000881.exists
  refine ⟨∑ j, a j * w315050 (z j) m, fun i => ?_⟩
  have hsum : ∑ j, a j * w315050 (z j) m - a i =
      ∑ j, (a j * w315050 (z j) m - if j = i then a i else 0) := by
    simp [Finset.sum_sub_distrib]
  rw [hsum]
  exact (v i).map_sum_lt hs.ne' fun j _ => hm i j

end w439130.w902588.w984841
