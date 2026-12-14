module

public import P.M62941
public import P.M60365
public import P.M76837
public import P.M18388
public import P.M50825
public import P.M52888

public section

namespace w387988.w206840

open NumberField IsDedekindDomain Module Polynomial w351061 w439130.V.w618655 w533159

variable {F : Type} [Field F] [NumberField F]

private theorem w843610 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem w949976 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (w843610 y⁻¹).subset fun v w573381 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at w573381 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 w573381

private theorem w143206 {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem w450283 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * w671951 y := by
  rw [w671951, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    w143206 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem w066252 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * w166684 y := by
  rw [w166684, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    w143206 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem w855733 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : w831729 v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [w831729, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold w831729 at h
  omega

private theorem w343669 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (w831729 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * w429849 y := by
  rw [w429849, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v w573381 => hT v ?_).symm
  exact w855733 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul w573381))

open scoped Classical in
private noncomputable def w762781 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (w831729 v (z - p i) : ℝ)) + w831729 v (w826430 A B z (τ z))) / 2 +
      ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem w721456 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ w762781 τ p A B v z := by
  unfold w762781
  positivity

private theorem w288421 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.v707039 (hG.1.w016201 2 g) (hG.1.w397981 g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.w397981 g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.v049081 h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem w443451 : w300338 := by
  intro G G' hG w967068 g F _ _ τ M p A B hM hp hA hB hpL z hsq hz w917961
  have w830040 : ∀ ρ ∈ w558453 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (w552640 F τ (p i)).le.trans (hp i)
  have w957978 : (w558453 τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := w558453 τ p ∪
    (w558453 τ p ×ˢ w558453 τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have w485231 : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((w558453 τ p ×ˢ w558453 τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul w957978 w957978)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add w957978 hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have w431962 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have w463900 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [w830040 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, w052486, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, w694965⟩ := Finset.mem_product.1 w052486
          linarith [w727055 ρ ρ', w830040 ρ hρ, w830040 ρ' w694965]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, w429428, w393154⟩ := w967068 F Y (2 * g + 1) w431962
  have w926297 (v : HeightOneSpectrum (𝓞 F)) (w573381 : v ∉ S) :
      (∀ ρ ∈ w558453 τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ w558453 τ p, ∀ ρ' ∈ w558453 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (w393154 v w573381 y hy h0).le
    have hcoeff (P : F[X]) (hP : w499515 g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' w694965 w713276 => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine w393154 v w573381 _ ?_ (sub_ne_zero.2 w713276)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ w694965))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ w558453 τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have w042980 (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have w372449 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ w558453 τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (w826430 A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (w843610 z).union ((w843610 _).union
      ((((w558453 τ p).finite_toSet.biUnion fun ρ hρ =>
        w949976 (hzρ ρ hρ)).subset fun v w573381 => by
          obtain ⟨ρ, hρ, h⟩ := w573381
          exact Set.mem_biUnion hρ h).union (w949976 w917961)))
  set T := hT.toFinset
  have w040200 : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ w558453 τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ w558453 τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (w826430 A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset w040200
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      w762781 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v w118537 w651042
    obtain ⟨h1, h2, h3, h4⟩ := w926297 v w651042
    exact le_mul_of_one_le_left (hL v) (w371001 F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz w917961 (hK.mem_toFinset.1 w118537))
  have w725415 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, w762781 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v w573381 => (Finset.mem_filter.1 w573381).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v w573381 => hlocal v (Finset.mem_filter.1 w573381).1
      (Finset.mem_filter.1 w573381).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (w721456 ..) (hL v))
    intro v w573381
    exact hT.mem_toFinset.2 (w040200 (hK.mem_toFinset.1 (Finset.mem_filter.1 w573381).1))
  have hsplit : ∑ v ∈ T, w762781 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (w671951 z + w671951 (τ z) +
        (∑ i, w429849 (z - p i) + w429849 (w826430 A B z (τ z))) / 2 +
          ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, w166684 (z - ρ)) := by
    simp only [w762781, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      w450283 fun v h => hT.mem_toFinset.2 (Or.inl h),
      w450283 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      w343669 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => w343669 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => w066252 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have w244452 : w671951 z + w671951 (τ z) +
      (∑ i, w429849 (z - p i) + w429849 (w826430 A B z (τ z))) / 2 +
        ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, w166684 (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (w826430 A B z (τ z))) / 2 +
        ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [w201600 F z, w201600 F (τ z),
      (w838943 F _).2 (w042980 i), (w838943 F _).2 w917961,
      w581536 F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have w903318 : w698540 S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast w288421 hG g
    have w776505 : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast w485231
    push_cast at hN
    nlinarith [w429428, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc w757555 (w558453 τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (w826430 A B z (τ z))) / 2 +
              ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact w725415.trans (by rw [hsplit]; gcongr)
    _ = w698540 S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (w826430 A B z (τ z))) / 2 +
              ∑ ρ ∈ w558453 τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ w372449.ne', w698540]
    _ ≤ _ := by linarith

end w387988.w206840
