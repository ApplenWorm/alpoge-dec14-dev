module

public import P.M61491

noncomputable section

namespace w387988.w623502

open NumberField Height IsDedekindDomain Real Module w351061 w387988.w113691

variable {L : Type} [Field L] [NumberField L]

private theorem w203040 {x : L} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 L)}
    (h : v.valuation L x < 1) : 1 < v.valuation L x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation L x * (v.valuation L x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation L x * (v.valuation L x)⁻¹ ≤ v.valuation L x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

private theorem w801735 :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 L) → FinitePlace L) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this

private theorem w696710 {x : L} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v w573381
  simp only [Set.mem_ofPred_eq] at w573381
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne w573381 with h | h
  · exact Or.inr (w203040 hx h)
  · exact Or.inl h

private theorem w500171 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L))
    (w573381 : v.valuation L x < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have w713276 : v.valuation L x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation L x⁻¹ := w203040 hx w573381
  have hu : 1 < WithZero.unzero w713276 := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero w713276) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ w713276]
  push_cast
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) :=
        (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN hn

private theorem w390075 {y : L} (hy : y ≠ 0) :
    ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L y < 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 L) | v.valuation L y < 1}.Finite :=
    (w696710 hy).subset (fun v w573381 => ne_of_lt w573381)
  have w333658 : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace L, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace L => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport w333658).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 L) → FinitePlace L)
      {v : HeightOneSpectrum (𝓞 L) | v.valuation L y < 1} := w801735.injOn
  have w728137 : (∏ᶠ w : FinitePlace L, max (w y⁻¹) 1) =
      ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  calc ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L y < 1),
        Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v w573381
        have w651042 : v.valuation L y < 1 := hS.mem_toFinset.mp w573381
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((w500171 hy v w651042).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace L, max (w y⁻¹) 1) := by
        rw [w728137, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        change _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace L, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a)
            (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace L, max (w y⁻¹) 1 := by
          rw [w728137]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)

private theorem w771951 {α ι : Type} [Fintype ι] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (P : α → Prop) (Q : ι → α → Prop) (hQ : ∀ i, {a | Q i a}.Finite)
    (hPQ : ∀ a, P a → ∃ i, Q i a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ i, ∑ᶠ (a) (_ : Q i a), f a := by
  classical
  set T : Finset α := Finset.univ.biUnion fun i => (hQ i).toFinset with hT
  have w920028 : ∀ i a, Q i a → a ∈ T := fun i a h => by
    rw [hT, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, (hQ i).mem_toFinset.mpr h⟩
  have hP : ∑ᶠ (a) (_ : P a), f a = ∑ a ∈ T.filter P, f a := by
    refine finsum_cond_eq_sum_of_cond_iff f (fun {a} _ => ?_)
    rw [Finset.mem_filter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨i, hi⟩ := hPQ a h
    exact w920028 i a hi
  have hQi : ∀ i, ∑ᶠ (a) (_ : Q i a), f a = ∑ a ∈ T, if Q i a then f a else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine finsum_cond_eq_sum_of_cond_iff f (fun {a} _ => ?_)
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨w920028 i a h, h⟩, fun h => h.2⟩
  rw [hP, Finset.sum_congr rfl (fun i _ => hQi i), Finset.sum_comm]
  calc ∑ a ∈ T.filter P, f a ≤ ∑ a ∈ T, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => hf a)
    _ ≤ ∑ a ∈ T, ∑ i, if Q i a then f a else 0 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [hT, Finset.mem_biUnion] at ha
        obtain ⟨i, -, hi⟩ := ha
        have hi' : Q i a := (hQ i).mem_toFinset.mp hi
        calc f a = if Q i a then f a else 0 := by simp [hi']
          _ ≤ _ := Finset.single_le_sum (f := fun j => if Q j a then f a else 0)
              (fun j _ => by split_ifs <;> simp [hf a]) (Finset.mem_univ i)

private theorem w451559 (v : HeightOneSpectrum (𝓞 L)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)))

private theorem w870455 {t : L} {v : HeightOneSpectrum (𝓞 L)}
    (h : 1 < v.valuation L t) : v.valuation L t⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

private theorem w263170 {t : L} (ht : t ≠ 0) :
    ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L t ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ t := by
  have hfin : ∀ s : L, s ≠ 0 → {v : HeightOneSpectrum (𝓞 L) | v.valuation L s < 1}.Finite :=
    fun s hs => (w696710 hs).subset (fun v w573381 => ne_of_lt w573381)
  have hcov := w771951 (fun v : HeightOneSpectrum (𝓞 L) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) w451559
    (fun v => v.valuation L t ≠ 1)
    (fun (b : Bool) v => v.valuation L (if b then t else t⁻¹) < 1)
    (fun b => by
      cases b with
      | false => exact hfin _ (inv_ne_zero ht)
      | true => exact hfin _ ht)
    (fun v w573381 => by
      rcases lt_or_gt_of_ne w573381 with h | h
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using w870455 h⟩)
  refine hcov.trans ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h1 := w390075 ht
  have h2 := w390075 (inv_ne_zero ht)
  rw [logHeight₁_inv] at h2
  linarith


public theorem w511567 : w484659 := by
  intro L _ _ N e he
  classical
  set g : Fin N × Fin N → L := fun p => if p.1 = p.2 then e p.1 else e p.1 - e p.2 with hg
  have hg0 : ∀ p, g p ≠ 0 := by
    rintro ⟨a, b⟩
    simp only [hg]
    split_ifs with h
    · exact he.2 a
    · exact sub_ne_zero.mpr (fun h' => h (he.1 h'))
  have hcov := w771951 (fun v : HeightOneSpectrum (𝓞 L) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) w451559
    (fun v => ¬ w319818 e v) (fun p v => v.valuation L (g p) ≠ 1)
    (fun p => w696710 (hg0 p))
    (fun v w573381 => by
      unfold w319818 at w573381
      push Not at w573381
      obtain ⟨a, ha⟩ := w573381
      by_cases h1 : v.valuation L (e a) = 1
      · obtain ⟨b, hab, hb⟩ := ha h1
        exact ⟨(a, b), by simpa [hg, hab] using hb⟩
      · exact ⟨(a, a), by simpa [hg] using h1⟩)
  have hD : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hgp : ∀ p : Fin N × Fin N, logHeight₁ (g p) ≤
      (finrank ℚ L : ℝ) * Real.log 2 + logHeight₁ (e p.1) + logHeight₁ (e p.2) := by
    rintro ⟨a, b⟩
    have ha := zero_le_logHeight₁ (e a)
    have hb := zero_le_logHeight₁ (e b)
    have h2 : 0 ≤ (finrank ℚ L : ℝ) * Real.log 2 := by positivity
    simp only [hg]
    split_ifs
    · linarith
    · have := logHeight₁_sub_le (e a) (e b)
      rwa [NumberField.totalWeight_eq_finrank] at this
  set S := ∑ a, logHeight₁ (e a) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => zero_le_logHeight₁ (e a)
  have hsum : ∑ p : Fin N × Fin N,
      ((finrank ℚ L : ℝ) * Real.log 2 + logHeight₁ (e p.1) + logHeight₁ (e p.2)) =
      (N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) + N * S + N * S := by
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, hS,
      Finset.mul_sum]
    ring
  have w513829 : w616154 e * finrank ℚ L = S := by
    rw [w616154, Finset.sum_mul, hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ht, div_mul_cancel₀ _ hD.ne']
  have w137697 : ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ w319818 e v),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      2 * ((N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) + N * S + N * S) := by
    refine hcov.trans ?_
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      (w263170 (hg0 p)).trans (by linarith [hgp p])
  rw [w895859, div_le_iff₀ hD]
  have w036682 : ((4 * N + 2) * w616154 e + 2 * N ^ 2) * (finrank ℚ L : ℝ) =
      (4 * N + 2) * S + 2 * N ^ 2 * finrank ℚ L := by
    rw [← w513829]
    ring
  have w463900 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have w406896 : (N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) ≤ N ^ 2 * finrank ℚ L := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) w463900
  rw [w036682]
  nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hS0]

end w387988.w623502
