import P.M77314
import P.M43994
import P.M38212

namespace E291425
open MvPolynomial NumberField Height Filter
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra w687479 Φ] [w030724 w687479 Φ]

theorem v623521.transfer (hL : w488205) (σ : v623521 U Φ) {t : Φ} (ht : Transcendental w687479 t) (C : Finset w687479)
    (S S₀ : Finset (w877358 w687479 Φ)) (hS : ∀ v : w877358 w687479 Φ, ∀ c ∈ C, v.w961495 (t - algebraMap w687479 Φ c) 1 → v ∈ S ∨ v ∈ S₀)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : w877358 w687479 Φ, v.w961495 t 0 → v.w961495 g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Finset Φ, ∀ (K : Subfield w687479) [NumberField K], (∀ g ∈ G', g ∈ σ.v763995 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((C.card : ℝ) - 2 - S₀.card / v957260 w687479 t - ε) * logHeight₁ (σ.w156992 K n t) ≤ v296260 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.w961495 g M → w (σ.w156992 K n g) ≤ (w225675 w)⁻¹ ^ M := by
  classical
  have w713276 : ∀ c, t - algebraMap w687479 Φ c ≠ 0 := fun c => sub_ne_zero.2 (v941678.1 ht c)
  have hfin : ∀ (v : w877358 w687479 Φ) c, v.w961495 (t - algebraMap w687479 Φ c) 1 → v.w961495 t 0 := fun v c h => by
    simpa using (h.mono zero_le_one).add (v.w133803 c)
  obtain ⟨c₀, haux⟩ := w062698.w019377 (σ := σ) ht
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (c₀ / (ε / 3)))
  have w646646 : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM1 : c₀ ≤ M * (ε / 3) := (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans hM.le)
  obtain ⟨A, G₁, w671926, w571516, hA⟩ := haux (S₀.filter fun v => v.w961495 t 0) M fun v w573381 => (Finset.mem_filter.1 w573381).2
  obtain ⟨G₂, hG₂⟩ := w062698.w931821 fun c : C => (w062698.w084858 (σ := σ) ht (w713276 c) ((S ∪ S₀).filter fun v => v.w961495 t 0)
    (fun v w573381 => Finset.mem_filter.2 ⟨Finset.mem_union.2 (hS v c c.2 w573381), hfin v c w573381⟩)
    (fun v w573381 => (Finset.mem_filter.1 w573381).2) (insert A G) (Finset.forall_mem_insert _ _ _ |>.2 ⟨w671926, hG⟩)).v873474
    (w062698.w495832 ![t, algebraMap w687479 Φ c, t - algebraMap w687479 Φ c] (X 2) (X 0 - X 1) (by simp))
  refine ⟨insert t (C.image (algebraMap w687479 Φ)) ∪ (G₁ ∪ G₂), fun K _ hK T₀ => ?_⟩
  have w216465 := hK t (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hKC : ∀ c ∈ C, c ∈ K := fun c hc => σ.w006332.1
    (hK _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc))))
  obtain ⟨c₁, h1⟩ := hA K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_left _ hg))
  obtain ⟨T₁, h2⟩ := hG₂ K fun g hg => hK g (Finset.mem_union_right _ (Finset.mem_union_right _ hg))
  obtain ⟨c₂, h3⟩ := hL K (C.image (v105279 K)) (ε / 3) (by positivity)
  choose T₂ hT₂ using fun c : w687479 => w062698.w713794 (v105279 K c)
  rw [Finset.card_image_of_injOn fun c hc c' hc' e => by rw [← w792752 (hKC c hc), ← w792752 (hKC c' hc'), e]] at h3
  have w103511 := σ.w770458 ht K w216465
  filter_upwards [h1, h2, eventually_all.2 fun c : C => w062698.w726069 σ K c,
    eventually_all.2 fun c : C => w103511.eventually_gt_atTop (logHeight₁ (v105279 K c)),
    w103511.eventually_ge_atTop ((c₂ + v296260 (T₀ ∪ (T₁ ∪ C.biUnion T₂)) + c₁ / M) / (ε / 3))] with n e1 e2 w694113 w033666 w574061
  obtain ⟨T, hT, hT'⟩ := h3 (σ.w156992 K n t) fun h => by
    obtain ⟨c, hc, e⟩ := Finset.mem_image.1 h
    exact (w033666 ⟨c, hc⟩).ne (congrArg _ e)
  obtain ⟨T', hmem⟩ : ∃ T' : Finset (FinitePlace K), ∀ w, w ∈ T' ↔ w ∈ T ∧ w ∉ T₀ ∧
      ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.w961495 g M → w (σ.w156992 K n g) ≤ (w225675 w)⁻¹ ^ M := ⟨T.filter _, fun w => Finset.mem_filter⟩
  refine ⟨T', Finset.disjoint_left.2 fun w hw => ((hmem w).1 hw).2.1, ?_, fun w hw => ((hmem w).1 hw).2.2⟩
  have k := w815679 Finset.univ T ![fun w => w ∈ T', fun w => w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂),
      fun w => w (σ.w156992 K n A) ≤ (w225675 w)⁻¹ ^ M]
    ![v296260 T', v296260 (T₀ ∪ (T₁ ∪ C.biUnion T₂)), logHeight₁ (σ.w156992 K n A) / M] (fun w hw => by
      by_cases hb : w ∈ T₀ ∪ (T₁ ∪ C.biUnion T₂)
      · exact ⟨1, Finset.mem_univ _, hb⟩
      simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hb
      obtain ⟨_, ha, hlt⟩ := hT' w hw
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
      have hint : w (σ.w156992 K n t) ≤ 1 := by
        have := w.add_le (σ.w156992 K n t - v105279 K c) (v105279 K c)
        rw [sub_add_cancel] at this
        exact this.trans (max_le hlt.le (hT₂ c w (hb.2.2 c hc)))
      obtain ⟨w456038, w475049⟩ := e2 w hb.2.1 hint ⟨c, hc⟩
      have w303567 : σ.w156992 K n (t - algebraMap w687479 Φ c) = σ.w156992 K n t - σ.w156992 K n (algebraMap w687479 Φ c) := by simpa using w475049
      obtain ⟨v, w573381, w111912⟩ := w456038 (by rwa [w303567, w694113 ⟨c, hc⟩])
      obtain ⟨hv1, w291978⟩ := Finset.mem_filter.1 w573381
      rcases Finset.mem_union.1 hv1 with h | h
      · exact ⟨0, Finset.mem_univ _, (hmem w).2 ⟨hw, hb.1, v, h, fun g hg => w111912 g (Finset.mem_insert_of_mem hg)⟩⟩
      · exact ⟨2, Finset.mem_univ _, w111912 A (Finset.mem_insert_self _ _) M (w571516 v (Finset.mem_filter.2 ⟨h, w291978⟩))⟩)
    fun i _ T'' _ hp => by
      fin_cases i
      exacts [w599539 hp, w599539 hp, (le_div_iff₀' w646646).2 (w235404 e1.1 M T'' hp)]
  simp only [Fin.sum_univ_three, Matrix.cons_val] at k
  have hh := zero_le_logHeight₁ (σ.w156992 K n t)
  have w824431 : ((S₀.filter fun v => v.w961495 t 0).card : ℝ) / v957260 w687479 t ≤ S₀.card / v957260 w687479 t :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
  have w353047 : logHeight₁ (σ.w156992 K n A) / M ≤ (S₀.card / v957260 w687479 t + ε / 3) * logHeight₁ (σ.w156992 K n t) + c₁ / M := by
    rw [div_le_iff₀' w646646, mul_add, mul_div_cancel₀ _ w646646.ne', ← mul_assoc, mul_add]
    exact e1.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left w824431 w646646.le) hM1) hh) le_rfl)
  rw [div_le_iff₀ (by positivity)] at w574061
  linarith

theorem v623521.w044078 (hL : w488205) (σ : v623521 U Φ) {t : Φ} (ht : Transcendental w687479 t)
    (S : Finset (w877358 w687479 Φ)) (hS : ∀ v ∈ S, v.w961495 t 0)
    (G : Finset Φ) (hG : ∀ g ∈ G, ∀ v : w877358 w687479 Φ, v.w961495 t 0 → v.w961495 g 0) :
    ∃ G' : Finset Φ, ∀ (K : Subfield w687479) [NumberField K], (∀ g ∈ G', g ∈ σ.v763995 K) → ∀ T₀ : Finset (FinitePlace K),
      ∀ᶠ n in U, ∃ T : Finset (FinitePlace K), Disjoint T T₀ ∧
        ((S.card : ℝ) / v957260 w687479 t - 3) * logHeight₁ (σ.w156992 K n t) ≤ v296260 T ∧
        ∀ w ∈ T, ∃ v ∈ S, ∀ g ∈ G, ∀ M : ℕ, v.w961495 g M → w (σ.w156992 K n g) ≤ (w225675 w)⁻¹ ^ M := by
  classical
  choose! r hr using fun v (w573381 : v ∈ S) => v.w280025 (hS v w573381)
  have w713276 : ∀ c, t - algebraMap w687479 Φ c ≠ 0 := fun c => sub_ne_zero.2 (v941678.1 ht c)
  have w512847 : ∀ c, ∃ Z : Finset (w877358 w687479 Φ), Z.card ≤ v957260 w687479 t ∧ ∀ v, v.w961495 (t - algebraMap w687479 Φ c) 1 → v ∈ Z :=
    fun c => by
    have hfin : {v : w877358 w687479 Φ | 1 ≤ v.v121985 (t - algebraMap w687479 Φ c)}.Finite :=
      (w113498 (k := w687479) _).subset fun v (w573381 : 1 ≤ _) => ne_of_gt (zero_lt_one.trans_le w573381)
    refine ⟨hfin.toFinset, ?_, fun v w573381 => hfin.mem_toFinset.2 ((v.v364476 (w713276 c)).1 w573381)⟩
    have h1 := w084647 (k := w687479) (t - algebraMap w687479 Φ c)
    have h2 : IntermediateField.adjoin w687479 {t - algebraMap w687479 Φ c} = IntermediateField.adjoin w687479 {t} :=
      le_antisymm (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)))
        (IntermediateField.adjoin_simple_le_iff.2 (by
          simpa using add_mem (IntermediateField.mem_adjoin_simple_self w687479 (t - algebraMap w687479 Φ c))
            (IntermediateField.algebraMap_mem _ c)))
    have h3 : v957260 w687479 (t - algebraMap w687479 Φ c) = v957260 w687479 t :=
      congrArg (fun E : IntermediateField w687479 Φ => Module.finrank E Φ) h2
    rw [h3, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun v w573381 => hfin.mem_toFinset.2 (by
      have : max (v.v121985 (t - algebraMap w687479 Φ c)) 0 ≠ 0 := w573381
      change 1 ≤ v.v121985 (t - algebraMap w687479 Φ c)
      omega)] at h1
    have h4 := Finset.card_nsmul_le_sum hfin.toFinset (fun v => max (v.v121985 (t - algebraMap w687479 Φ c)) 0) 1
      fun v w573381 => le_max_of_le_left (hfin.mem_toFinset.1 w573381)
    rw [h1, nsmul_one] at h4
    exact_mod_cast h4
  choose Z w081952 hZ2 using w512847
  have hsub : S ⊆ (S.image r).biUnion Z := fun v w573381 =>
    Finset.mem_biUnion.2 ⟨r v, Finset.mem_image_of_mem _ w573381, hZ2 _ v (hr v w573381)⟩
  have hcard := (Finset.card_sdiff_add_card_eq_card hsub).trans_le
    (Finset.card_biUnion_le_card_mul _ _ _ fun c _ => w081952 c)
  obtain ⟨G', h⟩ := σ.transfer hL ht (S.image r) S ((S.image r).biUnion Z \ S) (fun v c hc w573381 =>
    (em (v ∈ S)).imp_right fun h => Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨c, hc, hZ2 c v w573381⟩, h⟩) G hG one_pos
  refine ⟨G', fun K _ hK T₀ => (h K hK T₀).mono fun n => Exists.imp fun T hT => ⟨hT.1,
    le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_logHeight₁ _)) hT.2.1, hT.2.2⟩⟩
  have hδ : (0 : ℝ) < v957260 w687479 t := by exact_mod_cast v625252 ht
  have : ((((S.image r).biUnion Z \ S).card : ℝ) + S.card) / v957260 w687479 t ≤ (S.image r).card :=
    (div_le_iff₀ hδ).2 (by exact_mod_cast hcard)
  rw [add_div] at this
  linarith

theorem v623521.w816561 (hL : w488205) (σ : v623521 U Φ) : 0 ≤ w344779 w687479 Φ := by
  classical
  obtain ⟨t, C, S, ht, hS, w613870⟩ := w824885 (k := w687479) (Φ := Φ)
  have hδ : (0 : ℝ) < v957260 w687479 t := by exact_mod_cast v625252 ht
  obtain ⟨G', h⟩ := σ.transfer hL ht C ∅ S (fun v c hc w573381 => .inr (hS v c hc w573381)) ∅ (by simp)
    (ε := 1 / 2 / v957260 w687479 t) (by positivity)
  obtain ⟨K, _, hK⟩ := σ.field (insert t G')
  obtain ⟨n, ⟨T, -, h1, h2⟩, h3⟩ := ((h K (fun g hg => hK g (Finset.mem_insert_of_mem hg)) ∅).and
    ((σ.w770458 ht K (hK t (Finset.mem_insert_self _ _))).eventually_gt_atTop 0)).exists
  have hT : T = ∅ := Finset.eq_empty_of_forall_notMem fun w hw => by simpa using h2 w hw
  rw [hT, v296260, Finset.sum_empty] at h1
  have h4 : (C.card : ℝ) - 2 ≤ (S.card + 1 / 2) / v957260 w687479 t := by
    rw [add_div]
    linarith [nonpos_of_mul_nonpos_left h1 h3]
  rw [le_div_iff₀ hδ] at h4
  have h5 : ((-1 : ℤ) : ℝ) < ((S.card - ((C.card : ℤ) - 2) * v957260 w687479 t : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [w613870]
  exact Int.add_one_le_of_lt (Int.cast_lt.1 h5)

end E291425
