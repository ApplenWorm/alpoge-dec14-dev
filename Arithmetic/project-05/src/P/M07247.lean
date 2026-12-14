module
public import P.M59692
public import P.M22872

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w097616
variable (S : w192698)

def v064536 (o o' : Fin (S.r + 1)) : Set (MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) :=
  Set.range (fun i => rename (Sum.inl ∘ Sum.inl) (S.ρ i)) ∪ Set.range (fun i => rename (Sum.inl ∘ Sum.inr) (S.ρ i)) ∪
    {X (Sum.inr false) * X (Sum.inl (Sum.inl o)) - 1, X (Sum.inr true) * X (Sum.inl (Sum.inr o')) - 1} ∪
    {q | ∃ j w696705, S.ω.Λ w696705 = ∅ ∧ q = rename Sum.inl (S.G.law j w696705)}

theorem w307008 {o o' : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅) (ho' : S.ω.Λ o' = ∅) :
    Ideal.span (v064536 S o o') = ⊤ := by
  by_contra w713276
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ S.k M) ∘ X
  have w579418 : ∀ q ∈ v064536 S o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ S.k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have hunit : ∀ (b : Bool) (s : Fin (S.r + 1) ⊕ Fin (S.r + 1)),
      X (Sum.inr b) * X (Sum.inl s) - 1 ∈ v064536 S o o' → e (Sum.inl s) ≠ 0 := by
    intro b s hs h0
    have h := w579418 _ hs
    rw [map_sub, map_mul, aeval_X, aeval_X, map_one, h0, mul_zero, zero_sub, neg_eq_zero] at h
    exact one_ne_zero h
  have hx : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inl) (S.ρ i) = 0 := fun i => by
    have h := w579418 _ (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  have hy : ∀ i, aeval ((e ∘ Sum.inl) ∘ Sum.inr) (S.ρ i) = 0 := fun i => by
    have h := w579418 _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    rw [aeval_rename] at h
    exact h
  obtain ⟨P, hP⟩ := w473788.v294081.w345183 S.homogeneous hx
    ⟨o, ho, hunit false _ (Or.inl (Or.inr (Or.inl rfl)))⟩
  obtain ⟨Q, hQ⟩ := w473788.v294081.w345183 S.homogeneous hy
    ⟨o', ho', hunit true _ (Or.inl (Or.inr (Or.inr rfl)))⟩
  obtain ⟨j, l, hjl⟩ := S.G.complete _ P Q _ _ hP hQ
  obtain ⟨w696705, w343778, hz⟩ := (S.G.sound _ P Q _ _ hP hQ j l hjl).v283658
  apply hz
  have h := w579418 _ (Or.inr ⟨j, w696705, w343778, rfl⟩)
  rw [aeval_rename] at h
  rw [Sum.elim_comp_inl_inr]
  exact h

theorem w037646 : ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) →
    ∀ (p q : S.G.v294081 S.E) x y, p.v753664 x → q.v753664 y → S.v661921 O x → S.v661921 O y →
      ∃ j, S.v661921 O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
  classical
  have hc : ∀ o o' : Fin (S.r + 1), ∃ (n : ℕ)
      (f g : Fin n → MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k),
      S.ω.Λ o = ∅ → S.ω.Λ o' = ∅ → (∀ i, g i ∈ v064536 S o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : S.ω.Λ o = ∅ ∧ S.ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial ((Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool) S.k) ∈ Ideal.span (v064536 S o o') := by
        rw [w307008 S h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  refine ⟨(Finset.univ.biUnion fun p : Fin (S.r + 1) × Fin (S.r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs.image (algebraMap S.k S.E)) ∪
    (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) => (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)),
    fun O hT p q x y hp hq hx hy => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap S.k S.E t ∈ O := fun o o' i t ht =>
    hT _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ht⟩⟩))
  have w451795 : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := fun j l t ht =>
    hT _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _,
      Finset.mem_image_of_mem _ ht⟩))
  obtain ⟨w538510, o, ho, hxo⟩ := hx
  obtain ⟨w598112, o', ho', hyo⟩ := hy
  obtain ⟨hg, hfg'⟩ := hfg o o' ho ho'
  have w723147 : x o ≠ 0 := fun h => by simp [h] at hxo
  have w142184 : y o' ≠ 0 := fun h => by simp [h] at hyo
  set w : (Fin (S.r + 1) ⊕ Fin (S.r + 1)) ⊕ Bool → S.E :=
    Sum.elim (Sum.elim x y) fun b => if b then (y o')⁻¹ else (x o)⁻¹ with hw
  have w866779 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [w538510, w598112]
  have w322930 : ∀ s, w s ∈ O := by
    rintro (s | (_ | _))
    · exact w866779 s
    · rw [← O.valuation_le_one_iff]
      simp [hw, hxo]
    · rw [← O.valuation_le_one_iff]
      simp [hw, hyo]
  have hrel : ∀ q ∈ v064536 S o o', aeval w q = 0 ∨
      ∃ j w696705, S.ω.Λ w696705 = ∅ ∧ aeval w q = aeval (Sum.elim x y) (S.G.law j w696705) := by
    rintro q (((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | ⟨j, w696705, w343778, rfl⟩)
    · left
      rw [aeval_rename]
      exact w473788.v294081.v753664.v754373 S.homogeneous hp i
    · left
      rw [aeval_rename]
      exact w473788.v294081.v753664.v754373 S.homogeneous hq i
    · left
      rcases hq with rfl | rfl
      · simp [hw, w723147]
      · simp [hw, w142184]
    · exact Or.inr ⟨j, w696705, w343778, by rw [aeval_rename]; rfl⟩
  obtain ⟨j, w696705, w343778, hv1⟩ : ∃ j w696705, S.ω.Λ w696705 = ∅ ∧
      1 ≤ O.valuation (aeval (Sum.elim x y) (S.G.law j w696705)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval w (f o o' i) * aeval w (g o o' i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases hrel _ (hg i) with h0 | ⟨j, w696705, w343778, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2
          (w794795.w713358 O _ (hf o o' i) w322930))).trans_lt (hno j w696705 w343778)
    have h1 := congrArg (aeval w) hfg'
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨j, fun l => w794795.w713358 O _ (w451795 j l) w866779, w696705, w343778,
    le_antisymm ((O.valuation_le_one_iff _).2 (w794795.w713358 O _ (w451795 j w696705) w866779)) hv1⟩

end w097616

theorem w664530 : w097616 := by
  intro S
  classical
  obtain ⟨T, hT⟩ := w097616.w037646 S
  obtain ⟨w737203, w868186, hz₀⟩ := (0 : S.G.v294081 S.k).2.2
  set z₀ := (0 : S.G.v294081 S.k).1.rep
  refine ⟨T ∪ (Finset.univ.biUnion fun p : Fin S.G.n × Fin (S.r + 1) =>
      (S.G.law p.1 p.2).coeffs.image (algebraMap S.k S.E)) ∪
    Finset.univ.image (fun l => algebraMap S.k S.E (z₀ l / z₀ w737203)), fun O hO => ⟨fun j l α => ?_, ?_,
      hT O fun t ht => hO t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))⟩⟩
  · by_cases h : α ∈ (S.G.law j l).support
    · exact hO _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(j, l),
        Finset.mem_univ _, Finset.mem_image_of_mem _ (coeff_mem_coeffs _ (mem_support_iff.1 h))⟩)))
    · rw [notMem_support_iff.1 h, map_zero]
      exact O.zero_mem
  · have h := S.G.w508735 S.homogeneous (Algebra.ofId S.k S.E) (w473788.v294081.w627354 (0 : S.G.v294081 S.k))
    rw [map_zero] at h
    have hu : (algebraMap S.k S.E (z₀ w737203))⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero _).2 hz₀)
    have w573381 : ∀ l, (algebraMap S.k S.E (z₀ w737203))⁻¹ * algebraMap S.k S.E (z₀ l) =
        algebraMap S.k S.E (z₀ l / z₀ w737203) := fun l => by
      rw [map_div₀, div_eq_inv_mul]
    refine ⟨_, h.smul hu, fun l => ?_, w737203, w868186, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact hO _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, (w573381 l).symm⟩))
    · have h1 : (algebraMap S.k S.E (z₀ w737203))⁻¹ * algebraMap S.k S.E (z₀ w737203) = 1 :=
        inv_mul_cancel₀ ((map_ne_zero _).2 hz₀)
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.ofId_apply]
      exact (congrArg O.valuation h1).trans (map_one _)

end w387988.w430892
