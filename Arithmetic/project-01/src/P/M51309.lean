module
public import P.M95310
public import P.M84555
public import P.M04009
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

noncomputable section
namespace w439130.w611278.Dual
open NumberField IsDedekindDomain w681870
open scoped TensorProduct

namespace w465266

theorem w921856 {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (r i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

theorem w159405 {ι : Type*} (f : ι → EReal) (b : ι → ℝ) (hle : ∀ i, f i ≤ b i)
    (hfin : {i | 0 < b i}.Finite) : ∑' i, (f i).toENNReal ≠ ⊤ := by
  rw [tsum_eq_sum (s := hfin.toFinset) fun i hi => by
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_lt] at hi
    exact EReal.toENNReal_of_nonpos ((hle i).trans (EReal.coe_nonpos.2 hi))]
  exact ENNReal.sum_ne_top.2 fun i _ =>
    EReal.toENNReal_ne_top_iff.2 (ne_top_of_le_ne_top (EReal.coe_ne_top _) (hle i))

theorem w636967 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (m : w219925 L K g) (hreg : m.v703907) (b : HeightOneSpectrum (𝓞 L) → ℝ)
    (hle : ∀ w, m.w229363 w ≤ b w) (hfin : {w | 0 < b w}.Finite) : m.w309385 ≠ ⊥ := by
  have hP := w159405 m.w229363 b hle hfin
  have w075085 : ∀ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s) =
      ((1 / 2 * Real.log (m.w484065 s).toReal : ℝ) : EReal) := fun s => by
    rw [ENNReal.log_pos_real (hreg s).1.ne' (hreg s).2.ne, ← EReal.coe_mul]
  unfold w219925.w309385 w219925.w548492
  rw [Finset.sum_congr rfl fun s _ => w075085 s, ← w921856, Ne, EReal.neg_eq_bot_iff]
  refine (EReal.add_lt_top ?_ (EReal.coe_ne_top _)).ne
  have hN : -((∑' w, (-m.w229363 w).toENNReal : ENNReal) : EReal) ≤ 0 := by
    rw [EReal.neg_le, neg_zero]
    exact EReal.coe_ennreal_nonneg _
  refine ne_top_of_le_ne_top (fun h => hP (EReal.coe_ennreal_eq_top_iff.1 h)) ?_
  rw [sub_eq_add_neg]
  exact add_le_of_nonpos_right hN

theorem w701289 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {w₁ w₂ : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (h₁ : w886516 w₁ w')
    (h₂ : w886516 w₂ w') : w₁ = w₂ := by
  apply HeightOneSpectrum.ext
  ext r
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L), ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L),
    ← h₁, ← h₂]

theorem w984836 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (W : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L')) (hW : ∀ w, w886516 w (W w)) {c : L'}
    (hc : c ≠ 0) : {w | 0 < w823236 w (W w) c}.Finite := by
  have hinj : Set.InjOn W (W ⁻¹' (HeightOneSpectrum.Support (𝓞 L') c ∪ HeightOneSpectrum.Support (𝓞 L') c⁻¹)) :=
    fun w₁ _ w₂ _ h => w701289 (hW w₁) (by rw [h]; exact hW w₂)
  refine (((HeightOneSpectrum.Support.finite (𝓞 L') c).union
    (HeightOneSpectrum.Support.finite (𝓞 L') c⁻¹)).preimage hinj).subset ?_
  intro w hw
  by_contra hno
  simp only [Set.mem_preimage, Set.mem_union, HeightOneSpectrum.Support, Set.mem_setOf_eq, not_or,
    not_lt] at hno
  obtain ⟨h₁, h₂⟩ := hno
  rw [map_inv₀] at h₂
  have h0 : (W w).valuation L' c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have h1 : (W w).valuation L' c = 1 := le_antisymm h₁ ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h₂)
  have : w823236 w (W w) c = 0 := by simp [w823236, w316878, h1]
  exact lt_irrefl (0 : ℝ) (this ▸ hw)

theorem w967931 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ} (O : ValuationSubring K')
    {n : ℕ} (A : Fin n → K') (f : Fin n → Fin g → K') (hA : ∀ j, A j ∈ O) (hf : ∀ j i, f j i ∈ O) :
    ∃ (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
      ∑ j, A j • exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) =
        ∑ j, a j • exteriorPower.ιMulti K' g
          (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i)) := by
  classical
  refine ⟨fun j => if ∀ i, f j i ≠ 0 then A j * ∏ i, f j i else 0,
    fun j i => if h : f j i = 0 then 1 else Units.mk0 (f j i) h, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact mul_mem (hA j) (prod_mem fun i _ => hf j i)
    · exact O.zero_mem
  · refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs with hj
    · have hu : ∀ i, ((if h : f j i = 0 then 1 else Units.mk0 (f j i) h : K'ˣ) : K') = f j i := fun i => by
        rw [dif_neg (hj i)]
        rfl
      simp only [hu]
      rw [AlternatingMap.map_smul_univ, smul_smul, mul_assoc, ← Finset.prod_mul_distrib]
      simp [mul_inv_cancel₀, hj]
    · push_neg at hj
      obtain ⟨i, hi⟩ := hj
      rw [zero_smul, AlternatingMap.map_coord_zero _ i (by simp [hi]), smul_zero]

theorem w537263 {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] [Algebra K L]
    [Algebra K E] [Algebra L E'] [Algebra K E'] [Algebra E E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (hli : ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (algebraMap E E' ∘ x)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E')) := by
  classical
  set w208379 := Module.Basis.ofVectorSpace K E
  have hind : LinearIndependent L (algebraMap E E' ∘ w208379) := by
    rw [linearIndependent_iff_finset_linearIndependent]
    intro s
    have := hli s.card (w208379 ∘ Subtype.val ∘ s.equivFin.symm)
      ((w208379.linearIndependent.comp _ Subtype.val_injective).comp _ s.equivFin.symm.injective)
    exact (linearIndependent_equiv s.equivFin.symm).mp this
  set eq := TensorProduct.equivFinsuppOfBasisLeft (N := L) w208379
  have w240005 : ∀ i (n : L), eq.symm (Finsupp.single i n) = w208379 i ⊗ₜ n := by
    intro i n
    rw [LinearEquiv.symm_apply_eq]
    simp [eq]
  have key : ∀ f, Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E E')
      (IsScalarTower.toAlgHom K L E') (eq.symm f) = Finsupp.linearCombination L (algebraMap E E' ∘ w208379) f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
    | single i n =>
      rw [w240005, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.linearCombination_single,
        Algebra.smul_def, mul_comm]
      rfl
  intro x y h
  apply eq.injective
  apply hind
  rw [← key, ← key, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h]

end w465266

open w465266 w736610 in
public theorem w923030 : w716963 := by
  intro _ w630093 w748681 w862524 w397415 L K F _ _ _ _ _ _ a ψ w005232 g m hreg hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, w716154⟩ := hcov
  obtain ⟨hfin, w974735⟩ := w397415 L K F a ψ w005232
  obtain ⟨L₁, hL₁, w916902, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a' : L₁ →+* w687479 := algebraMap L₁ w687479
  have hab : a'.comp a₁ = a := RingHom.ext fun _ => rfl
  have hxb : v359387 L (fun j => (m.coord j : K)) := ((w748681 L K g).1 m).1
  obtain ⟨⟨K', _, _, _, hK'⟩, hcomp⟩ := w974735 L₁ a₁ a' hab
  obtain ⟨ψ', w754823, w943461, hrange⟩ := hcomp K' hK'
  have w395796 : c ∈ L₁ := w916902 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  set c₁ : L₁ := ⟨c, w395796⟩
  have hc₁ : c₁ ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  have w363611 : ψ' (algebraMap L₁ K' c₁) = algebraMap w687479 F c := by
    rw [← RingHom.comp_apply, w754823.1, RingHom.comp_apply]
    rfl
  have w404947 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, w943461]
  have w526254 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S w813340 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, w813340, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  have w119982 : ∀ O : ValuationSubring K', w052957 O (algebraMap L₁ K' c₁⁻¹) (m.w876779 L₁ K') := by
    intro O
    obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ').exists_le_valuationSubring
    obtain ⟨S, w813340, hSB⟩ := hcover B
    have hpre : ∀ z ∈ S, ∃ y ∈ O, ψ' y = z := fun z hz => by
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (w526254 S w813340 z hz)
      exact ⟨y, w620306 ψ' O B hB (hSB _ hz), rfl⟩
    obtain ⟨n, A, f, hmem, heq⟩ := w716154 S w813340
    choose A' hA' w505694 using fun j => hpre _ (hmem j).1
    choose f' hf' w213258 using fun j i => hpre _ ((hmem j).2 i)
    have hsum := ((w630093 L₁ K' w687479 F a' ψ' g (n + 1)
      (Fin.cons (algebraMap L₁ K' c₁ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
      (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') w754823.1).2 (w224607 a')
      ⟨_, w574684 hK' hxb⟩ ?_)
    · rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.cons_zero, Fin.cons_succ] at hsum
      rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
      simp only [v489398, neg_smul, neg_neg] at hsum
      obtain ⟨a'', u, ha'', hu⟩ := w967931 (L' := L₁) O A' f' hA' hf'
      refine ⟨n, a'', u, ha'', ?_⟩
      rw [← hu, ← hsum, w219925.w876779, smul_smul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one,
        one_mul]
      rfl
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, w363611, w404947, w505694]
      have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
        funext fun j => w404947 _
      have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (w213258 j)
      rw [hx']
      simp only [hf'']
      rw [heq]
      simp only [v489398, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]
  letI : Algebra L L₁ := a₁.toAlgebra
  letI : Algebra L K' := ((algebraMap L₁ K').comp a₁).toAlgebra
  haveI : IsScalarTower L L₁ K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun r => (RingHom.congr_fun hK'.1 r).symm
  have hW : ∀ w : HeightOneSpectrum (𝓞 L), ∃ w' : HeightOneSpectrum (𝓞 L₁), w886516 w w' := fun w => by
    obtain ⟨s, hs⟩ := (w862524 L a).1 w
    obtain ⟨w', hw'⟩ := (w862524 L₁ a').2.1 s
    exact ⟨w', w897831.w319734 hab hs hw'⟩
  choose W hW using hW
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L₁ K')) := by
    have e₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
    have e₂ : (algebraMap L₁ K').toAlgebra = ‹Algebra L₁ K'› := Algebra.algebra_ext _ _ fun _ => rfl
    have hli := hK'.2.1
    rw [e₁, e₂] at hli
    exact w537263 hli
  have htop : IntermediateField.adjoin L₁ (Set.range (algebraMap K K')) = ⊤ := by
    have hle : Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) ≤
        (IntermediateField.adjoin L₁ (Set.range (algebraMap K K'))).toSubfield :=
      Subfield.closure_le.mpr (Set.union_subset (by rintro _ ⟨l, rfl⟩; exact IntermediateField.algebraMap_mem _ l)
        (IntermediateField.subset_adjoin L₁ _))
    rw [hK'.2.2] at hle
    exact eq_top_iff.mpr fun y _ => hle (Subfield.mem_top y)
  have hbound : ∀ w, m.w229363 w ≤ ((w823236 w (W w) c₁⁻¹ : ℝ) : EReal) := fun w => by
    have hsup : (⨆ (O : ValuationSubring K')
        (_ : ∀ c' : L₁, algebraMap L₁ K' c' ∈ O ↔ (W w).valuation L₁ c' ≤ 1)
        (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
        sInf ((fun t : ℝ => (t : EReal)) '' m.w588572 (L' := L₁) (K' := K') w (W w) O)) ≤
        ((w823236 w (W w) c₁⁻¹ : ℝ) : EReal) :=
      iSup₂_le fun O _ => iSup_le fun _ => sInf_le ⟨_, ⟨c₁⁻¹, inv_ne_zero hc₁, w119982 O, rfl⟩, rfl⟩
    unfold w219925.w229363
    refine le_trans ?_ hsup
    exact iInf_le_of_le L₁ (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le K' (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
      (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (W w)
      (iInf_le_of_le hinj (iInf_le_of_le htop (iInf_le_of_le (hW w) le_rfl))))))))))))))
  exact w636967 m hreg (fun w => w823236 w (W w) c₁⁻¹) hbound
    (w984836 W hW (inv_ne_zero hc₁))

end w439130.w611278.Dual
