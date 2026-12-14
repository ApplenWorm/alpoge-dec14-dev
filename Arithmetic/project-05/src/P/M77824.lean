module
public import P.M37694

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w948294

section Cases
variable {f : w260135}

theorem v341076 (hd : 1 ≤ f.natDegree) : ι (derivative f) ≠ 0 := by
  rw [ι, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective w260135 E)]
  intro h
  have := derivative_eq_zero.1 h
  omega

theorem w365035 {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) z) :
    ∃ c ∈ w711283 f, c ≠ 0 ∧ ∃ g : w260135, algebraMap w260135 E g = c * z := by
  obtain ⟨p, hp, hpz⟩ := hz
  set q : E[X] := p.map (algebraMap (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) E) with w603913
  have hq : q.Monic := hp.map _
  have hden : ∀ i ∈ Finset.range (q.natDegree + 1),
      w581921 (w711283 f) w782830 (q.coeff i) := by
    intro i _
    rw [w603913, coeff_map]
    exact w179342 f (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (p.coeff i).2)
  obtain ⟨c, hc, hc0, w173639⟩ := w581921.v735358 (w561570 f) _ _ hden
  have hlift : q.scaleRoots c ∈ lifts (algebraMap w260135 E) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n q.natDegree with h | h | h
    · obtain ⟨e, he⟩ : ∃ e, q.natDegree - n = e + 1 := ⟨q.natDegree - n - 1, by omega⟩
      have e2 : q.coeff n * c ^ (q.natDegree - n) = c ^ e * (c * q.coeff n) := by
        rw [he]
        ring
      rw [e2]
      exact RingHom.mem_range.1 (w782830.mul_mem
        (w782830.pow_mem (w561570 f hc) e)
        (w173639 n (Finset.mem_range.2 (by omega))))
    · rw [h, hq.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, w544475⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff c).2 hq)
  have hqz : eval₂ (RingHom.id E) z q = 0 := by
    rw [w603913, eval₂_map, RingHom.id_comp]
    exact hpz
  have hint : IsIntegral w260135 (c * z) := by
    refine ⟨Q, w544475, ?_⟩
    rw [← eval_map, hQ]
    simpa using scaleRoots_eval₂_eq_zero (RingHom.id E) (s := c) hqz
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  exact ⟨c, hc, hc0, g, hg⟩

theorem w861640 (O : ValuationSubring E) (hk : ∀ c ∈ ℚ⟮ι f⟯, c ∈ O)
    (hx : ι (C X) ∉ O) {z : E} (hz : IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) z) :
    z ∈ O := by
  have hinv : (ι (C X))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hx
  have w799368 : ∀ w ∈ Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}, w ∈ O := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      rw [Set.mem_singleton_iff.1 hw]
      exact hinv
    | algebraMap c => exact hk _ c.2
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  let ρ : Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹} →+* O :=
    (algebraMap _ E).codRestrict O.toSubring (fun w => w799368 w w.2)
  obtain ⟨p, hp, hpz⟩ := hz
  have hint : IsIntegral O z := by
    refine ⟨p.map ρ, hp.map ρ, ?_⟩
    rw [eval₂_map]
    exact hpz
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hw]
  exact w.2

theorem w696444 (n : ℕ) (hn : n = f.natDegree) (φ : Fin n → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) φ) (hx : ∃ i, φ i = ι (C X))
    (hint : ∀ i, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) (φ i) ∧
      IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {(ι (C X))⁻¹}) (φ i / ι (C X))) :
    ∃ φ', w287646 f φ' := by
  subst hn
  have key : ∀ i, ∃ c : E, c ∈ w711283 f ∧ c ≠ 0 ∧ ∃ g : w260135, algebraMap w260135 E g = c * φ i ∧
      (φ i = ι (C X) → g = C X) := by
    intro i
    by_cases h : φ i = ι (C X)
    · exact ⟨1, (w711283 f).one_mem, one_ne_zero, C X, by rw [one_mul, h]; rfl, fun _ => rfl⟩
    · obtain ⟨c, hc, hc0, g, hg⟩ := w365035 (hint i).1
      exact ⟨c, hc, hc0, g, hg, fun h' => absurd h' h⟩
  choose c hc hc0 g hg hgx using key
  refine ⟨g, ?_, ?_, ?_⟩
  · let w : Fin f.natDegree → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, w156780 f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    convert hli.units_smul w using 1
    funext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    exact hg i
  · obtain ⟨i, hi⟩ := hx
    exact ⟨i, hgx i hi⟩
  · intro i O hO
    have e : ι (g i) / ι (C X) = c i * (φ i / ι (C X)) := by
      rw [← mul_div_assoc]
      exact congrArg (· / ι (C X)) (hg i)
    rw [e]
    exact mul_mem (hO.1 _ (w156780 f (hc i)))
      (w861640 O hO.1 hO.2 (hint i).2)

theorem w757813 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (i : ℕ) :
    (minpolyDiv (w859513 f) (ι X)).coeff i ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
  have hy : ι X ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have w734129 : ∀ j, algebraMap (w859513 f) E ((minpoly (w859513 f) (ι X)).coeff (j + 1)) ∈
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    rw [v980292 hf hd, w103370, coeff_sub, coeff_C_succ, sub_zero, coeff_map]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (w872875 f _)
  by_contra H
  have : ∀ j, (minpolyDiv (w859513 f) (ι X)).coeff (i + j) ∉
      Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    intro j
    induction j with
    | zero => exact H
    | succ j IH =>
      intro H'
      apply IH
      rw [coeff_minpolyDiv]
      exact add_mem (w734129 _) (mul_mem H' hy)
  apply this ((minpolyDiv (w859513 f) (ι X)).natDegree + 1)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact zero_mem _

theorem w608053 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : E)
    (hα : ∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (w859513 f) E (α * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) :
    ∃ c ∈ w711283 f, c ≠ 0 ∧ ∃ A : w260135, algebraMap w260135 E A = c * (α * ι (derivative f)) := by
  have : FiniteDimensional (w859513 f) E := (w508523 hf hd).finite
  have hfy := v341076 hd
  have hF : aeval (ι X) (derivative (minpoly (w859513 f) (ι X))) = ι (derivative f) := by
    rw [v980292 hf hd, w103370, derivative_sub, derivative_C, sub_zero, derivative_map,
      aeval_def,
      eval₂_map]
    exact w550478 _
  have w354342 : α * ι (derivative f) = ∑ i : Fin (w508523 hf hd).dim,
      (Algebra.trace (w859513 f) E (α * ι X ^ (i : ℕ)) : E) *
        (minpolyDiv (w859513 f) (ι X)).coeff (i : ℕ) := by
    conv_lhs => rw [← (w508523 hf hd).basis.traceDual.sum_repr α]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply, PowerBasis.coe_basis, w645632, hF, Algebra.smul_def,
      IntermediateField.algebraMap_apply]
    field_simp
  have hmem : α * ι (derivative f) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X), ι X} := by
    rw [w354342]
    refine Subalgebra.sum_mem _ fun i _ => mul_mem ?_ (w757813 hf hd i)
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (hα _ ((w483655 hf hd).pow _))
  obtain ⟨c, hc, hc0, w672386⟩ := w179342 f hmem
  obtain ⟨A, hA⟩ := RingHom.mem_range.1 w672386
  exact ⟨c, hc, hc0, A, hA⟩

theorem w625894 (hf : f.Monic) (hd : 1 ≤ f.natDegree) (α : Fin 2 → E)
    (hli : LinearIndependent (ℚ⟮ι f⟯) α)
    (h : ∀ i, (∀ g : E, IsIntegral (Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) g →
      (Algebra.trace (w859513 f) E (α i * g) : E) ∈ Algebra.adjoin (ℚ⟮ι f⟯) {ι (C X)}) ∧
      ∀ O : ValuationSubring E, (∀ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c ∈ O) → ι (C X) ∉ O →
        O.valuation (ι (C X) * α i) < 1) :
    ∃ A : Fin 2 → w260135, LinearIndependent (ℚ⟮ι f⟯) (fun i => ι (A i)) ∧
      ∀ i, w580133 f (A i) := by
  choose c hc hc0 A hA using fun i => w608053 hf hd (α i) (h i).1
  have hfy := v341076 hd
  refine ⟨A, ?_, fun i O hO => ?_⟩
  · let w : Fin 2 → (ℚ⟮ι f⟯)ˣ := fun i =>
      Units.mk0 ⟨c i, w156780 f (hc i)⟩
        (fun h0 => hc0 i (congrArg Subtype.val h0))
    have w441061 : LinearMap.ker (LinearMap.mulRight (ℚ⟮ι f⟯) (ι (derivative f))) = ⊥ :=
      LinearMap.ker_eq_bot.2 (mul_left_injective₀ hfy)
    convert (hli.units_smul w).map' _ w441061 using 1
    funext i
    rw [Function.comp_apply, LinearMap.mulRight_apply, Pi.smul_apply', Units.smul_def,
      Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
    change algebraMap w260135 E (A i) = _
    rw [hA, mul_assoc]
  · have e : ι (C X) * ι (A i) / ι (derivative f) = c i * (ι (C X) * α i) := by
      change ι (C X) * algebraMap w260135 E (A i) / ι (derivative f) = _
      rw [hA]
      field_simp
    rw [e, map_mul]
    calc O.valuation (c i) * O.valuation (ι (C X) * α i)
        ≤ 1 * O.valuation (ι (C X) * α i) :=
          mul_le_mul_left (O.valuation_le_one ⟨_, hO.1 _ (w156780 f (hc i))⟩) _
      _ < 1 := by
          rw [one_mul]
          exact (h i).2 O (fun c => hO.1 _ c.2) hO.2

end Cases

end w948294

open w948294 in
theorem w045436 : w948294 := by
  intro R f hf hd hc
  have hfin : FiniteDimensional (w859513 f) E := (w508523 hf hd).finite
  have w005232 : ∀ z : E, IsAlgebraic (ℚ⟮ι f⟯) z → ∃ c : ℚ⟮ι f⟯, algebraMap (ℚ⟮ι f⟯) E c = z :=
    fun z hz => ⟨⟨z, hc z hz⟩, rfl⟩
  rcases R (ℚ⟮ι f⟯) E (ι (C X)) (v210651 hd) hfin w005232 with ⟨φ, hli, hx, hint⟩ | ⟨α, hli, h⟩
  · exact Or.inl (w696444 _ (v596929 hf hd) φ hli hx hint)
  · exact Or.inr (w625894 hf hd α hli h)

end w439130.v648205.w308999
