module
public import P.M18195
public import P.M75612

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w022137
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra w687479 F]

theorem w105044 {g : ℕ} (s : w267866) (v : Valuation F ℝ≥0) (a' : L' →+* w687479) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap w687479 F (a' c)) (hw' : s.w652623 a' w')
    (hG : w549286 s.v v (ψ' ∘ T')) : w481207 w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have w000881 : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [w000881, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end w022137

open w022137 Polynomial in
theorem w022137.w877738 (hL : w254637) : w575780 := by
  classical
  intro w694619 w525422 w855251 L K F _ _ _ _ _ _ a ψ w005232 g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, w754823, hψ, hS, w107972⟩ :=
    hL w694619 w855251 L K F a ψ w005232 g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (w525422 L' a').2.1 s
  have w351038 : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using w351038
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have w414016 : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap w687479 F (a' c) := fun c => congrArg (· c) w754823.1
  set O := (v.comap ψ').valuationSubring with w838685
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [w838685, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have w214820 := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : v359387 L' T' := ((w694619 L' K' F a' ψ' w754823 g φ' T').1).2 (by rw [w414016]; exact hE.frame.basis)
  have w685657 : w481207 w' T' O :=
    w105044 s v a' ψ' w' T' hsq hw' (by rw [w414016]; exact hE.w290733)
  have w887628 : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := w107972 x
    refine ⟨c, (w214820.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, w190203, w094685⟩ := hE.w346957 (ψ' x) ((hO x).1 hx)
    have w005232 : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, w414016]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [w005232] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, w005232] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← w214820.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← w214820.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', w494166, w003287⟩ :=
    w681870.w026205 L' K' g w' O T' hbasis.1 hbasis.2 w685657 w887628 hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, w754823, hψ, hw', w003287, w414016, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, w494166]
  exact hO x

public theorem w475620 : w575780 := w022137.w877738 w022137.w376060

end w439130.w611278.Dual
