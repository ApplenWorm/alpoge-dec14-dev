import P.M83199
import P.M51030
import P.M58986
import P.M10314
import P.M16995

noncomputable section

open MvPolynomial Matrix

namespace w439130.w705092.w151119

open w438592.v647082.w424712 w438592.v647082.w796094
  w438592.v647082.w711170 w438592.v647082.w744783


variable {R : Type*} [CommRing R]

private theorem w241283 {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ w560193 n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem w645956 {δ : ℕ} (hδ : 2 ≤ δ) (α : w560193 (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem w360188 {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ w560193 n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (w241283.2 h')

private theorem w348421 {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (w637940 n α F j) = w637940 n α (map φ F) j := by
  simp only [w637940, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem w580263 {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : w530066 δ) :
    w678364 δ (map φ G) r = map φ (w678364 δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [w678364, pderiv_map]
  · simp only [w678364]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [w326265, w348421, pderiv_map]

private theorem w897832 {L : Type} [CommRing L] {δ : ℕ} {G : w042895 L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (w688034 δ) = G := by
  conv_rhs => rw [w360188 hG]
  simp [w688034, map_sum, map_monomial]

private theorem w416672 {L : Type} [CommRing L] {δ : ℕ} {G : w042895 L}
    (hG : G.IsHomogeneous δ) : v080867 (w376779 δ) G = (w383514 δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : v080867 (w376779 δ) G = ψ (w376779 δ) := rfl
  rw [this, w376779, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, w383514, w947286,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← w897832 hG]
  rw [w580263, coeff_map]

private theorem w129562 {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : w560193 n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [w360188 hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (w560193 n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem w960864 {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : w042895 L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (w564680 : w466165 G x = 0)
    (r : w530066 δ) : eval x (w678364 δ G r) = 0 := by
  have w579418 : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [w466165, coe_aeval_eq_eval] using congrFun w564680 i
  rcases r with ⟨i, β⟩ | α
  · simp [w678364, w579418]
  · exact w614024 (fun i => hG.pderiv) (w645956 hδ α) hx w579418

private theorem w210007 {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ w858932 δ) :
    β.degree = δ - 3 := by
  unfold w858932 at h
  split_ifs at h
  · exact w241283.1 h
  · simp at h

private theorem w847201 {L : Type} [Field L] [IsAlgClosed L] (w047883 : w364882)
    (hSo : w946769) {δ : ℕ} (hδ : 2 ≤ δ) {G : w042895 L} (hG : G.IsHomogeneous δ)
    (w579418 : ∀ x : Fin 3 → L, w466165 G x = 0 → x = 0) (c : w530066 δ → L)
    (hc : ∑ r, c r • w678364 δ G r = 0) : c = 0 := by
  set F : Fin 3 → w042895 L := fun i => pderiv i G with w517647
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    w579418 x (funext fun i => by simpa [w466165, coe_aeval_eq_eval] using hx i)
  have w522194 : ∀ α : w560193 (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra w713276
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : w530066 δ),
        c r • (monomial α.1 1 * w678364 δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply w480769 hF (w645956 hδ α')
        · have := w645956 hδ α; have := w645956 hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * w678364 δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * w678364 δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply w282217 hSo hF (w645956 hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ w713276, C_1, one_mul] at this
    exact this
  have w623877 : ∀ i (β : w858932 δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → w042895 L := fun i => ∑ β : w858932 δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (w047883 L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (w210007 β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [w522194, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [w678364]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact w623877 i β
  · exact w522194 α

private theorem w121435 {L : Type} [Field L] [IsAlgClosed L] (w047883 : w364882)
    (hSo : w946769) {δ : ℕ} (hδ : 2 ≤ δ) {G : w042895 L} (hG : G.IsHomogeneous δ) :
    (w383514 δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), w466165 G x = 0 := by
  have w908846 := w258473 hδ hG
  constructor
  · intro w557112
    by_contra hno
    push Not at hno
    have w579418 : ∀ x, w466165 G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, w573381, w230514⟩ := Matrix.exists_vecMul_eq_zero_iff.2 w557112
    apply w573381
    have hc := w847201 w047883 hSo hδ hG w579418 (fun r => v ((w931047 δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (w931047 δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ w560193 (2 * δ - 4)
      · have := congrFun w230514 ⟨ν, hν⟩
        simp only [vecMul, dotProduct, w383514, w947286, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (w931047 δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(w908846 r).coeff_eq_zero fun h => hν (w241283.2 h), mul_zero]
  · rintro ⟨x, hx, w564680⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ w560193 (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [w241283, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, w383514, w947286, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [w129562 (w908846 _) x]
      exact w960864 hδ hG hx w564680 _

theorem w089737 : w099134 := by
  intro w047883 hSo δ hδ
  refine ⟨w376779 δ, w044446 hδ,
    w305894 hδ, fun L _ _ G hG => ?_⟩
  rw [w416672 hG]
  exact w121435 w047883 hSo hδ hG

end w439130.w705092.w151119
