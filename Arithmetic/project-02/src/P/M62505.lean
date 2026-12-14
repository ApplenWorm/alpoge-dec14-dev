module

public import P.M34677

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.w966260.v542217 (w007973)

namespace v754175
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : v754175 ι κ c p)
  (K : Type) [Field K]

omit [Fintype ι] [Fact p.Prime] in
private theorem w461043 (d r : w007973 K 2 ι) (Q q : Polynomial (Polynomial (w007973 K 2 ι))) :
    ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p)
      ((algebraMap _ (Polynomial (Polynomial _)) r * Q + Polynomial.X ^ p * q).coeff j)) =
      r * ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p) (Q.coeff j)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : ¬p ≤ j := not_le.2 (Finset.mem_range.1 hj)
  simp [Polynomial.coeff_X_pow_mul', hj, Polynomial.algebraMap_apply, Polynomial.reflect_C_mul]

omit [Fact p.Prime] in
private theorem w087503 {L A : Type} [CommRing A] [Algebra K A] (z : w300491 p L A) (l : L) :
    ev K _ z ((w317477 p (fun _ : L => 2) K l).coeff 0) = (z l).coeff 0 := by
  simp only [w317477, WittVector.coeff_mk]
  exact aeval_X _ _

private theorem w509955 (l : ι) :
    Polynomial.X ∣ ev K _ (S.w467127 K) ((w418905 p K (S.η l)).coeff 0) := by
  have hη : S.η l ∈ Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) := by
    refine mem_ideal_span_X_image.2 fun m hm => ?_
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 (S.support l m hm).1)
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  let φ : MvPolynomial (ι ⊕ Option κ) ℤ →+* Polynomial (Polynomial (w007973 K 2 ι)) :=
    (ev K (fun _ : ι ⊕ Option κ => 2) (S.w467127 K)).toRingHom.comp
      (WittVector.constantCoeff.comp (aeval (w317477 p (fun _ : ι ⊕ Option κ => 2) K)).toRingHom)
  have hle : Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) ≤ Ideal.comap φ (Ideal.span {Polynomial.X}) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.mem_span_singleton.2 ⟨Polynomial.C (Polynomial.C
      ((w418905 p K (S.ρ i)).coeff 0)), ?_⟩
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      WittVector.constantCoeff_apply, w087503]
    dsimp only [w467127]
    rw [WittVector.teichmuller_coeff_zero]
  exact Ideal.mem_span_singleton.1 (hle hη)

private theorem w299563 (l : ι) :
    ev K _ (S.w467127 K) (S.shift K ((w317477 p (fun _ : ι => 2) K l).coeff 0)) =
      algebraMap _ _ ((w317477 p (fun _ : ι => 2) K l).coeff 0) +
        ev K _ (S.w467127 K) ((w418905 p K (S.η l)).coeff 0) := by
  rw [shift, w087503, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
    map_add, w087503]
  simp [w467127, Polynomial.algebraMap_apply, WittVector.map_coeff]

private theorem w118620 [CharP K p] (h : MvPolynomial ι ℤ) :
    ∃ q, ev K _ (S.w467127 K) (S.shift K (w899055 p K h)) =
      algebraMap _ _ (w899055 p K h) + Polynomial.X ^ p * q := by
  set I : Ideal (Polynomial (Polynomial (w007973 K 2 ι))) := Ideal.span {Polynomial.X}
  let Φ : w007973 K 2 ι →+* Polynomial (Polynomial (w007973 K 2 ι)) :=
    ((ev K _ (S.w467127 K)).comp (S.shift K)).toRingHom
  let Ψ : w007973 K 2 ι →+* Polynomial (Polynomial (w007973 K 2 ι)) := algebraMap _ _
  have key : ((Ideal.Quotient.mk I).comp Φ).comp (aeval (R := ℤ) fun l =>
      (w317477 p (fun _ : ι => 2) K l).coeff 0).toRingHom =
      ((Ideal.Quotient.mk I).comp Ψ).comp (aeval (R := ℤ) fun l =>
        (w317477 p (fun _ : ι => 2) K l).coeff 0).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun l => ?_
    obtain ⟨e, he⟩ := S.w509955 K l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Ideal.Quotient.eq]
    change ev K _ (S.w467127 K) (S.shift K _) - algebraMap _ _ _ ∈ I
    rw [w299563, he, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg (· h) key))
  refine ⟨r ^ p, ?_⟩
  have hb : w899055 p K h = aeval (fun l => (w317477 p (fun _ : ι => 2) K l).coeff 0) h ^ p := by
    rw [w899055, w418905]
    congr 1
    change (WittVector.constantCoeff (p := p) (R := w007973 K 2 ι)).toIntAlgHom (aeval _ h) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hr' := sub_eq_iff_eq_add'.1 hr
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr'
  change Φ (w899055 p K h) = Ψ (w899055 p K h) + _
  rw [hb, map_pow, map_pow, hr', add_pow_char, mul_pow]

end v754175

open v754175 in
theorem w886364 : w907210 := by
  intro ι κ _ _ c p _ S K _ _
  refine ⟨⟨fun A B => ?_, fun a A => ?_⟩, fun h A => ?_⟩
  · simp [v209279, Polynomial.reflect_add, Finset.sum_add_distrib]
  · have ha := w461043 (p := p) K ((w418905 p K S.Δ).coeff 0) (algebraMap K _ a)
      (ev K _ (S.w467127 K) (S.shift K A)) 0
    rw [mul_zero, add_zero, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      ← Algebra.smul_def] at ha
    simpa [v209279] using ha
  · obtain ⟨q, hq⟩ := S.w118620 K h
    rw [v209279, map_mul, map_mul, hq, add_mul, mul_assoc, w461043, v209279]

end w439130.w250134.w618655
