module
public import P.M13879
import Mathlib.Analysis.Polynomial.CauchyBound

noncomputable section

namespace w439130.w611278

open MvPolynomial

private theorem w672805 {σ S : Type*} [CommRing S] {w : σ → ℕ}
    {m : ℕ} {P : MvPolynomial σ ℤ} (hP : P.IsWeightedHomogeneous w m) (c : S) (x : σ → S) :
    aeval (fun i => c ^ w i * x i) P = c ^ m * aeval x P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have hc : (d.prod fun i k => (c ^ w i) ^ k) = c ^ m := by
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [smul_eq_mul, ← pow_mul, mul_comm]
  rw [aeval_monomial, aeval_monomial, ← hc]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem w554425 (𝒞 : Cone) {S : Type*} [CommRing S]
    {x : 𝒞.θ ⊕ 𝒞.η → S} (hx : ∀ G ∈ 𝒞.I, aeval x G = 0) (c : S) :
    ∀ G ∈ 𝒞.I, aeval (fun i => c ^ 𝒞.v668546 i * x i) G = 0 := by
  classical
  intro G hG
  rw [← finsum_weightedHomogeneousComponent 𝒞.v668546 G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [w672805
    (weightedHomogeneousComponent_isWeightedHomogeneous m G)]
  exact mul_eq_zero_of_right _ (hx _ (𝒞.w582376 G hG m))

private theorem w277151 (𝒞 : Cone) {S : Type*} [CommRing S]
    {x : 𝒞.θ ⊕ 𝒞.η → S} (hx : ∀ G ∈ 𝒞.I, aeval x G = 0) (j : 𝒞.η)
    (q : Polynomial (MvPolynomial 𝒞.θ ℤ))
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I) :
    q.eval₂ (aeval (x ∘ Sum.inl)).toRingHom (x (.inr j)) = 0 := by
  have h := hx _ hq
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  convert h using 2
  · ext p <;> simp
  · simp

private theorem w012901 {σ B : Type*} [CommRing B] {u : σ → B}
    (hu : ∀ a, IsIntegral ℤ (u a)) {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.Monic) {z : B}
    (hz : q.eval₂ (aeval u).toRingHom z = 0) : IsIntegral ℤ z := by
  let v : σ → integralClosure ℤ B := fun a => ⟨u a, hu a⟩
  have w573381 : (algebraMap (integralClosure ℤ B) B).comp (aeval v).toRingHom = (aeval u).toRingHom :=
    MvPolynomial.ringHom_ext (fun n : ℤ => by simp [eq_intCast]) (fun a => by simp [v])
  refine isIntegral_trans (R := ℤ) (A := integralClosure ℤ B) z
    ⟨q.map (aeval v).toRingHom, hq.map _, ?_⟩
  rw [Polynomial.eval₂_map, w573381, hz]

private theorem w694409 {σ : Type*} (P : MvPolynomial σ ℤ) {u : σ → ℂ}
    (hu : ∀ a, ‖u a‖ ≤ 1) : ‖aeval u P‖ ≤ ∑ d ∈ P.support, |(P.coeff d : ℝ)| := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [aeval_monomial, norm_mul, algebraMap_int_eq, eq_intCast, Complex.norm_intCast]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu i)

private def w160337 {σ : Type*} (q : Polynomial (MvPolynomial σ ℤ)) : ℝ :=
  1 + ∑ k ∈ Finset.range q.natDegree, ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)|

private theorem w583544 {σ : Type*} (q : Polynomial (MvPolynomial σ ℤ)) :
    1 ≤ w160337 q :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem w260196 {σ : Type*} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : q.Monic) {u : σ → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) {z : ℂ}
    (hz : q.eval₂ (aeval u).toRingHom z = 0) : ‖z‖ ≤ w160337 q := by
  set q' := q.map (aeval u).toRingHom
  have hq' : q'.Monic := hq.map _
  have w432456 : q'.IsRoot z := by rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact hz
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hq'.ne_zero w432456
  rw [Polynomial.cauchyBound, hq'.leadingCoeff, nnnorm_one, div_one, hq.natDegree_map] at h
  have hsup : (Finset.range q.natDegree).sup (fun k => ‖q'.coeff k‖₊) ≤
      ∑ k ∈ Finset.range q.natDegree, ‖q'.coeff k‖₊ :=
    Finset.sup_le fun k hk => Finset.single_le_sum (f := fun k => ‖q'.coeff k‖₊)
      (fun _ _ => bot_le) hk
  have h2 : ‖z‖ < ∑ k ∈ Finset.range q.natDegree, ‖q'.coeff k‖ + 1 := by
    have := h.trans_le (add_le_add_left hsup 1)
    rw [← NNReal.coe_lt_coe] at this
    simpa using this
  refine h2.le.trans ?_
  rw [w160337, add_comm]
  gcongr with k
  rw [Polynomial.coeff_map]
  exact w694409 _ hu

private theorem w653479 {ι : Type*} [Finite ι] (v : ι → ℂ) (z : ℂ) (w : ℕ)
    {K : ℝ} (hK : 1 ≤ K) (h : ∀ c : ℂ, (∀ a, ‖c * v a‖ ≤ 1) → ‖c ^ w * z‖ ≤ K) :
    ‖z‖ ≤ K * (⨆ a, ‖v a‖) ^ w := by
  set M := ⨆ a, ‖v a‖
  have w646646 : 0 ≤ M := Real.iSup_nonneg fun a => norm_nonneg _
  have w573381 : ∀ a, ‖v a‖ ≤ M := fun a => le_ciSup (f := fun a => ‖v a‖) (Finite.bddAbove_range _) a
  rcases w646646.eq_or_lt with hM | hM
  · have w961853 : ∀ a, v a = 0 := fun a => norm_le_zero_iff.mp (hM ▸ w573381 a)
    have h' : ∀ c : ℂ, ‖c ^ w * z‖ ≤ K := fun c => h c fun a => by simp [w961853 a]
    rcases Nat.eq_zero_or_pos w with hw | hw
    · simpa [hw] using h' 1
    · rw [← hM, zero_pow hw.ne', mul_zero]
      by_contra hz
      replace hz := lt_of_not_ge hz
      set c : ℝ := (K + 1) / ‖z‖ + 1
      have hc1 : 1 ≤ c := le_add_of_nonneg_left (div_nonneg (by linarith) hz.le)
      have h1 := h' c
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      have h2 : c ≤ c ^ w := le_self_pow₀ hc1 hw.ne'
      have h3 : K + 1 ≤ c * ‖z‖ := by
        rw [add_mul, div_mul_cancel₀ _ hz.ne']
        linarith [norm_nonneg z]
      nlinarith [norm_nonneg z]
  · have h1 := h ((M⁻¹ : ℝ) : ℂ) fun a => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      exact inv_mul_le_one_of_le₀ (w573381 a) hM.le
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM.le),
      inv_pow] at h1
    rwa [inv_mul_le_iff₀ (pow_pos hM w), mul_comm] at h1

public theorem w316581 : w068067 := by
  intro 𝒞
  choose q hqm w403134 using 𝒞.integral
  refine ⟨Real.log (1 + ∑ j, w160337 (q j)), ?_⟩
  intro L L' _ _ _ _ _ t y hrel
  have hK0 : 0 < 1 + ∑ j, w160337 (q j) :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun j _ => zero_le_one.trans (w583544 _))
  refine ⟨fun s hs j => ?_, fun φ j => ?_⟩
  · have h := w277151 𝒞
      (w554425 𝒞 hrel (algebraMap L L' s)) j (q j) (w403134 j)
    refine w012901 (fun a => ?_) (hqm j) h
    have := (hs a).map (algebraMap L L').toIntAlgHom
    simpa [Cone.v668546, Cone.w071940] using this
  · have hφ : ∀ G ∈ 𝒞.I, aeval (fun i => φ (𝒞.w071940 t y i)) G = 0 := fun G hG => by
      have h := congrArg (fun p => φ.toIntAlgHom p) (hrel G hG)
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
      simpa using h
    rw [Real.exp_log hK0]
    refine w653479 _ _ _ ?_ fun c hc => ?_
    · exact le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => zero_le_one.trans (w583544 _))
    · have h := w277151 𝒞 (w554425 𝒞 hφ c) j (q j) (w403134 j)
      refine (w260196 (hqm j) (u := fun a => c * φ (algebraMap L L' (t a)))
        hc ?_).trans ?_
      · simpa [Cone.v668546, Cone.w071940, Function.comp_def] using h
      · refine le_add_of_nonneg_of_le zero_le_one ?_
        exact Finset.single_le_sum (f := fun j => w160337 (q j))
          (fun j _ => zero_le_one.trans (w583544 _)) (Finset.mem_univ j)

end w439130.w611278
