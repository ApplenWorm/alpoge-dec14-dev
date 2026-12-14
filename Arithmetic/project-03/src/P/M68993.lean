module
public import P.M87805
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Computability.Partrec

@[expose] public section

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

private theorem w894566 {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℤ)
    {N : ℕ} (hP : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ d ∈ P.support, ∀ a, d a ≤ N := fun d hd a =>
    (monomial_le_degreeOf a hd).trans ((degreeOf_le_totalDegree P a).trans hP)
  have hinj : Set.InjOn (fun (d : σ →₀ ℕ) (a : σ) =>
      (⟨min (d a) N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1))) P.support := by
    intro d hd d' hd' h
    ext a
    have h1 := congrArg (fun f => ((f a : Fin (N + 1)) : ℕ)) h
    simp only at h1
    rwa [min_eq_left (hle d hd a), min_eq_left (hle d' hd' a)] at h1
  have := Finset.card_le_card_of_injOn _ (fun d _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_fin] using this

private theorem w964709 {σ : Type*} [Fintype σ] {N : ℕ}
    (q : Polynomial (MvPolynomial σ ℤ)) (hσ : Fintype.card σ ≤ N) (hq : q.natDegree ≤ N)
    (hc : ∀ k, (q.coeff k).totalDegree ≤ N ∧ ∀ a, |(q.coeff k).coeff a| ≤ N) :
    w160337 q ≤ 1 + (N : ℝ) ^ 2 * (N + 1) ^ N := by
  rw [w160337]
  gcongr
  have hk : ∀ k, ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)| ≤
      (N : ℝ) * (N + 1) ^ N := by
    intro k
    calc ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)|
        ≤ ∑ _d ∈ (q.coeff k).support, (N : ℝ) := Finset.sum_le_sum fun d _ => by
          rw [← Int.cast_abs]; exact_mod_cast (hc k).2 d
      _ = (q.coeff k).support.card * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℕ) ^ N : ℕ) * (N : ℝ) := by
          gcongr
          exact_mod_cast (w894566 _ (hc k).1).trans
            (Nat.pow_le_pow_right N.succ_pos hσ)
      _ = (N : ℝ) * (N + 1) ^ N := by push_cast; ring
  calc ∑ k ∈ Finset.range q.natDegree, ∑ d ∈ (q.coeff k).support, |((q.coeff k).coeff d : ℝ)|
      ≤ ∑ _k ∈ Finset.range q.natDegree, (N : ℝ) * (N + 1) ^ N := Finset.sum_le_sum fun k _ => hk k
    _ = q.natDegree * ((N : ℝ) * (N + 1) ^ N) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ N * ((N : ℝ) * (N + 1) ^ N) := by gcongr
    _ = (N : ℝ) ^ 2 * (N + 1) ^ N := by ring

private def w416651 (N : ℕ) : ℕ := N ^ 3 * (N + 1) ^ N + N + 1

private theorem w061991 : Computable w416651 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have w570746 : Primrec fun N : ℕ => N ^ 3 := w462571.comp Primrec.id (Primrec.const 3)
  have w137697 : Primrec fun N : ℕ => N ^ 3 * (N + 1) ^ N :=
    Primrec.nat_mul.comp w570746 (w462571.comp hsucc Primrec.id)
  have h : Primrec w416651 :=
    Primrec.succ.comp (Primrec.nat_add.comp w137697 Primrec.id)
  exact h.to_comp

public theorem w344276 : w457900 := by
  refine ⟨w416651, w061991, ?_⟩
  intro 𝒞 N hN L L' _ _ _ _ _ t y hrel
  obtain ⟨-, q, -, -, -, hq, hθ, hη, -⟩ := hN
  set K : ℝ := 1 + ∑ j, w160337 (q j)
  have hK1 : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => zero_le_one.trans (w583544 _))
  have w345919 : K ≤ Real.exp (w416651 N) := by
    refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc K ≤ 1 + ∑ _j : 𝒞.η, (1 + (N : ℝ) ^ 2 * (N + 1) ^ N) := by
          simp only [K]
          gcongr with j
          exact w964709 (q j) hθ (hq j).2.2.1 (hq j).2.2.2
      _ = 1 + Fintype.card 𝒞.η * (1 + (N : ℝ) ^ 2 * (N + 1) ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1 + N * (1 + (N : ℝ) ^ 2 * (N + 1) ^ N) := by gcongr
      _ = (w416651 N : ℝ) := by rw [w416651]; push_cast; ring
  refine ⟨fun s hs j => ?_, fun φ j => ?_⟩
  · have h := w277151 𝒞
      (w554425 𝒞 hrel (algebraMap L L' s)) j (q j) (hq j).2.1
    refine w012901 (fun a => ?_) (hq j).1 h
    have := (hs a).map (algebraMap L L').toIntAlgHom
    simpa [Cone.v668546, Cone.w071940] using this
  · have hφ : ∀ G ∈ 𝒞.I, aeval (fun i => φ (𝒞.w071940 t y i)) G = 0 := fun G hG => by
      have h := congrArg (fun p => φ.toIntAlgHom p) (hrel G hG)
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h
      simpa using h
    refine (w653479 _ _ _ hK1 fun c hc => ?_).trans
      (mul_le_mul_of_nonneg_right w345919 (pow_nonneg (Real.iSup_nonneg fun a => norm_nonneg _) _))
    have h := w277151 𝒞 (w554425 𝒞 hφ c) j (q j) (hq j).2.1
    refine (w260196 (hq j).1 (u := fun a => c * φ (algebraMap L L' (t a)))
      hc ?_).trans ?_
    · simpa [Cone.v668546, Cone.w071940, Function.comp_def] using h
    · refine le_add_of_nonneg_of_le zero_le_one ?_
      exact Finset.single_le_sum (f := fun j => w160337 (q j))
        (fun j _ => zero_le_one.trans (w583544 _)) (Finset.mem_univ j)

end w439130.w611278
