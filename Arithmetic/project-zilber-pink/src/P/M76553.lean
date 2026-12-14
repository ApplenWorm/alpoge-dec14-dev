import Mathlib
import P.M76825
import P.M97975
import P.M40863
import P.M90807
import P.M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.E.w062303

open Metric

noncomputable section

theorem w098244 : IsOpen v017302 := isOpen_lt continuous_const Complex.continuous_im

theorem w273278 : IsPreconnected v017302 := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem w936754 : Complex.I ∈ v017302 := by
  show (0 : ℝ) < Complex.I.im
  simp

theorem w640777 {n : ℕ} (P : w558414 n) : Indep P ∅ := by
  intro Q hQ
  have : IsEmpty (↥(∅ : Finset (Fin n))) := ⟨fun x => (Finset.notMem_empty x.1 x.2).elim⟩
  have h0 := hQ Complex.I w936754
  rw [MvPolynomial.eq_C_of_isEmpty Q] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

def v034202 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) : MvPolynomial (Fin n) ℂ :=
  Φ.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X k)) (MvPolynomial.X i)

theorem w245709 {n : ℕ} (a : Polynomial ℂ) (k : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X k) a) = a.eval (x k) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m c => simp [Polynomial.eval₂_monomial]

theorem w617966 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (k i : Fin n) (x : Fin n → ℂ) :
    MvPolynomial.eval x (v034202 Φ k i) = Polynomial.evalEval (x k) (x i) Φ := by
  unfold v034202
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial m a =>
    simp [Polynomial.eval₂_monomial, Polynomial.evalEval, w245709]

def v957874 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) K :=
  ∑ m ∈ Ψ.support, MvPolynomial.monomial m (ℓ (Ψ.coeff m))

theorem w592333 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (ℓ : Module.Dual K ℂ)
    (Ψ : MvPolynomial (Fin n) ℂ) (z : Fin n → K) :
    MvPolynomial.eval z (v957874 ℓ Ψ) = ℓ (MvPolynomial.eval (toC z) Ψ) := by
  rw [MvPolynomial.eval_eq' (toC z) Ψ]
  unfold v957874
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [MvPolynomial.eval_monomial, Finsupp.prod_pow]
  have h : (∏ j, toC z j ^ m j) = algebraMap K ℂ (∏ j, z j ^ m j) := by
    simp [toC, map_prod, map_pow]
  have h2 : Ψ.coeff m * algebraMap K ℂ (∏ j, z j ^ m j) = (∏ j, z j ^ m j) • Ψ.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [h, h2, map_smul, smul_eq_mul, mul_comm]

theorem w005144 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (y : Fin n → K)
    (F : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (toC y) F = algebraMap K ℂ (MvPolynomial.eval y F) := by
  unfold toC
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  rfl

theorem w319848 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Complex.I ∈ Set.range (algebraMap K ℂ) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) two_pos
  have h : (algebraMap K ℂ t) ^ 2 = -1 := by rw [← map_pow, ht, map_neg, map_one]
  have h2 : (algebraMap K ℂ t - Complex.I) * (algebraMap K ℂ t + Complex.I) = 0 := by
    linear_combination h - Complex.I_sq
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨t, sub_eq_zero.1 h3⟩
  · refine ⟨-t, ?_⟩
    rw [map_neg]
    linear_combination -h3

theorem w628514 (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] :
    Dense (Set.range (algebraMap K ℂ)) := by
  obtain ⟨ι, hι⟩ := w319848 K
  let g : ℝ × ℝ → ℂ := fun r => (r.1 : ℂ) + (r.2 : ℂ) * Complex.I
  have hg : Continuous g := by fun_prop
  have hgs : Function.Surjective g := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hq : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hd : DenseRange (g ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := hgs.denseRange.comp hq hg
  apply Dense.mono _ hd
  rintro _ ⟨q, rfl⟩
  refine ⟨(q.1 : K) + (q.2 : K) * ι, ?_⟩
  simp [g, map_add, map_mul, map_ratCast, hι]

theorem w947151 {W D : Set ℂ} (hW : IsOpen W) (hinf : W.Infinite) (hD : Dense D) :
    (W ∩ D).Infinite := by
  intro hfin
  rcases (W \ (W ∩ D)).eq_empty_or_nonempty with h | h
  · exact hinf (hfin.subset (Set.sdiff_eq_empty.1 h))
  · obtain ⟨x, hx, hxD⟩ := hD.inter_open_nonempty _ (hW.sdiff hfin.isClosed) h
    exact hx.2 ⟨hx.1, hxD⟩

theorem w599630 (hJ1 : w099071.P.w585370) (hJ2 : w099071.P.w153466) : ∀ s ⊆ v017302, IsOpen s → IsOpen (w478872 '' s) := by
  have han : AnalyticOnNhd ℂ w478872 v017302 := hJ1.1.1.analyticOnNhd w098244
  rcases han.is_constant_or_isOpen w273278 with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := hJ2 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [w018188, hτ] at this
    simp at this
  · exact h

theorem w569377 : Differentiable ℂ w221971 := fun _ =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I)).cexp)

theorem w752968 {n : ℕ} (hJ1 : w099071.P.w585370) (hJ2 : w099071.P.w153466) (C : w569116 n) (P : w558414 n)
    (hP : Over P C) (k : Fin n) (hk : k ∈ C.S) :
    IsOpen ((fun u => w478872 (P.β u k)) '' v017302) ∧ ((fun u => w478872 (P.β u k)) '' v017302).Infinite := by
  have h1 : DifferentiableOn ℂ (fun u : ℂ => (P.e k : ℂ) * u) v017302 :=
    (differentiable_id.const_mul _).differentiableOn
  have h2 : DifferentiableOn ℂ (fun u => P.φ k (w221971 u)) v017302 :=
    (P.diff k).comp w569377.differentiableOn
      (fun _ hu => w099071.P.w171634.w657218 hu)
  have hd : DifferentiableOn ℂ (fun u => P.β u k) v017302 := h1.add h2
  rcases (hd.analyticOnNhd w098244).is_constant_or_isOpen w273278 with
    ⟨w, hw⟩ | ho
  · exact absurd ⟨w, hw⟩ (hP.2.2 k hk)
  have hV : IsOpen ((fun u => P.β u k) '' v017302) := ho v017302 subset_rfl w098244
  have hVs : (fun u => P.β u k) '' v017302 ⊆ v017302 := by
    rintro _ ⟨u, hu, rfl⟩
    exact w099071.P.w171634.w857373 P hu k
  have hVn : ((fun u => P.β u k) '' v017302).Nonempty := ⟨_, Complex.I, w936754, rfl⟩
  have heq : (fun u => w478872 (P.β u k)) '' v017302 = w478872 '' ((fun u => P.β u k) '' v017302) :=
    (Set.image_image w478872 (fun u => P.β u k) v017302).symm
  rw [heq]
  exact ⟨w599630 hJ1 hJ2 _ hVs hV, w099071.P.w171634.w297859 hJ1 hV hVs hVn⟩

theorem v537254 {K : Type} [Field K] [IsAlgClosed K] [Algebra K ℂ] {n : ℕ}
    (w001722 : w099071.I.w468798) (w620031 : w099071.J.w108132) (w951132 : w099071.J.w719785) (hJ1 : w099071.P.w585370) (hJ2 : w099071.P.w153466)
    (w836527 : w138863) (p : Ideal (MvPolynomial (Fin n) K)) (hp : p.IsPrime)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1) (T : Finset (Fin n))
    (w790653 : w534286 T p) (C : w569116 n) (w634210 : C.V = w687955 p) (P : w558414 n) (hP : Over P C) :
    Indep P (C.S ∩ T) := by
  classical
  rcases (C.S ∩ T).eq_empty_or_nonempty with h0 | w713276
  · rw [h0]
    exact w640777 P
  rcases w001722 n C P (C.S ∩ T) hP w713276 Finset.inter_subset_left with h | ⟨i, hi, k, hk, hik, g, hg⟩
  · exact h
  exfalso
  have w941877 : i ∈ T := (Finset.mem_inter.1 hi).2
  have w602379 : k ∈ T := (Finset.mem_inter.1 hk).2
  have w302204 : k ∈ C.S := (Finset.mem_inter.1 hk).1
  obtain ⟨N, hrel⟩ : ∃ N : ℕ, ∀ u ∈ v017302, w528275 N (w478872 (P.β u k)) (w478872 (P.β u i)) :=
    ⟨_, fun u hu => w951132 g _ _ (w099071.P.w171634.w857373 P hu k) (hg u hu)⟩
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h0 =>
    w684496 _ _ (h0 ▸ hrel Complex.I w936754))
  obtain ⟨Φ, -, hΦ⟩ := w620031 N hN
  obtain ⟨y, hy, hny⟩ := w790653.2 k w602379 i w941877 N (Ne.symm hik)
  have hc0 : Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ ≠ 0 :=
    fun h => hny ((hΦ _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual K ℂ,
      ℓ (Polynomial.evalEval (algebraMap K ℂ (y k)) (algebraMap K ℂ (y i)) Φ) ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hc0 ((Module.forall_dual_apply_eq_zero_iff K _).1 hc)
  have w164261 : ∀ z : Fin n → K, MvPolynomial.eval z (v957874 ℓ (v034202 Φ k i)) =
      ℓ (Polynomial.evalEval (algebraMap K ℂ (z k)) (algebraMap K ℂ (z i)) Φ) := by
    intro z
    rw [w592333, w617966]
    rfl
  have w608906 : v957874 ℓ (v034202 Φ k i) ∉ p := fun h => hℓ (by rw [← w164261]; exact hy _ h)
  have hfin := (w836527 K n p hp hdim _ w608906).1
  obtain ⟨w909655, w603770⟩ := w752968 hJ1 hJ2 C P hP k w302204
  apply w947151 w909655 w603770 (w628514 K)
  apply (hfin.image (fun x => x k)).subset
  rintro a ⟨⟨u, hu, rfl⟩, a', ha'⟩
  have hxV : w289926 (P.β u) ∈ w687955 p := w634210 ▸ hP.1 u hu
  have hnp : MvPolynomial.X k - MvPolynomial.C a' ∉ p := by
    intro hmem
    apply w603770
    apply (Set.finite_singleton (algebraMap K ℂ a')).subset
    rintro b ⟨u', hu', rfl⟩
    have h3 := (w634210 ▸ hP.1 u' hu' : w289926 (P.β u') ∈ w687955 p) _ hmem
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at h3
    exact h3
  have hx0 : w289926 (P.β u) ∈ w599914 p (MvPolynomial.X k - MvPolynomial.C a') := by
    refine ⟨hxV, ?_⟩
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero]
    exact ha'.symm
  obtain ⟨y', -, hxy⟩ := (w836527 K n p hp hdim _ hnp).2 _ hx0
  refine ⟨w289926 (P.β u), ⟨hxV, ?_⟩, rfl⟩
  have h1 : algebraMap K ℂ (y' k) = w478872 (P.β u k) := (congrFun hxy k).symm
  have h2 : algebraMap K ℂ (y' i) = w478872 (P.β u i) := (congrFun hxy i).symm
  rw [hxy, w005144, w164261, h1, h2, (hΦ _ _).2 (hrel u hu), map_zero, map_zero]

end

end w099071.E.w062303

namespace w099071.E

theorem w141915 : w377945 := by
  intro w001722 w620031 w784426 _ hJ1 hJ2 w836527 K _ _ _ n p hp hdim T w790653 C w634210 P hP
  exact w062303.v537254 w001722 w620031 w784426.1 hJ1 hJ2 w836527 p hp hdim T w790653 C w634210 P hP

theorem w318975 (w001722 : w099071.I.w468798) (w836527 : w138863) : v297605 :=
  w141915 w001722 w099071.J.w697772 w099071.J.w568387 w099071.J.w324292 w099071.J.w191729
    w099071.J.w124687 w836527

end w099071.E
