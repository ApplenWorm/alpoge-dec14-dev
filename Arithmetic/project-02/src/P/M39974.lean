import P.M30306
import P.M88125
import P.M50120

noncomputable section

namespace w439130.w893729.v240138

open w902588 IsLocalRing Submodule
open scoped Classical TensorProduct

theorem v918387 {R S : Type} [CommRing R] [IsLocalRing R] {N r : ℕ} (x : S → Fin N → R) (w694117 : S → S → Prop)
    (h1 : ∀ p p', w694117 p p' → w694117 p' p ∧ ∃ u, ∀ j, residue R (x p j) = u * residue R (x p' j))
    (h2 : ∀ (a : Fin N → R) j, IsUnit (a j) → ∃ p, IsUnit (∑ j, a j * x p j)) (ν : Fin r → S)
    (h3 : ∀ l l', w694117 (ν l) (ν l') → l = l')
    (h4 : ¬LinearIndependent (ResidueField R) fun l j => residue R (x (ν l) j)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → S) (c : ι → R), (∀ q q', w694117 (p q) (p q') → q = q') ∧
      ∑ q, c q • x (p q) = 0 ∧ (∃ q, IsUnit (c q)) ∧ ∀ q, c q ∈ maximalIdeal R ∨ p q ∈ Set.range ν := by
  let v (p : S) (j : Fin N) := residue R (x p j)
  have top : span (ResidueField R) (.range v) = ⊤ := by
    by_contra n
    obtain ⟨f, w085608, f1⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    choose a ha using fun i => residue_surjective (f fun j => if i = j then 1 else 0)
    refine w085608 (LinearMap.ext fun y => (f.pi_apply_eq_sum_univ y).trans (Finset.sum_eq_zero fun j _ => ?_))
    rw [← ha, smul_eq_zero]
    refine .inr (by_contra fun k => ?_)
    obtain ⟨p, hp⟩ := h2 a j ((residue_ne_zero_iff_isUnit _).1 k)
    refine (residue_ne_zero_iff_isUnit _).2 hp (.trans ?_ (f1 (subset_span ⟨p, rfl⟩)))
    simp only [f.pi_apply_eq_sum_univ (v p), map_sum, map_mul, ha, smul_eq_mul, mul_comm, v]
  let U := span (ResidueField R) (.range (v ∘ ν))
  obtain ⟨κ, a, -, ha, hi⟩ := exists_linearIndependent' (ResidueField R) (U.mkQ ∘ v)
  have := hi.finite
  have := Fintype.ofFinite κ
  rw [Function.comp_assoc, Set.range_comp, Set.range_comp U.mkQ, ← map_span, ← map_span, top, Submodule.map_top,
    range_mkQ, U.map_mkQ_eq_top, ← span_union, ← Set.Sum.elim_range, ← Sum.comp_elim] at ha
  have small : ∀ w : Fin N → R, (∀ j, residue R (w j) = 0) → w ∈ maximalIdeal R • (⊤ : Submodule R _) := fun w h =>
    pi_eq_sum_univ w ▸ sum_mem fun j _ => smul_mem_smul ((residue_eq_zero_iff _).1 (h j)) mem_top
  have w920518 : ⊤ ≤ span R (.range (x ∘ Sum.elim ν a)) := le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (maximalIdeal_le_jacobson _) fun y _ => by
      obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).1 (ha.ge (mem_top (x := fun j => residue R (y j))))
      choose c' e using fun q => residue_surjective (c q)
      refine add_sub_cancel (∑ q, c' q • x (Sum.elim ν a q)) y ▸ add_mem_sup
        (sum_mem fun q _ => smul_mem _ _ (subset_span ⟨q, rfl⟩)) (small _ fun j => ?_)
      rw [Pi.sub_apply, map_sub, ← congrFun hc j]
      simp [e, v, -Fintype.sum_sum_type]
  obtain ⟨g, g1, l, g2⟩ := Fintype.not_linearIndependent_iff.1 h4
  choose c e using fun l => residue_surjective (g l)
  obtain ⟨μ, m1, w066881⟩ := (mem_ideal_smul_span_iff_exists_sum _ _ _).1 (smul_mono_right _ w920518
    (small (∑ l, c l • x (ν l)) fun j => by simpa [e] using congrFun g1 j))
  have out : ∀ b l, ¬w694117 (a b) (ν l) := fun b l k => have ⟨u, hu⟩ := (h1 _ _ k).2
    hi.ne_zero b ((Quotient.mk_eq_zero U).2 (show v (a b) ∈ U from
      (show v (a b) = u • v (ν l) from funext hu) ▸ smul_mem _ _ (subset_span ⟨l, rfl⟩)))
  refine ⟨_, inferInstance, Sum.elim ν a, Sum.elim c 0 - ⇑μ, ?_, ?_, ⟨.inl l, ?_⟩, ?_⟩
  · rintro (q | q) (q' | q') k
    · exact congrArg _ (h3 q q' k)
    · exact (out _ _ (h1 _ _ k).1).elim
    · exact (out _ _ k).elim
    · obtain ⟨u, hu⟩ := (h1 _ _ k).2
      exact congrArg _ (hi.eq_of_smul_apply_eq_smul_apply 1 u q q' one_ne_zero
        ((one_smul _ _).trans ((congrArg U.mkQ (show v (a q) = u • v (a q') from funext hu)).trans (map_smul _ _ _))))
  · rw [Finsupp.sum_fintype _ _ (by simp)] at w066881
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (.trans (by simp) w066881.symm)
  · rw [← residue_ne_zero_iff_isUnit, Pi.sub_apply, map_sub, (residue_eq_zero_iff _).2 (m1 _), sub_zero]
    exact e l ▸ g2
  · rintro (q | q)
    · exact .inr ⟨q, rfl⟩
    · exact .inl (sub_mem (zero_mem _) (m1 _))

theorem v423472 {O Q B M : Type} [CommRing O] [CommRing Q] [CommRing B] [Algebra O Q] [Algebra O B] [AddCommGroup M]
    [Module Q M] (π : B →ₐ[O] Q) (D : B →+ M) (h : ∀ a b, D (a * b) = π a • D b + π b • D a)
    (h0 : ∀ a, D (algebraMap O B a) = 0) : ∃ L : Q ⊗[O] B →+ M, ∀ τ b,
      L (τ * (1 ⊗ₜ b - π b ⊗ₜ 1)) = Algebra.TensorProduct.productMap (.id O Q) π τ • D b := by
  refine ⟨TensorProduct.liftAddHom ((smulAddHom Q M).compl₂ D) fun r a b => ?_, fun τ b => ?_⟩
  · simp [Algebra.smul_def, h, h0, smul_smul, mul_comm]
  induction τ with
  | tmul a c => simp [mul_sub, h, smul_smul]
  | add a c k l => rw [add_mul, map_add, k, l, map_add, add_smul]

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K] (hL : w325526) (X : Frame k K)
include hL

theorem w520859 (P : w877358 k K) (a : K) : P.v494659 1 a ↔ a ∈ P.R.nonunits := by
  rw [P.R.mem_nonunits_iff_or, hL.w130204]
  refine or_congr_right' fun h => ?_
  rw [P.w428718 (inv_ne_zero h), P.w926864 hL.w633397 h]
  omega

theorem v901826 (P : w877358 k K) : ∃ (z : K) (E : Derivation k K K), P.v121985 z = 1 ∧ z ≠ 0 ∧ E z = 1 ∧
    (∀ f, X.D f = X.D z * E f) ∧ X.D z ≠ 0 ∧ P.v121985 (X.D z) = -X.K P := by
  have hz := P.w768506 hL.w477299
  obtain ⟨E, hE⟩ := hL.w348956 k K _ (Scheme.w165256.w682435 hL P hz)
  have h : ∀ f, X.D f = X.D P.v901826 * E f := fun f => by
    simpa using DFunLike.congr_fun (hL.w302471 k K E X.D _ hE) f
  refine ⟨_, E, hz, P.w211839 hL.w477299, hE, h, fun c => ?_, by rw [hL.w381394 k K X P _ hz, neg_neg]⟩
  simpa [c, X.hD] using h X.x

variable {X}

theorem w088531 {P : w877358 k K} {t a : K} (t0 : t ≠ 0) (ht : P.v121985 t = -X.K P) (ha : a ∈ P.R) : X.D a / t ∈ P.R := by
  obtain ⟨z, E, w617143, -, w020316, w209388, w574720, w251368⟩ := v901826 hL X P
  rw [w209388, mul_div_right_comm]
  exact mul_mem ((hL.w130204 ..).2 (.inr (by rw [P.w620740 hL.w633397 w574720 t0, w251368, ht, sub_self])))
    (Scheme.w165256.w083082 hL P w617143 E w020316 a ha)

theorem w045661 {ι : Type} [Fintype ι] {P : ι → w877358 k K} (hP : Function.Injective P) {t : ι → K} (t0 : ∀ q, t q ≠ 0)
    (ht : ∀ q, (P q).v121985 (t q) = -X.K (P q)) (c : ι → k) {N : ℕ} {G : Fin N → K} (x : ι → Fin N → k)
    (hG : X.R (2 : ℕ) 0 ≤ span k (.range G)) (hx : ∀ q j, G j / t q ^ 2 - algebraMap k K (x q j) ∈ (P q).R.nonunits)
    (h0 : ∀ j, ∑ q, c q * x q j = 0) : ∃ f, (∀ P' ∉ Set.range P, P'.v494659 (X.K P') f) ∧ ∀ q, ∀ z ∈ (P q).R.nonunits,
      f * t q * z - algebraMap k K (c q) * (X.D z / t q) ∈ (P q).R.nonunits := by
  choose z E w617143 z0 _ _ w574720 w251368 using fun q => v901826 hL X (P q)
  obtain ⟨f, f1, f2⟩ := (hL.w055158 k K X (-X.K) (Finset.univ.image P)
    (Function.extend P (fun q => algebraMap k K (c q) * (X.D (z q) / z q) / t q ^ 2) 0)).2 fun φ h => by
      rw [Finset.sum_image hP.injOn]
      simp only [hP.extend_apply]
      replace h := hG (show φ ∈ X.R (2 : ℕ) 0 by
        rwa [Frame.R, neg_neg, one_smul, ← two_zsmul, ← add_zero (_ • _)] at h)
      induction h using span_induction with
      | mem _ h =>
        obtain ⟨j, rfl⟩ := h
        refine .trans (Finset.sum_congr rfl fun q _ => ?_) (h0 j)
        obtain ⟨a, b, d⟩ : t q ≠ 0 ∧ z q ≠ 0 ∧ X.D (z q) ≠ 0 := ⟨t0 q, z0 q, w574720 q⟩
        rw [hL.w359461 k K X _ _ _ (w617143 q), (P q).v994837 hL.w633397 hL.w252861 hL.w041664 hL.w701526]
        · convert (w520859 hL ..).2 (w047662 ((P q).w329091 (c q)) (hx q j)) using 1
          rw [map_mul]
          field_simp
        · convert (P q).w058150 hL.w633397 ((hL.w130204 ..).1 (mul_mem ((P q).w329091 (c q)) ((w313095 (hx q j)).2
            ((P q).w329091 _)))) (.inr ((P q).w620740 hL.w633397 d b).ge) using 1
          · rw [w617143, w251368, zero_add]
          · field_simp
      | zero => exact Finset.sum_eq_zero fun q _ => hL.w921809 k K X _ _ (.inl (mul_zero _))
      | add a b _ _ ha hb => simp only [mul_add, (hL.w848692 k K X _ _ _ 0).1, Finset.sum_add_distrib, ha, hb, add_zero]
      | smul a b _ hb => simp only [Algebra.smul_def, mul_left_comm _ (algebraMap k K a),
          (hL.w848692 k K X _ _ 0 a).2, ← Finset.mul_sum, hb, mul_zero]
  refine ⟨f, fun P' h => by simpa using f2 P' (by simpa using h), fun q y hy => ?_⟩
  obtain ⟨a, b⟩ : t q ≠ 0 ∧ z q ≠ 0 := ⟨t0 q, z0 q⟩
  have h1 := (P q).w058150 hL.w633397 (f1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))) (.inr (ht q).ge)
  have h2 := (P q).w058150 hL.w633397 ((w520859 hL ..).2 hy) (.inr ((P q).w926864 hL.w633397 b).ge)
  rw [hP.extend_apply, Finsupp.neg_apply, neg_neg, add_neg_cancel, ← hL.w130204] at h1
  rw [w617143, add_neg_cancel, ← hL.w130204] at h2
  have h3 := X.D.leibniz (y * (z q)⁻¹) (z q)
  rw [inv_mul_cancel_right₀ b] at h3
  convert sub_mem (w047662 h1 hy) (w047662 (mul_mem ((P q).w329091 (c q)) (w088531 hL a (ht q) h2))
    ((w520859 hL ..).1 (.inr (w617143 q).ge))) using 1
  rw [h3, smul_eq_mul, smul_eq_mul]
  generalize X.D (y * _) = w
  field_simp
  ring

end w439130.w893729.v240138
