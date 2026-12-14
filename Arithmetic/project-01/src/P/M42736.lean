import P.M54205
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.W
open MvPolynomial IntermediateField E291425 w901613.w546555
open w955610 (v343061 v159054 w001567)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : v838904 κ 2} {q : w704041 Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure w103826 (g : v838904 κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : w704041 Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.v987712 x
  bi : Function.Bijective φ
  prime : Prime q
  form : w042895 q
  on : eval x q = 0
  one : v325187 q ⊆ v510590 κ {u}
  alg : v325187 q ⊆ v510590 κ (Set.range x)
  dvd : q ∣ up Ω g (v182749 φ q)
theorem w126926 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : w704041 Ω 2) :
    eval (algebraMap κ Ω ∘ y) (v182749 σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← w037886, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem w209868 (g : v838904 κ 2) (y : Fin 3 → κ) : g.v987712 (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.v987712 y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem v467982 {A B : w704041 κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : v838904 κ 2) {p p' : w704041 κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.v987712 z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.w979025 (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (v138830 (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.w506261 z _).symm.trans this
theorem w043498 (w292559 : w811773) {E H : w704041 κ 2} (hE : Prime E) (w864189 : w042895 E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : w440473 f E := by
  choose P p1 p2 w042049 using fun n => (w292559.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((w042049 n H).1 (h n hn))) (w375778 H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨w864189, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a w864189, c + 1, c.succ_pos, (w042049 a _).1 ?_⟩, h2.trans ((w042049 a _).2 dvd_rfl)⟩⟩
  rw [← v838904.w603443, ← v838904.v655958]
  exact (w042049 _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem v040221 [w030724 κ Ω] (v : w877358 κ Ω) {p : w704041 Ω 2} (h : w042895 p) : ∃ (n : ℤ) (r : w704041 κ 2), w042895 r ∧ (∀ α, v.w961495 (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.v121985 (p.coeff α) = n) ∧ ∀ y, v.w961495 (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.w961495 (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.v121985 (p.coeff α)) (support_nonempty.2 h.1)
  have w277002 := mem_support_iff.1 hβ
  have ge : ∀ α, v.w961495 (p.coeff α) (v.v121985 (p.coeff β)) := fun α => (v.w520643).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.w961495 ((p.coeff β)⁻¹ * a) n ↔ v.w961495 a (v.v121985 (p.coeff β) + n) := fun a n => by
    rw [w877358.w219072 (inv_ne_zero w277002), w877358.w926864, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.w280025 ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.w209885).1 (by simpa [w277002] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (w042895.w647353 (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, w277002, c1] using congrArg (·.coeff β) e
  have k : v.w961495 ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert w877358.w961495.v078602 fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.w209885]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.w133803 d)),
    fun a => by simpa using a.v121055 k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem w103826.v037707 (w292559 : w811773) (w : w103826 g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.v987712 y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := w791486 w.bi w.prime
  obtain ⟨r, r1, r2, w080042⟩ := w258876 (algebraMap κ Ω ∘ y) (up Ω g (v182749 φ q)) ((w910061 Ω g).w047498 (w096168 _ w.form).1).1.1
    ((w051246 g _ _).trans (by rw [w209868, w126926, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (w292559.1 Ω 2 (w910061 Ω g)).1 r r1
  obtain ⟨z, w617143, w020316⟩ := lo (w910061 Ω g) (fun a => (s2 a).1) (y := g.v987712 x) (v138830 (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, w037886, w.on, map_zero]))
  rw [w376512] at w020316
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd w020316
  have a := w466165 (u := φ u) (.w671779 (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (w791486 (σ := σ.toAlgHom) σ.bijective w.prime) w617143
    (by rw [w037886, w.on, map_zero]) p (w096168 _ w.form).1
    (w478295 φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((w299628 p.ne_zero subset_rfl).up g).v375454 _ (by rintro _ ⟨α, β, rfl⟩; rw [w931455]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((w126926 _ y q).symm.trans (v138830 a.dvd w080042))

theorem w103826.v896483 (w292559 : w811773) (den : w885523.w277387) (d2 : 2 ≤ f.d) {l : ℕ} (w702372 : 0 < l) (w : w103826 (f.pow l) x φ q u) : w329431 f := by
  classical
  have w597550 := w711479 (.w671779 w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 w597550
  haveI := (w208131 q).to_subtype
  haveI : w030724 κ (adjoin κ (v325187 q)) := w516001 (fun c : v325187 q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (v325187 q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (w221738.2 ⟨t, subset_adjoin _ _ t1, mt w654703.2 t2, w.one.trans (w799273 (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (w654703.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (v325187 q) →ₐ[κ] adjoin κ (v325187 q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (v325187 q)).val).codRestrict (adjoin κ (v325187 q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (v325187 q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact v959090 w292559 w.prime (w791486 w.bi w.prime) w.dvd ⟨α, β, (w931455 _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (v325187 q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (v325187 q) = L at *
  have w268104 : w042895 Q := (w042895.w647353 (.of_map (algebraMap L Ω).injective (w.form.v873494 aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨v138830 aQ.dvd, v138830 aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (v182749 ψ Q) := v467982 (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have w971688 : w042895 R := w042895.v873494 (w042895.w647353 ((w910061 L (f.pow l)).w295335 (w096168 (ψ : L →+* L) w268104).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.v037707 w292559 z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← w126926, ← w209868, ← w051246]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 w080042 w773159 using fun v : w877358 κ L => v040221 v w268104
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).v987712 y) (r (v163401 ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := v040221 v w971688
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).v987712 y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← w126926, ← w209868, ← w051246, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (w773159 v z).2, ← (s2 z).2] at hz
    have le : v498322 ψ v * n (v163401 ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (w877358.w961495.v058612
      ((e z ▸ (w369757 ψ v _ _).2 (w773159 _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((w773159 v y).2.2 h).mul (s2 y).1
    rw [w877358.w520643, w732177, map_eq_zero] at this
    exact (w773159 _ _).2.1 ((w877358.w520643 _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (v498322 ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : w877358 κ L, 0 < v.v121985 a := fun a ha => by_contra fun c =>
    (v625252 ha).ne' (Int.natCast_eq_zero.1 ((w084647 a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (w030724.out (k := κ) (Φ := L)).choose_spec.1
  intro G w400965
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.w302535 l).symm ▸ d2.trans (Nat.le_self_pow w702372.ne' _),
    (f.pow l).hom, (f.pow l).w721993⟩ _ (mul_ne_zero w400965 (r1 v₀).1)
  change (f.pow l).v987712^[a] y = (f.pow l).v987712^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).v987712^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((w773159 v₀ y).2.1 (e.symm ▸ v₀.w874764 _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.v037707 w292559 _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).v987712^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((w113498 _).union (Q.support.finite_toSet.biUnion fun α _ => w113498 (Q.coeff α))).subset fun v w573381 =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := w080042 v
        have := (v.v364476 (nb i)).1 ((w773159 v _).2.2 w573381)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.v121985 _ ≠ 0 by omega)
  have w606584 : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => w597550 (by
    rintro _ ⟨α, β, rfl⟩
    rw [w623698 aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ w606584, div_eq_mul_inv (_ / _)]
    exact w654703.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, w573381⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at w573381
  rw [v.w620740 w606584 a0] at w573381
  obtain ⟨E, e1, e2, w694113⟩ := w258876 y (r v) (r1 v).1 ((w773159 v y).2.1 ((v.v364476 w606584).2 (by
    have := (v.v364476 a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).v987712^[i] z) (r ((v163401 ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact v138830 e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).v987712^[i] y = (f.pow l).v987712^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).v987712]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, w043498 w292559 e1 ((r1 v).v873494 e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ w702372.ne')) ?_, fun d => hy.1 (v138830 d w694113)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [v838904.w506261, v838904.w529610, Function.iterate_mul, ← funext (f.w529610 (L := κ) l)]
  exact v138830 (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y w694113))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end w901613.W
