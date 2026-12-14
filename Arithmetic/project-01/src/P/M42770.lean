import Mathlib

set_option autoImplicit false
noncomputable section
namespace w258468.w987873
open MvPolynomial Function
open Filter hiding map
open scoped Polynomial
variable {A S S' τ : Type} [CommRing A] [CommRing S] [CommRing S']

def ev (f : A →+* S) (t : S) : MvPolynomial (Option τ) A →+* MvPolynomial τ S := eval₂Hom (C.comp f) fun o => o.elim (C t) X

theorem w194685 (f : A →+* S) (t : S) (a : A) : ev f t (C a : MvPolynomial (Option τ) A) = C (f a) := eval₂Hom_C _ _ _
theorem w968919 (φ : S →+* S') (f : A →+* S) (t : S) (P : MvPolynomial (Option τ) A) : map φ (ev f t P) = ev (φ.comp f) (φ t) P :=
  DFunLike.congr_fun (ringHom_ext (f := (map φ).comp (ev f t)) (fun a => by simp [ev]) fun o => by cases o <;> simp [ev]) P
theorem w201548 (g : A →+* S) (f : S →+* S') (t : S') (P : MvPolynomial (Option τ) A) : ev f t (map g P) = ev (f.comp g) t P :=
  DFunLike.congr_fun (ringHom_ext (f := (ev f t).comp (map g)) (fun a => by simp [ev]) fun o => by cases o <;> simp [ev]) P
theorem v751435 (c : A) (P : MvPolynomial (Option τ) A) : aeval (fun o : Option τ => o.elim (C c) X) P = ev (RingHom.id A) c P :=
  DFunLike.congr_fun (ringHom_ext (f := (aeval (R := A) fun o : Option τ => o.elim (C c : MvPolynomial τ A) X).toRingHom)
    (fun a => by simp [ev]) fun o => by cases o <;> simp [ev]) P

def e : MvPolynomial (Option τ) A →+* MvPolynomial τ A[X] := ev Polynomial.C Polynomial.X

theorem w259715 (f : A →+* S) (t : S) (P : MvPolynomial (Option τ) A) : ev f t P = map (Polynomial.eval₂RingHom f t) (e P) := by
  rw [e, w968919]
  congr 2
  · ext a
    simp
  · simp
theorem w909565 (t : A) (P : MvPolynomial (Option τ) A) (α : τ →₀ ℕ) : (ev (RingHom.id A) t P).coeff α = ((e P).coeff α).eval t := by
  rw [w259715, coeff_map]
  rfl
theorem w084779 : Surjective (e : MvPolynomial (Option τ) A → _) := fun b =>
  ((optionEquivRight A τ).surjective b).imp fun P h => (DFunLike.congr_fun (ringHom_ext (f := e) (g := (optionEquivRight A τ).toAlgHom.toRingHom)
    (fun a => (w194685 _ _ a).trans (optionEquivRight_C A τ a).symm) fun o => by
      cases o <;> simp [e, ev, optionEquivRight_X_none, optionEquivRight_X_some]) P).trans h
theorem co (P : MvPolynomial (Option τ) A) (α : τ →₀ ℕ) (j : ℕ) : ((e P).coeff α).coeff j = P.coeff (α.optionElim j) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q a b => simp [a, b]
  | monomial β a =>
    have m : e (monomial β a) = monomial β.some (Polynomial.monomial (β none) a) := by
      rw [e, ev, eval₂Hom_monomial, Finsupp.prod_option_index _ _ (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _, monomial_eq,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_assoc]
      rfl
    have i : β = α.optionElim j ↔ β.some = α ∧ β none = j :=
      ⟨fun h => by rw [h]; exact ⟨α.some_optionElim j, α.optionElim_apply_none j⟩, fun h => by rw [← h.1, ← h.2, Finsupp.optionElim_some]⟩
    rw [m, coeff_monomial, coeff_monomial]
    by_cases h : β.some = α <;> simp [i, h, Polynomial.coeff_monomial]
theorem w799733 (t : A) (P : MvPolynomial (Option τ) A) (α : τ →₀ ℕ) :
    (ev (RingHom.id A) t P).coeff α = ∑ j ∈ ((e P).coeff α).support, P.coeff (α.optionElim j) * t ^ j := by
  simp only [w909565, Polynomial.eval_eq_sum, Polynomial.sum_def, co]

theorem val {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (v : Valuation A Γ) {γ : Γ} {t : A} {P : MvPolynomial (Option τ) A}
    (h : ∀ β, v (P.coeff β) ≤ γ) (ht : v t ≤ 1) (α : τ →₀ ℕ) : v ((ev (RingHom.id A) t P).coeff α) ≤ γ := by
  rw [w799733]
  refine v.map_sum_le fun j _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_mul' (h _) (pow_le_one' ht j)).trans_eq (mul_one _)

attribute [local instance] Polynomial.algebra in
theorem w388209 {L : Type} [Field L] [IsAlgClosed L] [IsDomain A] {f : A →+* L} (hf : Injective f) (I : Ideal A[X])
    (h : ∀ t, ∃ p ∈ I, p.eval₂ f t ≠ 0) : ∃ d ≠ (0 : A), Polynomial.C d ∈ I := by
  have := Polynomial.isLocalization (nonZeroDivisors A) (FractionRing A)
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I.map (algebraMap A[X] (FractionRing A)[X]))).principal
  have u : IsUnit g := by
    by_contra n
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_eval₂_eq_zero (IsFractionRing.lift (K := FractionRing A) hf) g
      (mt Polynomial.isUnit_iff_degree_eq_zero.2 n)
    obtain ⟨p, m, z⟩ := h t
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hg.le (Ideal.mem_map_of_mem _ m))
    have : Polynomial.eval₂ _ t (a * g) = Polynomial.eval₂ _ t (p.map (algebraMap A (FractionRing A))) :=
      congrArg (Polynomial.eval₂ (IsFractionRing.lift (K := FractionRing A) hf) t) ha
    rw [Polynomial.eval₂_mul, ht, mul_zero, Polynomial.eval₂_map] at this
    refine z (Eq.trans ?_ this.symm)
    congr 1
    exact RingHom.ext fun x => (IsFractionRing.lift_algebraMap hf x).symm
  obtain ⟨⟨p, _, d, d0, rfl⟩, q⟩ := (IsLocalization.mem_map_algebraMap_iff ((nonZeroDivisors A).map Polynomial.C) (FractionRing A)[X]).1
    (hg.ge (Ideal.mem_span_singleton.2 (u.dvd (a := 1))))
  rw [one_mul] at q
  exact ⟨d, nonZeroDivisors.ne_zero d0, Set.mem_of_eq_of_mem (Polynomial.map_injective _ (IsFractionRing.injective A (FractionRing A)) q) p.2⟩

variable {k : Type} [Field k]

theorem fin [Algebra k A] [Algebra k S] [IsDomain S] (l : A →ₗ[k] S) (P : MvPolynomial (Option τ) A) (β : Option τ →₀ ℕ)
    (h : l (P.coeff β) ≠ 0) : ∀ᶠ c in cofinite, l ((ev (RingHom.id A) (algebraMap k A c) P).coeff β.some) ≠ 0 := by
  rw [← β.optionElim_some, ← co] at h
  simp only [w909565]
  generalize (e P).coeff β.some = p at h
  have z : (∑ i ∈ p.support, Polynomial.monomial i (l (p.coeff i))) ≠ 0 := fun e => h (by
    have := congrArg (Polynomial.coeff · (β none)) e
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.coeff_zero] at this
    rwa [if_pos (Polynomial.mem_support_iff.2 fun z => h (by rw [z, map_zero]))] at this)
  refine ((algebraMap k S).injective.tendsto_cofinite.eventually (Polynomial.eventually_eval_ne_zero_cofinite z)).mono fun c u e => u ?_
  rw [← e, Polynomial.eval_finset_sum, Polynomial.eval_eq_sum (p := p), Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial, ← map_pow, ← map_pow, mul_comm, mul_comm (p.coeff i), ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

open UniqueFactorizationMonoid in
theorem v418731 {L : Type} [Field L] [IsAlgClosed L] [Algebra k A] [IsDomain A] [UniqueFactorizationMonoid A] {f : A →+* L} (hf : Injective f)
    {P : MvPolynomial (Option τ) A} (h1 : ∀ q, (∀ α, q ∣ P.coeff α) → IsUnit q) (h2 : ∀ t, ev f t P ≠ 0) :
    ∀ᶠ c in cofinite, ∀ q, (∀ α, q ∣ (ev (RingHom.id A) (algebraMap k A c) P).coeff α) → IsUnit q := by
  obtain ⟨d, d0, hd⟩ := w388209 hf (Ideal.span (Set.range fun α => (e P).coeff α)) fun t => by
    obtain ⟨α, z⟩ := ne_zero_iff.1 (h2 t)
    rw [w259715, coeff_map] at z
    exact ⟨_, Ideal.subset_span ⟨α, rfl⟩, z⟩
  have a : ∀ᶠ c in cofinite, ∀ p ∈ {p | p ∈ factors d}, ∃ α, ¬p ∣ (ev (RingHom.id A) (algebraMap k A c) P).coeff α :=
    (eventually_all_finite (factors d).finite_toSet).2 fun p m => by
      have pr := prime_of_factor p m
      have := (Ideal.span_singleton_prime pr.ne_zero).2 pr
      obtain ⟨β, n⟩ := not_forall.1 (mt (h1 p) pr.not_isUnit)
      exact (fin (Ideal.Quotient.mkₐ k (Ideal.span {p})).toLinearMap P β fun z =>
        n (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 z))).mono fun c z =>
          ⟨_, fun v => z (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 v))⟩
  refine a.mono fun c a q hq => by_contra fun n => ?_
  have le : Ideal.span (Set.range fun α => (e P).coeff α) ≤ (Ideal.span {q}).comap (Polynomial.evalRingHom (algebraMap k A c)) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun α => Ideal.mem_span_singleton.2 ((hq α).trans (dvd_of_eq (w909565 _ _ _))))
  have w914363 : q ∣ d := (Ideal.mem_span_singleton.1 (le hd)).trans (dvd_of_eq Polynomial.eval_C)
  obtain ⟨p, ir, w837989⟩ := WfDvdMonoid.exists_irreducible_factor n (ne_zero_of_dvd_ne_zero d0 w914363)
  obtain ⟨p', m, as⟩ := exists_mem_factors_of_dvd d0 ir (w837989.trans w914363)
  obtain ⟨α, z⟩ := a p' m
  exact z (as.symm.dvd.trans (w837989.trans (hq α)))

theorem v201174 {ι : Type} {P : MvPolynomial (Option τ) (MvPolynomial ι k)} (h : P ≠ 0) : ∀ᶠ c in cofinite,
    ((ev (RingHom.id _) (algebraMap k _ c) P).support.sup fun α => ((ev (RingHom.id _) (algebraMap k _ c) P).coeff α).totalDegree) =
      P.support.sup fun α => (P.coeff α).totalDegree := by
  obtain ⟨β, hβ, e1⟩ := P.support.exists_mem_eq_sup (support_nonempty.2 h) fun α => (P.coeff α).totalDegree
  obtain ⟨m, hm, e2⟩ := (P.coeff β).support.exists_mem_eq_sup (support_nonempty.2 (mem_support_iff.1 hβ)) fun s => s.sum fun _ e => e
  refine (fin (lcoeff k m) P β (mem_support_iff.1 hm)).mono fun c z => le_antisymm (Finset.sup_le fun α _ => ?_) ?_
  · rw [w799733]
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
    rw [← map_pow, algebraMap_eq, totalDegree_C, add_zero]
    by_cases u : α.optionElim j ∈ P.support
    · exact Finset.le_sup (f := fun α => (P.coeff α).totalDegree) u
    · rw [notMem_support_iff.1 u, totalDegree_zero]
      exact zero_le
  · refine ((e1.trans e2).trans_le (le_totalDegree (mem_support_iff.2 z))).trans ?_
    exact Finset.le_sup (f := fun α => ((ev (RingHom.id _) (algebraMap k _ c) P).coeff α).totalDegree)
      (mem_support_iff.2 fun u => z (by rw [u, map_zero]))

theorem v046139 {R : MvPolynomial (Option τ) k} {t₀ : k} (h : ev (RingHom.id k) t₀ R ≠ 0) : ∃ (g : k[X]) (B : MvPolynomial (Option τ) k),
    (∀ t, ev (RingHom.id k) t R = C (g.eval t) * ev (RingHom.id k) t B) ∧ ∀ (L : Type) [Field L] (f : k →+* L) t, ev f t B ≠ 0 := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range fun α => (e R).coeff α))).principal
  obtain ⟨b, hb⟩ := (C_dvd_iff_dvd_coeff g (e R)).2 fun α => Ideal.mem_span_singleton.1 (hg.le (Ideal.subset_span ⟨α, rfl⟩))
  obtain ⟨B, rfl⟩ := w084779 b
  have E : ∀ t, ev (RingHom.id k) t R = C (g.eval t) * ev (RingHom.id k) t B := fun t => by
    rw [w259715, w259715, hb, map_mul, map_C]
    rfl
  refine ⟨g, B, E, fun L _ f t z => ?_⟩
  have le : Ideal.span (Set.range fun α => (e R).coeff α) ≤ Ideal.span {g} * RingHom.ker (Polynomial.eval₂RingHom f t) :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun α => Ideal.mem_span_singleton_mul.2 ⟨(e B).coeff α,
      by rw [RingHom.mem_ker, ← coeff_map, ← w259715, z]; rfl, by rw [hb, coeff_C_mul]⟩)
  obtain ⟨u, m, q⟩ := Ideal.mem_span_singleton_mul.1 (le (hg.ge (Ideal.mem_span_singleton_self g)))
  have w586492 : g ≠ 0 := fun z => h (by rw [E, z, Polynomial.eval_zero, map_zero, zero_mul])
  rw [mul_left_cancel₀ w586492 (q.trans (mul_one g).symm), RingHom.mem_ker, map_one] at m
  exact one_ne_zero m

end w258468.w987873
