import P.M82773
set_option autoImplicit false
noncomputable section
namespace w419881.w966314
open MvPolynomial
open scoped Polynomial
variable {k ι : Type} [Field k] [Fintype ι] {p : Ideal (MvPolynomial ι k)}

def v642264 (c : ι → k) : MvPolynomial ι k := ∑ i, c i • X i
theorem w592832 (c : ι → k) : (v642264 c).totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le
theorem w258334 (c x : ι → k) : eval x (v642264 c) = ∑ i, c i * x i := by simp [v642264]
theorem v709014 [Infinite k] {F : Set (ι → k)} (h : F.Finite) {x : ι → k} (n : x ∉ F) : ∃ c, ∀ z ∈ F, eval z (v642264 c) ≠ eval x (v642264 c) := by
  classical
  by_contra a
  have e : ∏ z ∈ h.toFinset, v642264 (z - x) = 0 := MvPolynomial.funext fun c => by
    obtain ⟨z, b⟩ := not_forall.1 (not_exists.1 a c)
    obtain ⟨m, b⟩ := Classical.not_imp.1 b
    rw [map_prod, map_zero]
    refine Finset.prod_eq_zero (h.mem_toFinset.2 m) ?_
    have q := sub_eq_zero.2 (not_not.1 b)
    rw [w258334, w258334, ← Finset.sum_sub_distrib] at q
    rw [w258334, ← q]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  obtain ⟨z, m, b⟩ := Finset.prod_eq_zero_iff.1 e
  refine n ((_root_.funext fun i => ?_ : z = x) ▸ h.mem_toFinset.1 m)
  have q := congrArg (eval (Pi.single i 1)) b
  rw [w258334] at q
  simpa [Pi.single_apply, sub_eq_zero] using q

theorem w225675 [Infinite k] [p.IsPrime] {r : ℕ} (h : Algebra.trdeg k (MvPolynomial ι k ⧸ p) = r) : ∃ c : Fin r → ι → k,
    (aeval fun a => Ideal.Quotient.mk p (v642264 (c a)) : MvPolynomial (Fin r) k →ₐ[k] _).toRingHom.IsIntegral ∧ AlgebraicIndependent k fun a => Ideal.Quotient.mk p (v642264 (c a)) := by
  classical
  have : FaithfulSMul k (MvPolynomial ι k ⧸ p) := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  let Ω := FractionRing (MvPolynomial ι k ⧸ p)
  let j := IsScalarTower.toAlgHom k (MvPolynomial ι k ⧸ p) Ω
  have w828903 : Function.Injective j := IsFractionRing.injective _ Ω
  have t : Algebra.trdeg k Ω = r := by
    have := IsLocalization.isAlgebraic Ω (nonZeroDivisors (MvPolynomial ι k ⧸ p))
    rw [← trdeg_add_eq k (MvPolynomial ι k ⧸ p) (A := Ω), h, trdeg_eq_zero, add_zero]
  obtain ⟨c, -, hc⟩ := w955610.w663791 (k := k) (K := k) (Fintype.card ι) ι rfl (fun i => j (Ideal.Quotient.mk p (X i))) r
    ((trdeg_le_of_injective (IntermediateField.adjoin k (Set.range fun i => j (Ideal.Quotient.mk p (X i)))).val Subtype.val_injective).trans t.le) 1 one_ne_zero
  refine ⟨fun a i => c (a, i), ?_⟩
  have e : (fun a => ∑ i, c (a, i) • j (Ideal.Quotient.mk p (X i))) = j ∘ fun a => Ideal.Quotient.mk p (v642264 fun i => c (a, i)) := _root_.funext fun a => by
    rw [Function.comp_apply, v642264, ← Ideal.Quotient.mkₐ_eq_mk k, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]
  rw [e] at hc
  generalize (fun a => Ideal.Quotient.mk p (v642264 fun i => c (a, i))) = u at hc ⊢
  have w674330 : (aeval u : MvPolynomial (Fin r) k →ₐ[k] _).toRingHom.IsIntegral := fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction z using MvPolynomial.induction_on with
    | C a =>
      have q : Ideal.Quotient.mk p (C a) = (aeval u : MvPolynomial (Fin r) k →ₐ[k] _).toRingHom (C a) := (aeval_C u a).symm
      rw [q]
      exact RingHom.isIntegralElem_map _
    | add a b ha hb => rw [map_add]; exact ha.add _ hb
    | mul_X a i ha =>
      rw [map_mul]
      refine ha.mul _ ?_
      obtain ⟨P, m, z⟩ := hc i
      obtain ⟨Q, q, -, n⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := j.toRingHom.comp (aeval u : MvPolynomial (Fin r) k →ₐ[k] _).toRingHom)
        ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
          obtain ⟨G, hG⟩ := (Algebra.adjoin_range_eq_range_aeval k (j ∘ u)).le (P.coeff n).2
          have w : j.comp (aeval u) = aeval (j ∘ u) := algHom_ext fun a => by rw [AlgHom.comp_apply, aeval_X, aeval_X]; rfl
          rw [Polynomial.coeff_map]
          exact ⟨G, (DFunLike.congr_fun w G).trans hG⟩) (m.map (algebraMap _ Ω))
      refine ⟨Q, n, w828903 (((Polynomial.hom_eval₂ Q _ j.toRingHom _).trans ?_).trans (map_zero j).symm)⟩
      rw [Polynomial.eval₂_eq_eval_map, q, ← Polynomial.eval₂_eq_eval_map]
      exact z
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) (MvPolynomial ι k ⧸ p) := ⟨fun z => IsIntegral.isAlgebraic (RingHom.IsIntegral.tower_top
    (((aeval u : MvPolynomial (Fin r) k →ₐ[k] _).codRestrict (Algebra.adjoin k (Set.range u)) fun G => (Algebra.adjoin_range_eq_range_aeval k u).ge ⟨G, rfl⟩).toRingHom)
    (algebraMap _ _) w674330 z)⟩
  exact ⟨w674330, (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u (by rw [h, Cardinal.mk_fin])).1⟩

section
variable {κ : Type} (π : κ → MvPolynomial ι k) (h : (aeval fun a => Ideal.Quotient.mk p (π a) : MvPolynomial κ k →ₐ[k] _).toRingHom.IsIntegral)
omit [Fintype ι] in
theorem w476864 (A : MvPolynomial κ k) : aeval (fun a => Ideal.Quotient.mk p (π a)) A = Ideal.Quotient.mk p (bind₁ π A) :=
  DFunLike.congr_fun (algHom_ext fun a => by rw [AlgHom.comp_apply, aeval_X, bind₁_X_right]; rfl :
    aeval (fun a => Ideal.Quotient.mk p (π a)) = (Ideal.Quotient.mkₐ k p).comp (bind₁ π)) A
include h
theorem v892529 (s : κ → k) : {z : ι → k | (∀ G ∈ p, eval z G = 0) ∧ ∀ a, eval z (π a) = s a}.Finite := by
  choose Q m e using fun i => h (Ideal.Quotient.mk p (X i))
  refine (Set.Finite.pi' fun i => ((Q i).map (eval s)).roots.finite_toSet).subset fun z ⟨a, b⟩ i => (Polynomial.mem_roots ((m i).map _).ne_zero).2 ?_
  have q := congrArg (Ideal.Quotient.lift p (eval z) a) (e i)
  have w : (Ideal.Quotient.lift p (eval z) a).comp (aeval fun a => Ideal.Quotient.mk p (π a) : MvPolynomial κ k →ₐ[k] _).toRingHom = eval s := RingHom.ext fun G => by
    refine (congrArg (Ideal.Quotient.lift p (eval z) a) (w476864 π G)).trans ?_
    rw [Ideal.Quotient.lift_mk]
    exact (eval₂Hom_bind₁ _ _ _ G).trans (congrArg (eval · G) (_root_.funext b))
  rwa [Polynomial.hom_eval₂, map_zero, w, Ideal.Quotient.lift_mk, eval_X, Polynomial.eval₂_eq_eval_map] at q
theorem lift [IsAlgClosed k] (s : κ → k) (z : ∀ A, bind₁ π A ∈ p → eval s A = 0) : ∃ z : ι → k, (∀ G ∈ p, eval z G = 0) ∧ ∀ a, eval z (π a) = s a := by
  let := (aeval fun a => Ideal.Quotient.mk p (π a) : MvPolynomial κ k →ₐ[k] _).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial κ k) (MvPolynomial ι k ⧸ p) := ⟨h⟩
  have : (RingHom.ker (eval s)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a, eval_C a⟩
  obtain ⟨Q, m, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial ι k ⧸ p) (RingHom.ker (eval s)) fun A a =>
    z A (Ideal.Quotient.eq_zero_iff_mem.1 ((w476864 π A).symm.trans a))
  obtain ⟨w, hw⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 (Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective (K := Q))
  have q : ∀ G, Ideal.Quotient.mk p G ∈ Q → eval w G = 0 := fun G a => (mem_vanishingIdeal_singleton_iff w G).1 (hw ▸ Ideal.mem_comap.2 a)
  refine ⟨w, fun G a => q G (by rw [Ideal.Quotient.eq_zero_iff_mem.2 a]; exact Q.zero_mem), fun a => ?_⟩
  have b : X a - C (s a) ∈ RingHom.ker (eval s) := by simp [RingHom.mem_ker]
  have c := q _ (w476864 π (X a - C (s a)) ▸ (Ideal.mem_comap.1 (e ▸ b) : algebraMap _ _ (X a - C (s a)) ∈ Q))
  simpa [sub_eq_zero] using c
end

theorem w596128 {R : Type} [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ} (v : Fin (r + 1) → R) (i : (aeval fun a => v a.succ : MvPolynomial (Fin r) k →ₐ[k] R).toRingHom.IsIntegral)
    (j : AlgebraicIndependent k fun a : Fin r => v a.succ) : ∃ A₀ : MvPolynomial (Fin (r + 1)) k, ∀ A, aeval v A = 0 ↔ A₀ ∣ A := by
  let := (aeval fun a => v a.succ : MvPolynomial (Fin r) k →ₐ[k] R).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin r) k) R := (faithfulSMul_iff_algebraMap_injective _ _).2 j
  have e : (aeval v : MvPolynomial (Fin (r + 1)) k →ₐ[k] R).toRingHom = (Polynomial.aeval (R := MvPolynomial (Fin r) k) (v 0)).toRingHom.comp (finSuccEquiv k r).toRingEquiv.toRingHom :=
    ringHom_ext (fun a => by
      show aeval v (C a) = Polynomial.aeval (v 0) (finSuccEquiv k r (C a))
      rw [show finSuccEquiv k r (C a) = Polynomial.C (C a) from (finSuccEquiv k r).commutes a, Polynomial.aeval_C, aeval_C]
      exact (aeval_C _ a).symm) fun a => by
      show aeval v (X a) = Polynomial.aeval (v 0) (finSuccEquiv k r (X a))
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [finSuccEquiv_X_zero, Polynomial.aeval_X, aeval_X]
      · rw [finSuccEquiv_X_succ, Polynomial.aeval_C, aeval_X]
        exact (aeval_X (fun a : Fin r => v a.succ) b).symm
  refine ⟨(finSuccEquiv k r).symm (minpoly _ (v 0)), fun A => ?_⟩
  rw [← map_dvd_iff (finSuccEquiv k r), AlgEquiv.apply_symm_apply, ← minpoly.isIntegrallyClosed_dvd_iff (i (v 0))]
  exact (RingHom.congr_fun e A).congr_left

theorem v537254 [IsAlgClosed k] [p.IsPrime] {r : ℕ} (h : Algebra.trdeg k (MvPolynomial ι k ⧸ p) = r) {x : ι → k} (n : ¬ ∀ G ∈ p, eval x G = 0) :
    ∃ (π : Fin (r + 1) → MvPolynomial ι k) (A₀ : MvPolynomial (Fin (r + 1)) k), (∀ i, (π i).totalDegree ≤ 1) ∧ eval (fun i => eval x (π i)) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A := by
  obtain ⟨c, i, j⟩ := w225675 h
  obtain ⟨l, hl⟩ := v709014 (v892529 _ i fun a => eval x (v642264 (c a))) (x := x) fun a => n a.1
  obtain ⟨π, p0, p1⟩ : ∃ π : Fin (r + 1) → MvPolynomial ι k, π 0 = v642264 l ∧ ∀ a, v642264 (c a) = π a.succ := ⟨Fin.cons (v642264 l) fun a => v642264 (c a), rfl, fun _ => rfl⟩
  have d : ∀ a, (π a).totalDegree ≤ 1 := Fin.cases (p0 ▸ w592832 l) fun a => p1 a ▸ w592832 _
  simp only [p1, ← p0] at i j hl
  obtain ⟨A₀, hA⟩ := w596128 (fun a => Ideal.Quotient.mk p (π a)) i j
  have q : ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A := fun A => by rw [← hA, w476864, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨π, A₀, d, fun z => ?_, q⟩
  obtain ⟨w, a, b⟩ := lift π (p := p) (RingHom.IsIntegral.tower_top (rename Fin.succ : MvPolynomial (Fin r) k →ₐ[k] _).toRingHom _ (by
    convert i using 1
    exact RingHom.ext fun G => aeval_rename _ _ G)) (fun i => eval x (π i)) fun A m => by
    obtain ⟨B, rfl⟩ := (q A).1 m
    rw [map_mul, z, zero_mul]
  exact hl w ⟨a, fun _ => b _⟩ (b 0)
end w419881.w966314
