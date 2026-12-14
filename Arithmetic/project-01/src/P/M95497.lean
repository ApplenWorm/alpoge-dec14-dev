import P.M26524
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w101355
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555
noncomputable section
variable {κ W R : Type} [Field κ] [Field W] [Algebra κ W] [CommRing R] [Algebra κ R]

theorem v393700 {σ : Type} [Fintype σ] (ev : R →ₐ[κ] W) {u v : σ → R} (h : ev ∘ u = ev ∘ v) (P : MvPolynomial σ κ) :
    ∃ g : σ → R, aeval u P - aeval v P = ∑ j, g j * (u j - v j) ∧ ∀ j, ev (g j) = aeval (ev ∘ u) (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨g, a, b⟩ := hp
    obtain ⟨g', a', b'⟩ := hq
    exact ⟨g + g', by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← a, ← a']; ring,
      fun j => by simp only [map_add, Pi.add_apply, b, b']⟩
  | mul_X p i hp =>
    obtain ⟨g, a, b⟩ := hp
    refine ⟨fun j => u i * g j + if j = i then aeval v p else 0, ?_, fun j => ?_⟩
    · simp only [map_mul, aeval_X, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, mul_assoc, ← Finset.mul_sum, ← a]
      ring
    · have : ev (aeval v p) = aeval (ev ∘ u) p := h ▸ comp_aeval_apply _ _ _
      rw [pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, aeval_X, b, mul_comm]
      congr 1
      split_ifs with e
      · rw [e, pderiv_X_self, map_one, mul_one, this]
      · rw [pderiv_X_of_ne (Ne.symm e), map_zero, map_zero, mul_zero]
theorem w382262 [Infinite W] {S : Set (Fin 3 → W)} (hS : ∀ c : W, ∀ y ∈ S, c • y ∈ S) : ∃ Z : Finset (w704041 κ 2),
    (∀ G ∈ Z, w042895 G ∧ ∀ y ∈ S, aeval y G = 0) ∧ ∀ z : Fin 3 → κ, (∀ G ∈ Z, eval z G = 0) →
      ∀ H, (∀ y ∈ S, aeval y H = 0) → eval z H = 0 := by
  obtain ⟨Z, a, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := w704041 κ 2)
    {G : w704041 κ 2 | w042895 G ∧ ∀ y ∈ S, aeval y G = 0}).1 (IsNoetherian.noetherian _)
  refine ⟨Z, a, fun z hz H h => ?_⟩
  rw [← sum_homogeneousComponent H, map_sum]
  refine Finset.sum_eq_zero fun n _ => by_contra fun c => c ((Submodule.span_le (p := RingHom.ker (eval z))).2 hz
    (e.le (Submodule.subset_span ⟨(w042895.w647353 (homogeneousComponent_isHomogeneous n H)
      fun q => c (by rw [q, map_zero])).1, fun y hy => ?_⟩)))
  have k : ∀ (c : W) (H : w704041 κ 2), ((w572849 H).map (aeval y : w704041 κ 2 →ₐ[κ] W).toRingHom).eval c = aeval (c • y) H :=
    fun c H => by
      induction H using MvPolynomial.induction_on with
      | C a => simp [w572849]
      | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; simp [w572849, mul_comm c]
  have := congrArg (·.coeff n) (Polynomial.funext (q := 0) fun c =>
    (k c H).trans ((h _ (hS c y hy)).trans Polynomial.eval_zero.symm))
  rw [← w231890]
  exact (Polynomial.coeff_map _ _).symm.trans this

variable [IsDomain R]
theorem v807956 (f : v838904 κ 2) (ev : R →ₐ[κ] W) {u v : Fin 3 → R} (h : ev ∘ u = ev ∘ v) (e : f.v987712 u = f.v987712 v) (n : u ≠ v) :
    aeval (ev ∘ u) f.v511422 = 0 := by
  choose g a b using fun i => v393700 ev h (f.F i)
  have d : (Matrix.of g).det = 0 := by_contra fun d => n (sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d
    (funext fun i => (a i).symm.trans (sub_eq_zero.2 (congrFun e i)))))
  rw [v838904.v511422, AlgHom.map_det, ← map_zero ev, ← d, AlgHom.map_det]
  exact congrArg det (Matrix.ext fun i j => (b i j).symm)
theorem v037707 [IsAlgClosed κ] [CharZero κ] [IsAlgClosed W] (g : v838904 κ 2) (π : R →ₐ[κ] W) (ξ : Fin 3 → R) {x₀ : Fin 3 → W}
    (h0 : AlgebraicIndependent κ x₀) (e0 : g.v987712 x₀ = π ∘ ξ) (T : Set (R →ₐ[κ] W)) (H : w704041 κ 2)
    (h : ∀ x' : Fin 3 → W, AlgebraicIndependent κ x' → g.v987712 x' = π ∘ ξ →
      ∃ j : Fin 3 → R, g.v987712 j = ξ ∧ π ∘ j = x' ∧ ∀ ev ∈ T, ev (aeval j H) = 0)
    (y : Fin 3 → κ) (hy : ∀ G : w704041 κ 2, (∀ ev ∈ T, ev (aeval ξ G) = 0) → eval (g.v987712 y) G = 0) : eval y H = 0 := by
  classical
  have key : ∀ (L : Type) [CommRing L] [Algebra κ L] (z : Fin 3 → L) (p : Polynomial (w704041 κ 2)),
      aeval z (p.eval₂ g.pull.toRingHom H) = p.eval₂ (aeval (g.v987712 z) : w704041 κ 2 →ₐ[κ] L).toRingHom (aeval z H) :=
    fun L _ _ z p => (Polynomial.hom_eval₂ p _ (aeval z : w704041 κ 2 →ₐ[κ] L).toRingHom H).trans
      (congrArg (p.eval₂ · _) (RingHom.ext (g.w506261 z)))
  letI : Algebra (w704041 κ 2) W := (aeval (g.v987712 x₀) : w704041 κ 2 →ₐ[κ] W).toRingHom.toAlgebra
  haveI : FaithfulSMul (w704041 κ 2) W := (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2
    fun A z => (map_eq_zero_iff _ g.w338841).1 (h0.eq_zero_of_aeval_eq_zero _ ((g.w506261 x₀ A).trans z)))
  letI := FractionRing.liftAlgebra (w704041 κ 2) W
  haveI := FractionRing.isScalarTower_liftAlgebra (w704041 κ 2) W
  have hi : IsIntegral (w704041 κ 2) (aeval x₀ H) := (g.w979025 H).imp fun p a =>
    ⟨a.1, (key W x₀ p).symm.trans (by rw [a.2, map_zero])⟩
  have hL : IsIntegral (FractionRing (w704041 κ 2)) (aeval x₀ H) := hi.tower_top
  have m := minpoly.monic hi
  have c0 := h0.eq_zero_of_aeval_eq_zero _ ((key W x₀ _).trans (minpoly.aeval (w704041 κ 2) (aeval x₀ H)))
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing (w704041 κ 2)) hi
  generalize minpoly (w704041 κ 2) (aeval x₀ H) = χ at m c0 e
  have : ∀ r ∈ (minpoly (FractionRing (w704041 κ 2)) (aeval x₀ H)).aroots W, ∃ a : R, π a = r ∧
      (χ.map (aeval ξ : w704041 κ 2 →ₐ[κ] R).toRingHom).eval a = 0 ∧ ∀ ev ∈ T, ev a = 0 := fun r hr => by
    obtain ⟨σ, rfl⟩ := w901613.W.conj (κ := FractionRing (w704041 κ 2)) (a := aeval x₀ H) (b := r) fun p => by
      rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hL)
        (Polynomial.mem_aroots.1 hr).2 (minpoly.monic hL)]
    have fx : ∀ A : w704041 κ 2, σ (aeval (g.v987712 x₀) A) = aeval (g.v987712 x₀) A := (σ.restrictScalars (w704041 κ 2)).commutes
    let τ : W →ₐ[κ] W := { (σ : W →+* W) with commutes' := fun c => by simpa using fx (C c) }
    obtain ⟨j, a, b, c⟩ := h (τ ∘ x₀) (h0.map' σ.injective)
      ((w806794 g τ x₀).trans (.trans (funext fun i =>
        (by simpa using fx (X i) : σ (g.v987712 x₀ i) = g.v987712 x₀ i)) e0))
    exact ⟨_, (comp_aeval_apply _ _ _).trans ((congrArg (aeval · H) b).trans (comp_aeval_apply _ τ _).symm),
      by rw [Polynomial.eval_map, ← a, ← key, c0, map_zero], c⟩
  choose! a a1 a2 a3 using this
  have n := Polynomial.nodup_roots ((minpoly.irreducible hL).separable.map (f := algebraMap _ W))
  have c : Multiset.card ((minpoly (FractionRing (w704041 κ 2)) (aeval x₀ H)).aroots W) = χ.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, e, m.natDegree_map]
  have k := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Polynomial.monic_multisetProd_X_sub_C _) (m.map _)
    ((Multiset.prod_X_sub_C_dvd_iff_le_roots (m.map _).ne_zero _).2 ((Multiset.le_iff_subset (n.map_on (f := a)
      fun r u r' u' q => by rw [← a1 r u, q, a1 r' u'])).2 fun z hz => (Multiset.mem_map.1 hz).elim fun r q =>
        (Polynomial.mem_roots (m.map _).ne_zero).2 (q.2 ▸ a2 r q.1)))
    (by rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, m.natDegree_map]; exact c.ge)
  have k' : χ.map (aeval (g.v987712 y) : w704041 κ 2 →ₐ[κ] κ).toRingHom = Polynomial.X ^ χ.natDegree := Polynomial.ext fun i => by
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    split_ifs with q
    · rw [q, m.coeff_natDegree, map_one]
    refine hy _ fun ev u => ?_
    have := congrArg (fun p => (p.map ev.toRingHom).coeff i) k
    beta_reduce at this
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_congr rfl
      (g := fun _ => Polynomial.X) fun r hr => by simp [a3 r hr ev u], Multiset.map_const', Multiset.prod_replicate,
      Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg fun z => q (z.trans c)] at this
    exact this
  have := key κ y χ
  rw [c0, map_zero, ← Polynomial.eval_map, k', Polynomial.eval_pow, Polynomial.eval_X] at this
  exact eq_zero_of_pow_eq_zero this.symm

end
end w901613.w101355
