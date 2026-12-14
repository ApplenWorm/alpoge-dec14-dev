import P.M82723
import P.M12672

namespace w123946

open MvPolynomial w242173.K
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {g : E → ι → ℂ}

theorem w511780 {σ : Type} (p : MvPolynomial σ ℂ) {v : σ → ℂ} (h : ∀ c : ℂ, eval (c • v) p = 0)
    (d : ℕ) : eval v (homogeneousComponent d p) = 0 := by
  by_cases hd : p.totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd, map_zero]
  have : ∑ k ∈ Finset.range (p.totalDegree + 1),
      Polynomial.monomial k (eval v (homogeneousComponent k p)) = 0 := by
    refine Polynomial.funext fun c => ?_
    rw [Polynomial.eval_zero, ← h c, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent p, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w421579.v565175 (homogeneousComponent_isHomogeneous k p), Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  rwa [if_pos (by omega)] at this

theorem w024864 {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) {c : ℂ}
    (h : eval (c • (Fin.cons 1 0 : Fin (n + 1) → ℂ)) p ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ), Q.Monic ∧ ∀ (y : ℂ) (s : Fin n → ℂ),
      (∀ c : ℂ, eval (c • (Fin.cons y s : Fin (n + 1) → ℂ)) p = 0) → Q.eval₂ (eval s) y = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, eval (Fin.cons 1 0 : Fin (n + 1) → ℂ) (homogeneousComponent d p) ≠ 0 := by
    by_contra! k
    apply h
    rw [← sum_homogeneousComponent p, map_sum]
    exact Finset.sum_eq_zero fun d _ => by
      rw [w421579.v565175 (homogeneousComponent_isHomogeneous d p), k, mul_zero]
  have hq := homogeneousComponent_isHomogeneous d p
  set q := homogeneousComponent d p with hq'
  set a := eval (Fin.cons 1 0 : Fin (n + 1) → ℂ) q with ha
  have e1 : (finSuccEquiv ℂ n q).map (eval (0 : Fin n → ℂ)) = Polynomial.monomial d a := by
    refine Polynomial.funext fun t => ?_
    rw [← eval_eq_eval_mv_eval', Polynomial.eval_monomial, mul_comm, ha, ← w421579.v565175 hq]
    congr 2
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have e2 : (finSuccEquiv ℂ n q).coeff d = C a := by
    have z := (hq.finSuccEquiv_coeff_isHomogeneous d 0 rfl).totalDegree_le
    have z := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 z)
    have := congrArg (Polynomial.coeff · d) e1
    simp only [Polynomial.coeff_map, Polynomial.coeff_monomial_same] at this
    rw [z, eval_C] at this
    rw [z, this]
  refine ⟨Polynomial.C (C a⁻¹) * finSuccEquiv ℂ n q,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_, fun y s k => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ _).trans hq.totalDegree_le
  · rw [Polynomial.coeff_C_mul, e2, ← map_mul, inv_mul_cancel₀ hd, map_one]
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_eq_eval_map (p := finSuccEquiv ℂ n q),
      ← eval_eq_eval_mv_eval', hq', w511780 p k, mul_zero]

theorem w884741 (h : Cone U g) (A : E × ℂ →ₗ[ℂ] ι → ℂ) {m : ℕ}
    (hm : Module.finrank ℂ E + 1 ≤ m) (L : (ι → ℂ) →ₗ[ℂ] Fin (m + 1) → ℂ)
    (h₁ : ∀ u ∈ U, L (g u) ≠ 0) (h₂ : ∀ x, L (A x) = 0 → x = 0) :
    ∃ L' : (ι → ℂ) →ₗ[ℂ] Fin m → ℂ, (∀ u ∈ U, L' (g u) ≠ 0) ∧ ∀ x, L' (A x) = 0 → x = 0 := by
  classical
  obtain ⟨P, P0, hP⟩ := h.w499241 (κ := Fin (m + 1)) (by rw [Fintype.card_fin]; omega)
    fun j => ∑ i, C (L (Pi.single i 1) j) * X i
  have ev : ∀ v : ι → ℂ, (fun j => eval v (∑ i, C (L (Pi.single i 1) j) * X i)) = L v := by
    intro v
    funext j
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    simp [mul_comm]
  simp only [ev] at hP
  have ne : LinearMap.range (L.comp A) ≠ ⊤ := fun k => by
    have := LinearMap.finrank_range_le (L.comp A)
    rw [k] at this
    simp at this
    omega
  obtain ⟨η, hη⟩ : ∃ η, η ∉ LinearMap.range (L.comp A) := by
    by_contra! k
    exact ne (Submodule.eq_top_iff'.2 k)
  obtain ⟨w, w247127, w187560⟩ := ((w228199 P0 η).and_eventually
    ((LinearMap.range (L.comp A)).closed_of_finiteDimensional.isOpen_compl.mem_nhds hη)).exists
  have w187560 : w ∉ LinearMap.range (L.comp A) := w187560
  have w579066 : w ≠ 0 := fun k => w187560 (k ▸ zero_mem _)
  have rk : Module.finrank ℂ ((Fin (m + 1) → ℂ) ⧸ Submodule.span ℂ {w}) =
      Module.finrank ℂ (Fin m → ℂ) := by
    have := (Submodule.span ℂ {w}).finrank_quotient_add_finrank
    rw [finrank_span_singleton w579066] at this
    simp only [Module.finrank_fin_fun] at this ⊢
    omega
  let π := (LinearEquiv.ofFinrankEq _ _ rk).toLinearMap.comp (Submodule.span ℂ {w}).mkQ
  have hπ : ∀ y, π y = 0 → ∃ c : ℂ, c • w = y := fun y k => by
    simpa [π, Submodule.mem_span_singleton] using k
  refine ⟨π.comp L, fun u hu k => ?_, fun x k => ?_⟩
  · obtain ⟨c, hc⟩ := hπ _ k
    have c0 : c ≠ 0 := by
      rintro rfl
      exact h₁ u hu (by rw [← hc, zero_smul])
    apply w247127
    rw [← hP u hu c⁻¹, map_smul, ← hc, inv_smul_smul₀ c0]
  · obtain ⟨c, hc⟩ := hπ _ k
    by_cases c0 : c = 0
    · exact h₂ x (by rw [← hc, c0, zero_smul])
    · refine absurd ⟨c⁻¹ • x, ?_⟩ w187560
      rw [map_smul, LinearMap.comp_apply, ← hc, inv_smul_smul₀ c0]

theorem w615601 (h : Cone U g) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ,
      (∀ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = 0 → t = 0 ∧ c = 0) ∧
      ∀ i, ∃ Q : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ), Q.Monic ∧
        ∀ u ∈ U, ∀ c : ℂ, Q.eval₂ (eval (L.mulVec (c • g u))) (c * g u i) = 0 := by
  classical
  let A : E × ℂ →ₗ[ℂ] ι → ℂ :=
    (fderiv ℂ g u₀).toLinearMap.coprod (LinearMap.toSpanSingleton ℂ _ (g u₀))
  have hA : ∀ x, A x = 0 → x = 0 := by
    rintro ⟨t, c⟩ k
    have k : fderiv ℂ g u₀ t + c • g u₀ = 0 := k
    obtain rfl := h.w729444 u₀ hu t (-c) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left k)
    rw [map_zero, zero_add, smul_eq_zero, or_iff_left (h.ne u₀ hu)] at k
    rw [k]
    rfl
  have le : Module.finrank ℂ E + 1 ≤ Fintype.card ι := by
    simpa using LinearMap.finrank_le_finrank_of_injective
      ((injective_iff_map_eq_zero A).2 hA)
  have key : ∀ m, Module.finrank ℂ E + 1 ≤ m → (∃ L : (ι → ℂ) →ₗ[ℂ] Fin m → ℂ,
      (∀ u ∈ U, L (g u) ≠ 0) ∧ ∀ x, L (A x) = 0 → x = 0) →
      ∃ L : (ι → ℂ) →ₗ[ℂ] Fin (Module.finrank ℂ E + 1) → ℂ,
        (∀ u ∈ U, L (g u) ≠ 0) ∧ ∀ x, L (A x) = 0 → x = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact id
    | succ m hm ih => exact fun ⟨L, a, b⟩ => ih (w884741 h A hm L a b)
  let e := LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin ι).symm
  obtain ⟨L, h₁, h₂⟩ := key _ le ⟨e.toLinearMap, fun u hu k => h.ne u hu (e.map_eq_zero_iff.1 k),
    fun x k => hA x (e.map_eq_zero_iff.1 k)⟩
  refine ⟨LinearMap.toMatrix' L, fun t c k => ?_, fun i => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec] at k
    exact Prod.ext_iff.1 (h₂ (t, c) k)
  simp only [LinearMap.toMatrix'_mulVec]
  let T : (ι → ℂ) →ₗ[ℂ] Fin (Module.finrank ℂ E + 1 + 1) → ℂ :=
    { toFun := fun v => Fin.cons (v i) (L v)
      map_add' := fun a b => funext fun j => Fin.cases (by simp) (fun j => by simp) j
      map_smul' := fun c a => funext fun j => Fin.cases (by simp) (fun j => by simp) j }
  have w744651 : ∀ u ∈ U, T (g u) ≠ 0 := fun u hu k =>
    h₁ u hu (funext fun j => congrFun k j.succ)
  have cones : v144735 (J := Unit) (ι := fun _ => ι) U fun _ => g :=
    ⟨h.isOpen, h.conn, fun _ => h.w464246, fun u hu _ => h.ne u hu, by
      obtain ⟨K, a, b, c⟩ := h.w115587
      exact ⟨K, a, b, fun u hu => (c u hu).imp fun k hk => ⟨hk.1, fun _ => hk.2⟩⟩,
      fun u hu t k => (k ()).elim (h.w729444 u hu t)⟩
  obtain ⟨S, hS⟩ := cones.w916092 (J := Unit)
    (ι := fun _ => Fin (Module.finrank ℂ E + 1 + 1)) (f := fun _ u => T (g u))
    (fun _ u hu => (T.toContinuousLinearMap.analyticAt _).comp (h.w464246 u hu))
    (fun u hu _ => w744651 u hu) (by
      obtain ⟨K, a, b, c⟩ := h.w115587
      refine ⟨K, a, b, fun u hu => ?_⟩
      obtain ⟨k, hk, d, hd⟩ := c u hu
      exact ⟨k, hk, fun _ => ⟨d, by rw [hd, map_smul]⟩, fun _ => ⟨d, hd⟩⟩)
  have no : ¬ w619142 (RingHom.id ℂ) S
      fun _ => (Fin.cons 1 0 : Fin (Module.finrank ℂ E + 1 + 1) → ℂ) := fun k => by
    obtain ⟨u, hu, k⟩ := (hS _ fun _ k => one_ne_zero (congrFun k 0)).1 k
    obtain ⟨c, hc⟩ := k ()
    have e1 : (1 : ℂ) = c * g u i := congrFun hc 0
    have e2 : 0 = c • L (g u) := funext fun j => congrFun hc j.succ
    rcases smul_eq_zero.1 e2.symm with k | k
    · simp [k] at e1
    · exact h₁ u hu k
  simp only [w619142, not_forall] at no
  obtain ⟨c, p, hp, no⟩ := no
  obtain ⟨Q, w413276, w565278⟩ := w024864 (rename (fun x => x.2) p) (c := c ()) (by
    rw [eval_rename]
    exact no)
  refine ⟨Q, w413276, fun u hu d => w565278 _ _ fun c' => ?_⟩
  have := (hS (fun _ => T (g u)) fun _ => w744651 u hu).2 ⟨u, hu, fun _ => ⟨1, (one_smul _ _).symm⟩⟩
    (fun _ => c' * d) p hp
  rw [eval_rename, ← this]
  change eval _ p = eval _ p
  congr 2
  funext x
  have : (Fin.cons (d * g u i) (L (d • g u)) : Fin (Module.finrank ℂ E + 1 + 1) → ℂ) =
      d • T (g u) := by
    rw [← map_smul]
    rfl
  simp only [Function.comp, this, Pi.smul_apply, smul_eq_mul, mul_assoc]

end w123946
