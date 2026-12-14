import Mathlib
import P.M10184

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

open Metric Set Module MvPolynomial Topology

namespace w513889

theorem v616128 {n D : ℕ} {ι : Type} [Fintype ι] (q : ι → MvPolynomial (Fin n) ℝ)
    (hq : ∀ a, (q a).totalDegree ≤ D) (hc : (D + 1) ^ n < Fintype.card ι) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ ∑ a, c a • q a = 0 := by
  classical
  let m : (Fin n → Fin (D + 1)) → (Fin n →₀ ℕ) := fun γ =>
    Finsupp.equivFunOnFinite.symm fun j => (γ j : ℕ)
  let L : (ι → ℝ) →ₗ[ℝ] ((Fin n → Fin (D + 1)) → ℝ) :=
    LinearMap.pi fun γ => (lcoeff ℝ (m γ)).comp (Fintype.linearCombination ℝ q)
  have hk : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨c, hc1, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨c, hc0, ?_⟩
  ext μ
  by_contra w713276
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at w713276
  have w795580 : (∑ a, c a • q a).totalDegree ≤ D :=
    totalDegree_finsetSum_le fun a _ => (totalDegree_smul_le _ _).trans (hq a)
  have hμ : ∀ j, μ j < D + 1 := fun j => Nat.lt_succ_of_le
    ((monomial_le_degreeOf j (mem_support_iff.2 w713276)).trans ((degreeOf_le_totalDegree _ _).trans w795580))
  have h1 : (∑ a, c a • q a).coeff (m fun j => ⟨μ j, hμ j⟩) = 0 :=
    congrFun (LinearMap.mem_ker.1 hc1) (fun j => ⟨μ j, hμ j⟩)
  have h2 : (m fun j => ⟨μ j, hμ j⟩) = μ := by ext j; rfl
  rw [h2] at h1
  exact w713276 h1

theorem rel {n d : ℕ} (p : Fin n → MvPolynomial (Fin n) ℝ) (hp : ∀ j, (p j).totalDegree ≤ d)
    (i : Fin n) : ∃ A : Fin ((n * d + 2) ^ n + 1) → MvPolynomial (Fin n) ℝ, (∃ k, A k ≠ 0) ∧
      ∀ y : Fin n → ℝ, ∑ k, eval (fun j => eval y (p j)) (A k) * y i ^ (k : ℕ) = 0 := by
  classical
  have hE : (n * d + 2) ^ n < (n * d + 2) ^ n + 1 := Nat.lt_succ_self _
  generalize (n * d + 2) ^ n + 1 = E at hE ⊢
  have w465394 : 0 < E := by omega
  obtain ⟨c, hc0, hc⟩ := v616128 (D := E * (n * d + 1)) (ι := Fin E × (Fin n → Fin E))
    (fun a => (∏ j, p j ^ (a.2 j : ℕ)) * X i ^ (a.1 : ℕ)) (fun a => by
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (∏ j, p j ^ (a.2 j : ℕ)).totalDegree ≤ n * (E * d) := by
        refine (totalDegree_finsetProd _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (E * d) fun j _ => ?_).trans (by simp)
        exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (a.2 j).2.le (hp j))
      have h2 : (X i ^ (a.1 : ℕ) : MvPolynomial (Fin n) ℝ).totalDegree ≤ E := by
        rw [totalDegree_X_pow]; exact a.1.2.le
      calc _ ≤ n * (E * d) + E := add_le_add h1 h2
        _ = _ := by ring) (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ]
      calc (E * (n * d + 1) + 1) ^ n ≤ ((n * d + 2) * E) ^ n :=
            Nat.pow_le_pow_left (by nlinarith) n
        _ = (n * d + 2) ^ n * E ^ n := mul_pow _ _ _
        _ < E * E ^ n := Nat.mul_lt_mul_of_pos_right hE (pow_pos w465394 n))
  let m : (Fin n → Fin E) → (Fin n →₀ ℕ) := fun γ =>
    Finsupp.equivFunOnFinite.symm fun j => (γ j : ℕ)
  have hm : Function.Injective m := fun γ γ' h => funext fun j => Fin.ext (DFunLike.congr_fun h j)
  refine ⟨fun k => ∑ β, monomial (m β) (c (k, β)), ?_, fun y => ?_⟩
  · obtain ⟨⟨k, β⟩, ha⟩ := Function.ne_iff.1 hc0
    refine ⟨k, fun h => ha ?_⟩
    have h1 := congrArg (·.coeff (m β)) h
    simpa [coeff_sum, coeff_monomial, hm.eq_iff] using h1
  · have h1 := congrArg (eval y) hc
    rw [map_zero, map_sum, Fintype.sum_prod_type] at h1
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), smul_eval, map_mul, map_prod,
      map_pow, eval_X, mul_assoc]
    simp only [map_pow]
    rfl

theorem v288850 {n d : ℕ} (p : Fin n → MvPolynomial (Fin n) ℝ) (hp : ∀ j, (p j).totalDegree ≤ d)
    (S : Set (Fin n → ℝ)) (hS : S ∈ 𝓝 (0 : Fin n → ℝ)) :
    ∃ v ∈ S, ∃ T : Finset (Fin n → ℝ), T.card ≤ ((n * d + 2) ^ n) ^ n ∧
      ∀ y, (fun j => eval y (p j)) = v → y ∈ T := by
  classical
  choose A hA hA' using rel p hp
  choose k hk using hA
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 hS
  obtain ⟨v, w573381, hv'⟩ : ∃ v ∈ S, eval v (∏ i, A i (k i)) ≠ 0 := by
    by_contra hno
    push Not at hno
    refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) => hk i) ?_
    refine MvPolynomial.funext_set (fun _ => Ioo (-ε) ε) (fun _ => Ioo_infinite (by linarith))
      fun x hx => ?_
    rw [map_zero]
    refine hno x (hε ?_)
    rw [mem_ball_zero_iff, pi_norm_lt_iff ε0]
    exact fun j => abs_lt.2 (hx j (mem_univ j))
  rw [map_prod, Finset.prod_ne_zero_iff] at hv'
  let r : Fin n → Polynomial ℝ := fun i =>
    ∑ l, Polynomial.C (eval v (A i l)) * Polynomial.X ^ (l : ℕ)
  have w575353 : ∀ i, r i ≠ 0 := fun i h => hv' i (Finset.mem_univ i) (by
    have h1 := congrArg (fun s => Polynomial.coeff s (k i)) h
    simpa [r, Polynomial.coeff_X_pow, Fin.val_inj] using h1)
  have r1 : ∀ i, (r i).natDegree ≤ (n * d + 2) ^ n := fun i =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ l.2)
  refine ⟨v, w573381, Fintype.piFinset fun i => (r i).roots.toFinset, ?_, fun y hy => ?_⟩
  · rw [Fintype.card_piFinset]
    refine (Finset.prod_le_pow_card _ _ ((n * d + 2) ^ n) fun i _ => ?_).trans (by simp)
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (r1 i))
  · refine Fintype.mem_piFinset.2 fun i => ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (w575353 i), Polynomial.IsRoot.def]
    have h1 := hA' i y
    rw [hy] at h1
    simpa [r, Polynomial.eval_finsetSum] using h1

theorem w455305 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} (e : X ≃L[ℝ] (Fin n → ℝ))
    (C : w151962 X) (hU : ∀ x, x ∈ C.U) (hG : ∀ g ∈ C.G, ∃ l : X →L[ℝ] ℝ, g = l) {d : ℕ} {f : X → ℝ}
    (h : w704041 C d f) : ContDiff ℝ 1 f ∧
      ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ d ∧ ∀ x, f x = eval (e x) p := by
  induction h with
  | const c => exact ⟨contDiff_const, MvPolynomial.C c, by simp, fun x => by simp⟩
  | gen hg =>
    obtain ⟨l, rfl⟩ := hG _ hg
    refine ⟨l.contDiff, ∑ j, l (e.symm (Pi.single j 1)) • MvPolynomial.X j,
      totalDegree_finsetSum_le fun j _ => (totalDegree_smul_le _ _).trans (by simp), fun x => ?_⟩
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    rw [e.apply_symm_apply]
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp [mul_comm]
  | add _ _ h1 h2 =>
    obtain ⟨a1, p, w747348, c1⟩ := h1
    obtain ⟨a2, q, w583709, c2⟩ := h2
    exact ⟨a1.add a2, p + q, (totalDegree_add _ _).trans (max_le w747348 w583709), fun x => by
      rw [map_add, ← c1, ← c2]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨a1, p, w747348, c1⟩ := h1
    obtain ⟨a2, q, w583709, c2⟩ := h2
    exact ⟨a1.mul a2, p * q, (totalDegree_mul _ _).trans (add_le_add w747348 w583709), fun x => by
      rw [map_mul, ← c1, ← c2]⟩
  | mono hle _ h1 =>
    obtain ⟨a1, p, w747348, c1⟩ := h1
    exact ⟨a1, p, w747348.trans hle, c1⟩
  | congr he _ h1 =>
    rw [funext fun x => he x (hU x)]
    exact h1

theorem w361913 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : w151962 X)
    (hU : ∀ x, x ∈ C.U) (hG : ∀ g ∈ C.G, ∃ l : X →L[ℝ] ℝ, g = l) (d n : ℕ) (hn : finrank ℝ X = n) :
    w830823 C d (((n * d + 2) ^ n) ^ n) := by
  classical
  intro V _ _ _ F hF Z w512847
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hV : finrank ℝ V = n :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap (w512847 z₀ hz₀).2.2).finrank_eq.symm.trans hn
  let e : X ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simpa using hn)
  let e' : V ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simpa using hV)
  have h1 := fun j : Fin n => w455305 e C hU hG
    (hF ((ContinuousLinearMap.proj j).comp (e' : V →L[ℝ] (Fin n → ℝ))))
  have hd : ContDiff ℝ 1 F := e'.comp_contDiff_iff.1 (contDiff_pi.2 fun j => (h1 j).1)
  choose p hp hp' using fun j => (h1 j).2
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨U, w721042, w315701⟩ := Z.finite_toSet.t2_separation
  have h2 : ∀ z ∈ Z, F '' U z ∈ 𝓝 (0 : V) := fun z hz => by
    have h3 := (hd.contDiffAt.hasStrictFDerivAt one_ne_zero (x := z)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (w512847 z hz).2.2.2)
    rw [← (w512847 z hz).2.1, ← h3]
    exact Filter.image_mem_map ((w721042 z).2.mem_nhds (w721042 z).1)
  have h4 : e'.symm ⁻¹' (⋂ z ∈ Z, F '' U z) ∈ 𝓝 (0 : Fin n → ℝ) :=
    e'.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]; exact (Filter.biInter_finset_mem Z).2 h2)
  obtain ⟨v, w573381, T, hT, hT'⟩ := v288850 p hp _ h4
  have h5 : ∀ z ∈ Z, ∃ y ∈ U z, F y = e'.symm v := fun z hz => mem_iInter₂.1 w573381 z hz
  choose! y hy hy' using h5
  refine le_trans (Finset.card_le_card_of_injOn (fun z => e (y z)) (fun z hz => ?_)
    fun z hz z' hz' h => ?_) hT
  · refine hT' _ (funext fun j => ?_)
    rw [← hp', hy' z hz]
    simp
  · by_contra w713276
    have w911673 : y z = y z' := e.injective h
    exact Set.disjoint_left.1 (w315701 hz hz' w713276) (hy z hz) (w911673 ▸ hy z' hz')

end w513889

theorem w962431 : w513889 := by
  intro M W _ _ _ hM V _ _ _ F hF Z w512847
  have h := w513889.w361913 ((⟨univ, ∅⟩ : w151962 (Fin 0 → ℂ)).ext W) (fun x => ⟨mem_univ _, mem_univ _⟩)
    (by
      rintro g (⟨g', hg', -⟩ | ⟨l, rfl⟩)
      · exact absurd hg' (notMem_empty _)
      · exact ⟨l.comp (ContinuousLinearMap.snd ℝ _ _), rfl⟩) M _ finrank_prod V F hF Z w512847
  generalize finrank ℝ (Fin 0 → ℂ) + finrank ℝ W = n at hM h
  refine h.trans ?_
  calc ((n * M + 2) ^ n) ^ n ≤ (((M + 2) ^ 2) ^ n) ^ n :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) n) n
    _ = (M + 2) ^ (2 * n * n) := by rw [← pow_mul, ← pow_mul, mul_assoc]
    _ ≤ (M + 2) ^ (4 * (M + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

end w160848.K
