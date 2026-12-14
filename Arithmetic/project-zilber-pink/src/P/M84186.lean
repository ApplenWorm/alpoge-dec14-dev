import P.M80636
import P.M51856
import P.M19784
import P.M33457
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w725121
open Matrix w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367 w810138.w250134 MvPolynomial
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w225675 w997872 v426578 Int v658437 v413262 w134706)
open w964983 (v930430 v376252 w731612)
open v568754 (v990159 w049370 w403676)
variable {D : w063846} {κ : Type}

theorem co (z : κ → ℂ) (P : MvPolynomial κ ℂ) (d : ℕ) :
    (aeval (fun i => Polynomial.C (z i) * Polynomial.X) P).coeff d = eval z (homogeneousComponent d P) := by
  have e : ∀ P, aeval (fun i => Polynomial.C (z i)) P = Polynomial.C (eval z P) := fun P =>
    (comp_aeval_apply z (Polynomial.CAlgHom (R := ℂ)) P).symm
  conv_lhs => rw [← P.sum_homogeneousComponent]
  simp only [map_sum, w964983.v715206.v526583 _ _ (homogeneousComponent_isHomogeneous _ P), e, Polynomial.finset_sum_coeff,
    Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
theorem w130823 (z : κ → ℂ) (l : ℂ) : (Polynomial.evalRingHom l).comp (aeval fun i => Polynomial.C (z i) * Polynomial.X).toRingHom =
    eval (l • z) := ringHom_ext (fun c => by simp) fun i => by simpa using mul_comm _ _
theorem w044465 {p : Polynomial ℂ} (h : ∀ l ≠ 0, p.eval l = 0) : p = 0 :=
  p.eq_zero_of_infinite_isRoot ((Set.finite_singleton 0).infinite_compl.mono h)
theorem w424390 {A : Type} {Y : Set A} {z : A → κ → ℂ} (i : v658437 Y z) {P : MvPolynomial κ ℂ}
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → eval (l • z y) P = 0) : P = 0 := by
  rw [← P.sum_homogeneousComponent]
  exact Finset.sum_eq_zero fun d _ => i d _ (homogeneousComponent_isHomogeneous d P) fun y m => by
    rw [← co, w044465 (p := aeval (fun i => Polynomial.C (z y i) * Polynomial.X) P) fun l n =>
      (RingHom.congr_fun (w130823 _ l) P).trans (h y m l n), Polynomial.coeff_zero]
theorem hint {A : Type} {Y : Set A} {z : A → κ → ℂ} {f : A → ℂ} {k : ℕ} {Q : Polynomial (MvPolynomial κ ℂ)} (m : Q.Monic)
    (h : ∀ y ∈ Y, ∀ l : ℂ, l ≠ 0 → Q.eval₂ (eval (l • z y)) (l ^ k * f y) = 0) : Int Y Set.univ k f z := by
  let c := fun i => homogeneousComponent ((Q.natDegree - i) * k) (Q.coeff i)
  have e : ∀ i, (∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (c i)).coeff i = c i := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with l
    · rfl
    · simp only [c, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), map_zero]
  have e1 := (e Q.natDegree).trans (show _ = 1 by simp [c, m.coeff_natDegree])
  have l := Polynomial.natDegree_sum_le_of_forall_le (n := Q.natDegree) (Finset.range (Q.natDegree + 1))
    (fun i => Polynomial.monomial i (c i)) fun i a => (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 a))
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ l e1, fun i => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [e, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero l (e1.trans_ne one_ne_zero)]
    exact homogeneousComponent_isHomogeneous _ _
  have := congrArg (·.coeff (Q.natDegree * k)) (w044465 (p := Q.eval₂ (aeval fun i => Polynomial.C (z y i) * Polynomial.X).toRingHom
    (Polynomial.monomial k (f y))) fun l n => (Polynomial.hom_eval₂ Q _ (Polynomial.evalRingHom l) _).trans (by
      rw [w130823, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, mul_comm, h y a l n]))
  simp only [Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff, Polynomial.monomial_pow, Polynomial.coeff_zero] at this
  rw [Polynomial.eval₂_finset_sum, ← this]
  refine Finset.sum_congr rfl fun i t => ?_
  rw [Polynomial.eval₂_monomial, ← co, ← Polynomial.coeff_mul_monomial _ (k * i), mul_comm k, ← add_mul,
    Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 t))]
  rfl
theorem w511153 [Fintype κ] {ι : Type} [Countable ι] (v : ι → κ → ℂ) (h : ∀ β, ∃ i, v i ⬝ᵥ β = 0) : ∃ i, v i = 0 :=
  (nonempty_interior_of_iUnion_of_closed (fun i => (LinearMap.ker (dotProductBilin ℂ ℂ (v i))).closed_of_finiteDimensional)
    (Set.eq_univ_of_forall fun β => Set.mem_iUnion.2 (h β))).imp fun i n => dotProduct_eq_zero _ fun β =>
      (Submodule.eq_top_of_nonempty_interior' _ n).ge (Submodule.mem_top (x := β))
theorem w102494 (H : Z.w063370) {σ : Type} [Fintype σ] {P : Ideal (MvPolynomial σ ℂ)} (pr : P.IsPrime) {h} (hn : h ∉ P) (i : κ → σ) (j : σ)
    (w236842 : ∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ zeroLocus ℂ P, eval y h ≠ 0 → (∀ a, ‖y (i a)‖ ≤ B) → ‖y j‖ ≤ C) :
    ∃ Q : Polynomial (MvPolynomial κ ℂ), Q.Monic ∧ Q.eval₂ (rename i).toRingHom (X j) ∈ P := by
  obtain ⟨Q, w097175, ev⟩ := H σ P (X j * h) h (Set.range i) pr hn fun B => (w236842 B).imp fun C c y hy ne b => by
    rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X]
    exact c y hy ne fun a => b _ ⟨a, rfl⟩
  let g : Set.range i → κ := fun r => r.2.choose
  have hg : ∀ r, i (g r) = r := fun r => r.2.choose_spec
  refine ⟨Q.map (rename g).toRingHom, w097175.map _, (pr.mem_or_mem (x := h) ?_).resolve_left hn⟩
  rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro y hy
  show eval y _ = 0
  rw [map_mul]
  rcases eq_or_ne (eval y h) 0 with z | ne
  · rw [z, zero_mul]
  have := ev y hy ne
  rw [map_mul, mul_div_cancel_right₀ _ ne, eval_X] at this
  have q : (eval y).comp ((rename i : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom.comp (rename g).toRingHom) =
      eval fun r : Set.range i => y r := ringHom_ext (fun _ => by simp) fun r => by simp [hg]
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, eval_X, q, this, mul_zero]
theorem w300128 {σ : Type} (i : κ → σ) (x : σ → ℂ) (Q : Polynomial (MvPolynomial κ ℂ)) (g : MvPolynomial σ ℂ) :
    eval x (Q.eval₂ (rename i).toRingHom g) = Q.eval₂ (eval (x ∘ i)) (eval x g) := by
  rw [Polynomial.hom_eval₂]; congr 1; exact ringHom_ext (fun _ => by simp) fun r => by simp
theorem w729444 {e r : ℕ} {F : (Fin e → ℂ) → Fin r → ℂ} {ρ : ℝ} (w873201 : 0 < ρ) (h : ∀ j, DifferentiableOn ℂ (F · j) (Metric.ball 0 ρ))
    (i : Function.Injective (fderiv ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0)) :
    ∃ L : Matrix (Fin (e + 1)) (Fin r) ℂ, ∀ P : MvPolynomial _ ℂ, (∀ s : ℂ, s ≠ 0 → ∀ v ∈ Metric.ball 0 ρ,
      eval (L *ᵥ (s • F v)) P = 0) → P = 0 := by
  obtain ⟨L, hL⟩ := (fderiv ℂ _ 0).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  refine ⟨LinearMap.toMatrix' L, fun P w047994 => by_contra fun P0 => ?_⟩
  have w344057 : Differentiable ℂ fun v : Fin (e + 1) → ℂ => (Fin.tail v : Fin e → ℂ) := differentiable_pi.2 fun i => differentiable_apply _
  have U : {v : Fin (e + 1) → ℂ | Fin.tail v ∈ Metric.ball 0 ρ} ∈ nhds 0 :=
    w344057.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ w873201)
  have w464246 : AnalyticAt ℂ (fun v : Fin (e + 1) → ℂ => (1 + v 0) • F (Fin.tail v)) 0 := analyticAt_pi_iff.2 fun j =>
    w174642.w247140.w464246 (((differentiable_apply 0).const_add 1).differentiableOn.mul ((h j).comp w344057.differentiableOn fun _ => id)) U
  have mp := ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp 0 w464246.hasStrictFDerivAt).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun v => ⟨v, LinearMap.congr_fun hL v⟩)
  refine mem_closure_iff_frequently.1 (w964983.v715206.w308310 P0 _) (mp ▸ Filter.eventually_map.2 ?_)
  filter_upwards [U, ContinuousAt.eventually_ne (g := fun v : Fin (e + 1) → ℂ => 1 + v 0) (y := 0)
    (continuous_const.add (continuous_apply 0)).continuousAt (by simp)] with v v1 v2
  exact not_not.2 ((congrArg (eval · P) (LinearMap.toMatrix'_mulVec L _).symm).trans (w047994 _ v2 _ v1))
theorem w424742 : D.w457948 ⊤ D.y₀ = v426578 D := by rw [w063846.w457948, (eq_top_iff.2 fun _ _ => w889875 : w398963 ⊤ = ⊤), top_inf_eq]; rfl

theorem w642268 (w925231 : w006228) (con : v568754.w538605) (it : v568754.w299484) (w333677 : v568754.w814104) (ib : Z.w063370) (w924829 : F.w311857) {M w k : ℕ} (m0 : 0 < M) (w894543 : 3 ∣ M)
    {Λ : Subgroup (w473129 D.n)} (w379032 : w049370 D M Λ) (w579066 : 0 < w) [Fintype κ] {z : w295602 D.n ℝ → κ → ℂ} (hz : ∀ i, w380327 D Λ 1 w (z · i))
    (w236842 : ∀ k f, D.w387038 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) {f : w295602 D.n ℝ → ℂ} (hf : w380327 D Λ 1 (w * k) f) :
    (∃ I : Fin (v426578 D + 1) → κ, v658437 D.X fun y => z y ∘ I) ∧ Int D.X Set.univ k f z := by
  simp only [w484330] at hz hf
  obtain ⟨r, θ, 𝒯, B⟩ := w925231 D M m0 w894543
  obtain ⟨a, a0, w338389⟩ := B.full
  obtain ⟨T, t1, t2⟩ := B.model.w344779 _ w350410
  obtain ⟨j₀, w823203⟩ := Function.ne_iff.1 (B.model.ne _ w350410)
  have N : D.w496948 ⊤ D.y₀ := ⟨w350410, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
  let S := v990159 (Sum.elim (Sum.elim (fun _ => a) fun _ : Unit => w * k) fun _ => w)
    (fun y => Sum.elim (Sum.elim (θ y) fun _ => f y) (z y)) D.X
  let ι : Fin r → (Fin r ⊕ Unit) ⊕ κ := fun j => .inl (.inl j)
  have p : (vanishingIdeal ℂ S).IsPrime := v568754.v113605 _ (by
    rintro ((i | i) | i); exacts [(B.w499379 i).1, hf.1.1, (hz i).1.1]) (w403806 w924829 D) ⟨_, w350410⟩
  choose C hC using fun j => w236842 a _ (mul_comm a w ▸ (w338389 w fun y => θ y j ^ w).2 ⟨X j ^ w, by
    simpa using (isHomogeneous_X ℂ j).pow w, fun _ _ => by simp⟩)
  have w456038 : ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → ∃ (s : ℂ), ∃ y ∈ D.X,
      x ∘ ι = s • θ y ∧ ∀ i, x (.inr i) ^ a = s ^ w * z y i ^ a := fun x x1 w838305 => by
    simp only [map_mul, map_prod, eval_X] at w838305
    choose s s0 y w223984 y2 using fun β : κ → ℂ => con D M _ θ 𝒯 m0 w894543 B a w Λ ⊤ D.y₀ (fun y => ∑ i, z y i ^ a * β i)
      (w473002 _ fun i => (w902096 D).mul_mem ((w902096 D).pow_mem (hz i).1 a) ((w902096 D).algebraMap_mem _)) ⟨a0, w338389⟩ w379032 (fun γ g y m => by
        simp only [(hz _).2 γ g y m, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]) N
      (fun o => eval x (Sum.elim (fun j => X (ι j)) (fun _ => ∑ i, X (.inr i) ^ a * MvPolynomial.C (β i)) o)) (fun F q =>
        (comp_aeval_apply _ (aeval x) F).symm.trans (x1 _ fun x' ⟨s, s0, y, m, e⟩ => (comp_aeval_apply _ (aeval x') F).trans
          (q _ ⟨s ^ a, pow_ne_zero _ s0, y, ⟨m, w889875⟩, by
            rintro (j | j) <;> simp [e, ι, Finset.mul_sum, mul_pow, ← pow_mul, mul_assoc, mul_comm a w]⟩)))
      (fun z => left_ne_zero_of_mul w838305 (by simpa using congrFun z j₀)) ⟨T, t1, by simpa using right_ne_zero_of_mul w838305⟩
    have e : ∀ β, x ∘ ι = s β • θ (y β) := fun β => funext fun j => by simpa using y2 β (.inl j)
    haveI : Countable (w473129 D.n) := Function.Injective.countable (β := Fin D.n → Fin D.n → ℤ) (Units.val_injective (α := w427199 D.n ℤ))
    obtain ⟨⟨γ, β⟩, q⟩ := w511153 (ι := {γ : w473129 D.n // ∃ β, y β = v089970 γ (y 0)}) (fun γ i => x (.inr i) ^ a -
        s γ.2.choose ^ w * z (y γ.2.choose) i ^ a) fun β => by
      obtain ⟨γ, -, g⟩ := (B.sep _ (w223984 0).1 _ (w223984 β).1).1 ⟨(s β)⁻¹ * s 0, mul_ne_zero (inv_ne_zero (s0 β)) (s0 0), by
        rw [mul_smul, ← e, e β, inv_smul_smul₀ (s0 β)]⟩
      refine ⟨⟨γ, β, g⟩, ?_⟩
      have u := (Exists.choose_spec (⟨β, g⟩ : ∃ β, y β = v089970 γ (y 0))).trans g.symm
      generalize Exists.choose _ = β' at u ⊢
      have v := y2 β (.inr ())
      rw [u, smul_left_injective ℂ (B.model.ne _ (w223984 β).1) (show s β' • θ (y β) = s β • θ (y β) by rw [← e, ← u, ← e])]
      simpa [dotProduct, sub_mul, Finset.mul_sum, mul_assoc, sub_eq_zero] using v
    exact ⟨_, _, (w223984 _).1, e _, fun i => sub_eq_zero.1 (congrFun q i)⟩
  have w475049 : ∀ B : ℝ, ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x (X (ι j₀) * ∏ i ∈ T, X (ι i)) ≠ 0 → (∀ i, ‖x (.inr i)‖ ≤ B) →
      ‖x ∘ ι‖ ≤ 1 + ‖C‖ * |B| ^ a := fun B x x1 w838305 w862646 => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    obtain ⟨s, y, m, e, e'⟩ := w456038 x x1 w838305
    obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w) a0
    have u : ‖ρ • z y‖ ≤ |B| := (pi_norm_le_iff_of_nonneg (abs_nonneg B)).2 fun i => le_trans (le_of_pow_le_pow_left₀ a0.ne'
      (norm_nonneg _) (by rw [← norm_pow, ← norm_pow, e', ← q, ← mul_pow]; rfl)) ((w862646 i).trans (le_abs_self B))
    have v : ‖(x ∘ ι) j‖ ^ w ≤ ‖C‖ * |B| ^ a := by
      rw [e, Pi.smul_apply, ← norm_pow, smul_eq_mul, mul_pow, ← q, norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_left (hC j y m) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, ← norm_smul]
      exact mul_le_mul ((le_abs_self _).trans (norm_le_pi_norm C j)) (pow_le_pow_left₀ (norm_nonneg _) u a) (by positivity) (norm_nonneg _)
    exact (le_total _ 1).elim (fun l => l.trans (le_add_of_nonneg_right (by positivity)))
      fun l => ((le_self_pow₀ l w579066.ne').trans v).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨R, r1, r2⟩ := it D M _ θ 𝒯 m0 w894543 B a (w * k) Λ _ ((w902096 D).pow_mem hf.1 a) ⟨a0, w338389⟩ w379032 fun γ g y m => by
    rw [Pi.pow_apply, hf.2 γ g y m, mul_pow, ← pow_mul, mul_comm a]; rfl
  choose Q w087246 w105579 using fun o => w102494 ib p (h := X (ι j₀) * ∏ i ∈ T, X (ι i)) (fun z => mul_ne_zero w823203 t2 (by
      simpa [ι] using z _ ⟨1, one_ne_zero, _, w350410, fun _ => rfl⟩)) Sum.inr o fun B => by
    rcases o with (j | j) | j
    · exact ⟨_, fun x x1 w838305 w862646 => (norm_le_pi_norm (x ∘ ι) j).trans (w475049 B x x1 w838305 w862646)⟩
    · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin r → ℂ) (1 + ‖C‖ * |B| ^ a)).bddAbove_image (f := fun v =>
        (R.natDegree + 1) * (1 + ∑ i ∈ Finset.range R.natDegree, ‖eval v (R.coeff i)‖) * ‖eval v 1‖) (Continuous.continuousOn
          ((continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun i _ => (continuous_eval _).norm))).mul
            (continuous_eval _).norm))
      refine ⟨K, fun x x1 w838305 w862646 => (w022064 r1 a0 ?_).trans (hK ⟨_, mem_closedBall_zero_iff.2 (w475049 B x x1 w838305 w862646), rfl⟩)⟩
      rw [one_pow, Polynomial.scaleRoots_one, ← eval_X (f := x) (.inl (.inr j)), ← map_pow, ← w300128]
      refine x1 _ fun x' ⟨s, _, y, m, e⟩ => (w300128 ι x' R _).trans ?_
      rw [← r2 (s ^ a) y m, Polynomial.eval_map, show x' ∘ ι = s ^ a • θ y from funext fun j => e _, map_pow, eval_X, e, mul_pow,
        pow_right_comm]
      rfl
    · exact ⟨B, fun _ _ _ x => x j⟩
  refine ⟨by_contra fun n => ?_, hint (w087246 (.inl (.inr ()))) fun y m l w702372 => ?_⟩
  swap
  · obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l w579066
    have := (w300128 _ _ _ _).symm.trans (w105579 (.inl (.inr ())) _ ⟨s, fun z => w702372 (by rw [z, zero_pow w579066.ne']), y, m, fun _ => rfl⟩)
    rw [eval_X] at this
    rw [← pow_mul]
    exact this
  have rk : v568754.w879198 S (v426578 D) := v568754.w389093 p Sum.inr (fun o => v568754.w110703 _ _ (Q o) (w087246 o) (by
      have e : (aeval (R := ℂ) fun i => Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ S) (X (Sum.inr i))).toRingHom =
          (Ideal.Quotient.mk _).comp (rename Sum.inr).toRingHom := ringHom_ext
        (fun c => (aeval_C _ c).trans (congrArg (Ideal.Quotient.mk _) (rename_C _ c)).symm)
        fun i => (aeval_X _ i).trans (congrArg (Ideal.Quotient.mk _) (rename_X _ i)).symm
      rw [e, Ideal.Quotient.mkₐ_eq_mk, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact w105579 o)) fun I => by_contra fun c => n ⟨I, fun j P g v => by_contra fun o => c ⟨P, o, fun x ⟨s, _, y, m, e⟩ => by
        rw [show (fun i => x (.inr (I i))) = s ^ w • z y ∘ I from funext fun i => e _, v568754.w615984 g, v y m, mul_zero]⟩⟩
  obtain ⟨ρ, Φ, w873201, -, c1, c2, w915672⟩ := w333677 D M _ θ 𝒯 m0 w894543 B ⊤ _ N
  obtain ⟨L, hL⟩ := w729444 (F := fun v => θ (Φ v)) w873201 (fun j => c2 _ (B.w499379 j).1) (w915672 1 one_ne_zero)
  obtain ⟨P, P0, w047994⟩ := (w424742.symm ▸ rk : v568754.w879198 S (D.w457948 ⊤ D.y₀)) fun i => ∑ j, MvPolynomial.C (L i j) * X (ι j)
  refine P0 (hL P fun l w702372 v v1 => ?_)
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l a0
  refine Eq.trans ?_ ((comp_aeval_apply _ (aeval _) P).symm.trans (w047994 _ ⟨s, fun z => w702372 (by
    rw [z, zero_pow a0.ne']), _, (c1 _ v1).1, fun _ => rfl⟩))
  refine congrArg (eval · P) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_C, aeval_X, ι, Sum.elim_inl]
  rfl
theorem w252017 {Γ : Subgroup (w473129 D.n)} {Y M : ℕ} (L : w816164 D Γ Y) (m : 3 ∣ M) : w049370 D M (Γ ⊓ D.w499190 M) := ⟨inf_le_right, ⟨by
  change Subgroup.relIndex _ _ ≠ 0
  rw [Subgroup.inf_relIndex_right]
  exact fun z => L.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right (Subgroup.closure_mono fun _ h =>
    ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 m).trans (h.2 i j)⟩) z)⟩⟩
theorem w518823 {Γ Γ' : Subgroup (w473129 D.n)} {Y Y' : ℕ} (L : w816164 D Γ Y) (L' : w816164 D Γ' Y') : w816164 D (Γ ⊓ Γ') (Y * Y') :=
  ⟨inf_le_left.trans L.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero L.2.1.ne' L'.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul L.2.2 L'.2.2)⟩
theorem w716304 {Γ Γ' : Subgroup (w473129 D.n)} {l k f} (h : w380327 D Γ l k f) (m : Γ' ≤ Γ) : w380327 D Γ' l k f := ⟨h.1, fun γ g => h.2 γ (m g)⟩
variable (w925231 : w006228) (con : v568754.w538605) (it : v568754.w299484) (w333677 : v568754.w814104) (ib : Z.w063370) (w924829 : F.w311857)
include w925231 con it w333677 ib w924829
theorem w044273 : w541723 := fun D Γ Y w κ _ z _ L w579066 hz w236842 =>
  have k := fun Γ' Y' k f (L' : w816164 D Γ' Y') (h : w380327 D Γ' 1 (w * k) f) => w642268 w925231 con it w333677 ib w924829 three_pos dvd_rfl
    (w252017 (w518823 L L') dvd_rfl) w579066 (fun i => w716304 (hz i) (inf_le_left.trans inf_le_left)) w236842
      (w716304 h (inf_le_left.trans inf_le_right))
  ⟨(k Γ Y 0 0 L w263818).1, fun Γ' Y' j f L' h => (k Γ' Y' j f L' h).2⟩
theorem w987613 (w575353 : v568754.w946046) : w219593 := fun D M w r z m0 w894543 w579066 hz w236842 => by
  haveI : Nonempty D.X := ⟨⟨_, w350410⟩⟩
  obtain ⟨m, η, C, C0, h1, h2, h3⟩ := w964983.v715206.w123179 r fun i (y : D.X) => z y i
  choose A hA using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 i)
  have e : ∀ y : D.X, (fun i => η i y) = of A *ᵥ z y := fun y => funext fun i => by rw [← hA, Finset.sum_apply]; rfl
  have s : ∀ i, w380327 D (D.w499190 M) 1 w fun y => (of A *ᵥ z y) i := fun i => w484330.2 ⟨w473002 Finset.univ fun j =>
    (w902096 D).smul_mem (hz j).1 (A i j), fun γ q y m => by
      beta_reduce
      rw [show z (v089970 γ y) = D.w825404 (v930430 D γ) y ^ w • z y from funext fun j => (hz j).2 γ q y m, mulVec_smul]; rfl⟩
  have i : v658437 D.X fun y => of A *ᵥ z y := fun j P p v => h3 j P p (funext fun y => by rw [w964983.v715206.w385876, e, v y y.2]; rfl)
  have k := fun Γ Y k f (L : w816164 D Γ Y) (h : w380327 D Γ 1 (w * k) f) => w642268 w925231 con it w333677 ib w924829 m0 w894543 (w252017 L w894543) w579066
    (fun i => w716304 (s i) inf_le_right) (fun k f h => (w236842 k f h).elim fun K q => ⟨|K| * C ^ k, fun y a => (q y a).trans (by
      rw [mul_assoc, ← mul_pow, ← e ⟨y, a⟩]
      exact mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _) (h2 ⟨y, a⟩) k) (by positivity) (abs_nonneg K))⟩)
    (w716304 h inf_le_left)
  have L : w816164 D (D.w499190 3) 1 := ⟨le_rfl, by simp⟩
  obtain ⟨⟨I, hI⟩, -⟩ := k _ _ 0 0 L w263818
  obtain rfl : m = v426578 D + 1 := le_antisymm (le_of_not_gt fun l => by
    obtain ⟨R, w669257, w588463⟩ := (w424742 ▸ w234091.w330145.w826746 w925231 w575353 it (w403806 w924829 D) m0 w894543 (w252017 L w894543) w579066 (b := fun _ => 1) fun i =>
      w484330.1 (w716304 ((mul_one w).symm ▸ s i) inf_le_right)) fun j => X (Fin.castLE l j)
    exact w669257 (rename_injective _ (Fin.castLE_injective l) ((w424390 i fun y a t t0 => (eval_rename _ _ _).trans (Eq.trans
      (congrArg (eval · R) (funext fun j => by simp)) ((comp_aeval_apply _ (aeval _) R).symm.trans (w588463 _ ⟨t, t0, y, a, fun j => rfl⟩)))).trans
      (map_zero _).symm))) (by
    simpa using Fintype.card_le_of_injective I fun a b q => X_injective (sub_eq_zero.1 (hI 1 _ ((isHomogeneous_X ℂ a).sub
      (isHomogeneous_X ℂ b)) fun y _ => by simp [q])))
  exact ⟨of A, i, fun Γ Y j f L h => (k Γ Y j f L h).2⟩
end w581521.w569026.w725121
