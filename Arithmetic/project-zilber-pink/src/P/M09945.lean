import P.M56532
import P.M47903

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.K
open Matrix MvPolynomial W W.w438850 A Filter Topology

variable {D : w063846} {M w r Δ Y : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} {y : w295602 D.n ℝ} {β : Fin (v426578 D) → w295602 D.n ℂ}
  {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : w295602 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
  {A A' : Fin (v426578 D + 1) → Fin r → ℂ}
def v642264 (ι : Fin r → σ) (a : Fin r → ℂ) : MvPolynomial σ ℂ := ∑ i, C (a i) * X (ι i)
abbrev w975141 (z : w295602 D.n ℝ → Fin r → ℂ) (A : Fin (v426578 D + 1) → Fin r → ℂ) (x : w295602 D.n ℝ) (j : Fin (v426578 D + 1)) : ℂ := ∑ i, A j i * z x i
def w049370 (z : w295602 D.n ℝ → Fin r → ℂ) (A : Fin (v426578 D + 1) → Fin r → ℂ) : Prop := ∀ i, Int D.X Set.univ 1 (z · i) (w975141 z A)
theorem w258334 (a : Fin r → ℂ) (v : σ → ℂ) : eval v (v642264 ι a) = ∑ i, a i * v (ι i) := by
  simp [v642264]
theorem w573793 (ι : Fin r → σ) (a : Fin r → ℂ) : (v642264 ι a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ _).C_mul _
theorem w886607.x (S : w886607 M w z wt u ι) (i : Fin r) : IsWeightedHomogeneous wt (X (ι i) : MvPolynomial σ ℂ) 1 := by
  exact S.one i ▸ isWeightedHomogeneous_X ℂ wt (ι i)
theorem w886607.v642264 (S : w886607 M w z wt u ι) (a : Fin r → ℂ) : IsWeightedHomogeneous wt (v642264 ι a) 1 := by
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => (S.x i).C_mul _
theorem w796195 (E : v200799 D M w z Δ) : w886607 M w z 1 z id := by
  exact ⟨fun i => (mul_one w).symm ▸ E.w357546 i, fun _ => rfl, fun _ _ => rfl⟩
theorem w549861 (E : v200799 D M w z Δ) (A : Fin (v426578 D + 1) → Fin r → ℂ) (j : Fin (v426578 D + 1)) : D.w387038 M w (w975141 z A · j) := by
  exact w249380 _ fun i _ => w793679 _ (E.w357546 i)
theorem w514545 (pr : w926680.w487890) (E : v200799 D M w z Δ) (hβ : w053045 D β) (A : Fin (v426578 D + 1) → Fin r → ℂ) :
    D.w387038 M (w * (v426578 D + 1) + 1) (v778588 D β (w975141 z A)) := by
  exact (pr D M w _ (w975141 z A) β id E.pos.2.1 E.pos.2.2.1 (w549861 E A) hβ).1
theorem w628545 {M' : ℕ} (E : v200799 D M w z Δ) (M0 : 0 < M') (S : w886607 M' w z wt u ι) (h : w049370 z A) (T : Subalgebra ℂ (w682062 D.X wt u))
    (hT : w056596 T) (hs : ∀ j, w284578 D.X wt u (v642264 ι (A j)) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => w866055 (a := 1) (k := wt o) S.x ((one_mul (wt o)).symm ▸ isWeightedHomogeneous_X ℂ wt o) ?_ hT fun i =>
    w866055 (a := 1) (k := 1) (fun j => S.v642264 (A j)) (S.x i) ?_ hT hs
  · simpa only [eval_X, S.eq] using E.int M' _ _ M0 (S.w357546 o)
  · simpa only [eval_X, S.eq, w258334] using h i
variable (c : w688233 D β cd) (E : v200799 D M w z Δ)
include c E
theorem w688233.v182749 {M' : ℕ} (S : w886607 M' w z wt u ι) (hd : w943908 D.X wt u (v426578 D) Y)
    (h : ∀ T, w056596 T → (∀ j, w284578 D.X wt u (v642264 ι (A j)) ∈ T) → ∀ x, x ∈ T) {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : IsWeightedHomogeneous wt f k) : ∃ n ≤ Y * (v426578 D + 1) ^ v426578 D, ∃ H, w463224 k n H ∧
      (∀ F, w284578 D.X wt u (aeval (fun o : Option _ => o.elim f fun j => v642264 ι (A j)) F) = 0 ↔ H ∣ F) ∧
      (∀ j F, IsWeightedHomogeneous (w788783 k) F j →
        ((∀ y ∈ D.X, eval (fun o : Option _ => o.elim (eval (u y) f) (w975141 z A y)) F = 0) ↔ H ∣ F)) ∧
      ∀ p, eval p H = 0 → ∃ v ∈ w065886 D.X wt u, eval v f = p none ∧ ∀ j, ∑ i, A j i * v (ι i) = p (some j) := by
  have := c.v202846 S.w357546
  obtain ⟨J, w513829⟩ := E.w729444 β c.bs _ w964983.P.w350410
  have hg : ∀ o : Option (Fin (v426578 D + 1)), IsWeightedHomogeneous wt (o.elim f fun j => v642264 ι (A j)) (w788783 k o) := fun o => by
    cases o
    exacts [hf, S.v642264 _]
  obtain ⟨-, n, n1, H, h1, h2⟩ := w632733.A.v182749 hd _ ((w390991 fun j => S.x (J j)).2 (by
    simpa only [eval_X, S.eq] using c.v777704 (fun j => (E.w357546 (J j)).1.1) w964983.P.w350410 w513829)) k _ hg h
  refine ⟨n, n1, H, h1, h2, fun j F hF => ?_, fun p hp => ?_⟩
  · rw [← h2, w400578 (w941637.v004018 hg hF)]
    refine forall₂_congr fun y _ => Eq.congr_left ((congrArg (fun x => eval x F) (funext fun o => ?_)).trans (w750584 _ _ F).symm)
    cases o <;> simp only [Option.elim, w258334, S.eq]
  · obtain ⟨v, v1, v2⟩ := up _ (fun T hT hs => h T hT fun j => hs (some j)) p fun F hF => by
      obtain ⟨G, rfl⟩ := (h2 F).1 hF
      rw [map_mul, hp, zero_mul]
    exact ⟨v, v1, v2 none, fun j => (w258334 _ _).symm.trans (v2 (some j))⟩
theorem w688233.w379032 (h : ∀ T, w056596 T → (∀ j, w284578 D.X 1 z (v642264 id (A j)) ∈ T) → ∀ x, x ∈ T) : w049370 z A := by
  intro i
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.v182749 E (w796195 E) (v957260 E E.pos.2.1 E.pos.2.2.2.1 (w796195 E).w357546 le_rfl) h ((w796195 E).x i)
  exact h1.int (by simpa using (h2 _ H h1.hom).2 dvd_rfl)
theorem w688233.w857505 : ∃ A, w049370 z A := by
  have := c.v202846 (w796195 E).w357546
  have e : ∀ (N : Fin (v426578 D + 1) → Fin r → ℤ) j, w284578 D.X 1 z (v642264 id fun i => N j i) = w384715 N (fun i => w284578 D.X 1 z (X i)) j :=
    fun N j => by simp [v642264, w384715]
  obtain ⟨N, -, h⟩ := proj (τ := Fin (v426578 D + 1)) (fun i => w284578 D.X 1 z (X i)) _ (fun N i => by
    obtain ⟨F, w085608, f1, -, f2⟩ := v655071 (v957260 E E.pos.2.1 E.pos.2.2.2.1 (w796195 E).w357546 le_rfl) 1
      (fun o => o.elim (X i) fun j => v642264 id fun i => N j i) fun o => by
        cases o
        exacts [(w796195 E).x i, (w796195 E).v642264 _]
    rw [show (fun o : Option (Fin (v426578 D + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, w085608, f1, by simpa only [e] using w353225 _ (w297871.2 f2)⟩) Finset.univ
  exact ⟨fun j i => N j i, c.w379032 E fun T hT hs => gen T fun i => h T hT (fun j => e N j ▸ hs j) i (Finset.mem_univ i)⟩
theorem w688233.w423843 (hY : Δ * M ^ D.n ^ 2 * w ^ v426578 D ≤ Y) (h : w049370 z A) : ∃ q : MvPolynomial (Fin (v426578 D + 1) × Fin r) ℂ,
    eval A.uncurry q ≠ 0 ∧ q.totalDegree ≤ Y * (r * (Y * (v426578 D + 1) ^ v426578 D) + 1 + 1) ^ v426578 D * 1 ∧
      ∀ A' : Fin (v426578 D + 1) → Fin r → ℂ, eval A'.uncurry q ≠ 0 → w049370 z A' := by
  have := c.v202846 (w796195 E).w357546
  have hd := v957260 E E.pos.2.1 E.pos.2.2.2.1 (w796195 E).w357546 hY
  have h1 : ∀ i, w284578 D.X 1 z (X i) ^ (Y * (v426578 D + 1) ^ v426578 D) ∈ Ideal.span (Set.range fun j => w284578 D.X 1 z (v642264 id (A j))) := fun i => by
    obtain ⟨n, n1, H, h1, h2, -⟩ := c.v182749 E (w796195 E) hd (w628545 E E.pos.2.1 (w796195 E) h) ((w796195 E).x i)
    exact Ideal.pow_mem_of_pow_mem _ (h1.w857491 one_pos _ _ (w353225 _ ((h2 H).2 dvd_rfl))) n1
  generalize Y * (v426578 D + 1) ^ v426578 D = n at h1
  obtain ⟨q, w087246, w105579, w358612⟩ := w955998 hd (fun a j => v642264 id (a.curry j)) (fun _ => 1) (fun _ _ => (w796195 E).v642264 _) 1 (fun y _ j =>
    ⟨v642264 (Prod.mk j) (z y), (w573793 _ _).totalDegree_le, fun a => by simp [w258334, mul_comm]⟩) (r * n + 1) (fun _ => by omega)
    A.uncurry (w546767 _ n _ h1 (by simp))
  exact ⟨q, w087246, w105579, fun A' h' => c.w379032 E (w599363 (g := fun j => v642264 id (A' j)) (fun _ => (w796195 E).v642264 _) (r * n) (w358612 A'.uncurry h'))⟩
theorem w688233.w312021 (hy : y ∈ D.X) (a : Fin r → ℂ) (ha : a ⬝ᵥ z y = 1) : ∃ l : Fin (v426578 D) → Fin r → ℂ,
    w049370 z (Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a) := by
  have := c.v202846 (w796195 E).w357546
  obtain ⟨A, hA⟩ := c.w857505 E
  have h0 := w628545 E E.pos.2.1 (w796195 E) hA
  obtain ⟨n, -, H, h1, h2, -⟩ := c.v182749 E (w796195 E) (v957260 E E.pos.2.1 E.pos.2.2.2.1 (w796195 E).w357546 le_rfl) h0 ((w796195 E).v642264 a)
  obtain ⟨p, -, hp⟩ := w623496 _ (mul_ne_zero (X_ne_zero 0) (w455697
    (fun e => h1.mon.ne_zero (by rw [e, map_zero])) h2 fun e => by
      have := (w400578 ((w796195 E).v642264 a)).1 e y hy
      rw [w258334] at this
      exact one_ne_zero (ha.symm.trans this)))
  generalize (fun i => (p i : ℂ)) = x at hp
  rw [map_mul, eval_X, w651308] at hp
  let L : (Fin r → ℂ) →ₗ[ℂ] w682062 D.X 1 z := Fintype.linearCombination ℂ fun i => w284578 D.X 1 z (X i)
  have hL : ∀ a, w284578 D.X 1 z (v642264 id a) = L a := fun a => by simp [v642264, L, Fintype.linearCombination_apply, ← smul_eq_C_mul]
  have h3 := h1.hom
  rw [show w788783 1 = 1 from funext fun o => by cases o <;> rfl] at h3
  refine ⟨fun j => x 0 • A j.succ - x j.succ • A 0, c.w379032 E fun T hT hs => h0 T hT ?_⟩
  simp only [hL] at hs ⊢
  have h4 : ∀ j, x 0 • L (A j) - x j • L (A 0) ∈ T := fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using T.add_mem (hs j.succ) (T.smul_mem (hs 0) ((x 0 • A j.succ - x j.succ • A 0) ⬝ᵥ z y))
  have h5 : L (A 0) ∈ T := by
    refine v122109 h3 _ (right_ne_zero_of_mul hp) T hT (fun o => o.elim (x 0 • L a) fun j => x 0 • L (A j) - x j • L (A 0))
      (fun o => by cases o; exacts [T.smul_mem (hs 0) _, h4 _]) _ ?_
    have w911673 := w941637.w915046 (algebraMap ℂ _) h3 (algebraMap ℂ _ (x 0)) fun o : Option _ =>
      w284578 D.X 1 z (o.elim (v642264 id a) fun j => v642264 id (A j))
    rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (h2 H).2 dvd_rfl, mul_zero] at w911673
    refine Eq.trans (congrArg (fun x => aeval x H) (funext fun o => ?_)) w911673
    cases o <;> simp [hL, Algebra.smul_def]
  exact fun j => w925471 T (c := x 0) (left_ne_zero_of_mul hp) (by simpa using T.add_mem (h4 j) (T.smul_mem h5 (x j)))
set_option maxHeartbeats 800000 in
theorem w688233.w317323 (pr : w926680.w487890) (sd : w129353) (hy : y ∈ D.X) : ∃ A, w049370 z A ∧ w975141 z A y = Fin.cons 1 0 ∧ w656015 M z 1 (w975141 z A · 0) ∧
    ∀ x ∈ D.X, (∀ j : Fin (v426578 D), w975141 z A x j.succ = 0) → w975141 z A x 0 ≠ 0 → v778588 D β (w975141 z A) x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Fin r → ℂ, a ⬝ᵥ z y = 1 ∧ w656015 M z 1 fun x => a ⬝ᵥ z x := by
    obtain ⟨a, h1, h2⟩ := E.w030417 y hy
    refine ⟨(a ⬝ᵥ z y)⁻¹ • a, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1], fun ε ε0 => ?_⟩
    obtain ⟨K, w456038, w475049, w303567⟩ := h2 _ (mul_pos (norm_pos_iff.2 h1) ε0)
    refine ⟨K, w456038, w475049, fun x hx => ?_⟩
    beta_reduce
    rw [smul_dotProduct, norm_smul, norm_inv, pow_one, inv_mul_le_iff₀ (norm_pos_iff.2 h1), ← mul_assoc]
    exact w303567 x hx
  have w210557 := fun i => (E.w357546 i).1.1
  let B : (Fin (v426578 D) → Fin r → ℂ) → Fin (v426578 D + 1) → Fin r → ℂ := fun l => Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a
  let ζ : w295602 D.n ℝ → Fin r → ℂ := fun x => z x - (a ⬝ᵥ z x) • z y
  have e1 : ∀ l x (j : Fin (v426578 D)), w975141 z (B l) x j.succ = ∑ i, l j i * ζ x i := fun l x j => by
    show (l j - (l j ⬝ᵥ z y) • a) ⬝ᵥ z x = l j ⬝ᵥ (z x - (a ⬝ᵥ z x) • z y)
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have w046715 : ∀ i, D.w750543 (ζ · i) := fun i => (v549765 D).sub_mem (w210557 i) ((v549765 D).mul_mem (w549861 E (B 0) 0).1.1 ((v549765 D).algebraMap_mem _))
  have w192902 : ζ y = 0 := by simp [ζ, ha]
  have w595371 : ∀ l, ∀ x ∈ D.X, (∀ j : Fin (v426578 D), w975141 z (B l) x j.succ = 0) → w975141 z (B l) x 0 ≠ 0 →
      (∀ ξ, of l *ᵥ fderiv ℂ (fun v => ζ (v749107 D β v)) (cd x) ξ = 0 → ξ = 0) → v778588 D β (w975141 z (B l)) x ≠ 0 := fun l x hx h1 h2 h3 => by
    refine (w616527 _ _).2 fun t ξ h => ?_
    have h4 := h3 ξ (funext fun j => by
      have := h j.succ
      simp only [h1, zero_mul, zero_add] at this
      simp only [e1, c.w675805 w046715 _ hx, Finset.sum_mul, mul_assoc] at this
      simpa only [mulVec, dotProduct, of_apply, c.w167990 w046715 hx, Finset.mul_sum, Pi.zero_apply] using Finset.sum_comm.trans this)
    exact ⟨by simpa [h4, h2] using h 0, h4⟩
  have w488775 : ∀ j i, Differentiable ℂ fun l => B l j i := fun j i => by
    cases j using Fin.cases <;> simp only [B, Fin.cons_zero, Fin.cons_succ, dotProduct] <;> fun_prop
  obtain ⟨l₀, h0⟩ := c.w312021 E hy a ha
  obtain ⟨q, w087246, -, w105579⟩ := c.w423843 E le_rfl h0
  obtain ⟨l₁, h1⟩ : ∃ l, v778588 D β (w975141 z (B l)) y ≠ 0 := by
    obtain ⟨J, w513829⟩ := E.w729444 β c.bs y hy
    obtain ⟨g, hg⟩ := (fderiv ℂ (fun v => ζ (v749107 D β v)) (cd y)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ξ h => ((w616527 _ _).1 w513829 (-∑ i, v592540 D (β i) (w975141 z (B 0) · 0) y * ξ i) ξ fun j => by
        have h2 := (c.w167990 w046715 hy ξ (J j)).symm.trans (congrFun h (J j))
        have h3 : ∀ i, v592540 D (β i) (ζ · (J j)) y = v592540 D (β i) (z · (J j)) y - v592540 D (β i) (w975141 z (B 0) · 0) y * z y (J j) := fun i =>
          (c.w994966 (w046715 _) hy i).unique ((c.w994966 (w210557 _) hy i).sub ((c.w994966 (w549861 E (B 0) 0).1.1 hy i).mul_const _))
        simp only [h3, sub_mul, Finset.sum_sub_distrib, mul_right_comm _ (z y (J j)), ← Finset.sum_mul] at h2
        exact Eq.trans (by simp only [Function.comp]; ring) h2).2)
    exact ⟨LinearMap.toMatrix' g, w595371 _ y hy (fun j => (e1 _ y j).trans (by simp [w192902])) (ha.trans_ne one_ne_zero) fun ξ h =>
      (LinearMap.congr_fun hg ξ).symm.trans ((LinearMap.toMatrix'_mulVec g _).symm.trans h)⟩
  have d1 : Differentiable ℂ fun l => eval (B l).uncurry q := by
    simp only [eval_eq', Function.uncurry]
    fun_prop
  have d2 : Differentiable ℂ fun l => v778588 D β (w975141 z (B l)) y := by
    simp only [c.w336737 w210557 _ hy]
    fun_prop
  obtain ⟨l, l1, w079641, w166225⟩ := (sd _ _ _ (fun v => ζ (v749107 D β v)) c.op (differentiableOn_pi.2 fun i => c.w499379.1 (w046715 i))).exists_mem_open
    ((isOpen_ne_fun d1.continuous continuous_const).inter (isOpen_ne_fun d2.continuous continuous_const)) (both d1 d2 w087246 h1)
  refine ⟨B l, w105579 _ w079641, funext fun j => ?_, hd, fun x hx h2 h3 => ?_⟩
  · cases j using Fin.cases
    exacts [ha, (e1 _ y _).trans (by simp [w192902])]
  by_cases h4 : ζ x = 0
  · obtain ⟨γ, hγ, rfl⟩ := E.sep y hy x hx ⟨_, h3, sub_eq_zero.1 h4⟩
    rw [(w514545 pr E c.bs _).2 γ hγ y hy]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_pow E.pos.2.2.2.1.ne' ((c.w825404 E hγ).1 y hy))) w166225
  · refine w595371 l x hx h2 h3 (l1 _ (c.inv x hx).1 ?_ ?_) <;> simp only [(c.inv x hx).2]
    exacts [h4, funext fun j => (e1 l x j).symm.trans (h2 j)]

end w581521.w632733.K
