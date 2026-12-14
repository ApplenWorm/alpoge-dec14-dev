import P.M55432
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w736679
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555 w901613.W
open w955610 (v343061 v159054 w001567)
open w901613.w885523 (w231743 w366016 w219229 Lift w703009 w854589 w028416)
noncomputable section
variable {κ k Ω W σ τ : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

theorem w029846 (n d : τ → MvPolynomial σ Ω) (P : MvPolynomial τ κ) : ∃ P' : MvPolynomial σ Ω, ∀ (L : Type) [Field L] [Algebra Ω L]
    [Algebra κ L] [IsScalarTower κ Ω L] (t : σ → L), (∀ i, aeval t (d i) ≠ 0) →
      (aeval t P' = 0 ↔ aeval (fun i => aeval t (n i) / aeval t (d i)) P = 0) := by
  obtain ⟨P', D, h⟩ : ∃ P' D : MvPolynomial σ Ω, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra κ L] [IsScalarTower κ Ω L]
      (t : σ → L), (∀ i, aeval t (d i) ≠ 0) →
        aeval t D ≠ 0 ∧ aeval t P' = aeval t D * aeval (fun i => aeval t (n i) / aeval t (d i)) P := by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨C (algebraMap κ Ω a), 1, fun L _ _ _ _ t _ => by
        rw [map_one, one_mul, aeval_C, aeval_C, ← IsScalarTower.algebraMap_apply]; exact ⟨one_ne_zero, rfl⟩⟩
    | add p q hp hq =>
      obtain ⟨P, D, hp⟩ := hp
      obtain ⟨P', D', hq⟩ := hq
      refine ⟨P * D' + P' * D, D * D', fun L _ _ _ _ t z => ?_⟩
      rw [map_add, map_mul, map_mul, map_mul, (hp L t z).2, (hq L t z).2, map_add]
      exact ⟨mul_ne_zero (hp L t z).1 (hq L t z).1, by ring⟩
    | mul_X p i hp =>
      obtain ⟨P, D, hp⟩ := hp
      refine ⟨P * n i, D * d i, fun L _ _ _ _ t z => ?_⟩
      rw [map_mul, map_mul, (hp L t z).2, map_mul, aeval_X, mul_mul_mul_comm, mul_div_cancel₀ _ (z i)]
      exact ⟨mul_ne_zero (hp L t z).1 (z i), rfl⟩
  exact ⟨P', fun L _ _ _ _ t z => by rw [(h L t z).2, mul_eq_zero, or_iff_right (h L t z).1]⟩

theorem w018069 [Infinite k] (g : k →+* Ω) {P : MvPolynomial σ Ω} (h : ∀ s : σ → k, eval (g ∘ s) P = 0) : P = 0 :=
  funext_set (fun _ => Set.range g) (fun _ => Set.infinite_range_of_injective g.injective) fun x hx => by
    choose s hs using fun i => hx i trivial
    rw [map_zero, ← _root_.funext hs]
    exact h s

theorem w248023 (P : MvPolynomial (Option τ) κ) (y : τ → κ) : ∃ p : Polynomial κ, ∀ (L : Type) [Field L] [Algebra κ L] (z : L),
    Polynomial.aeval z p = aeval (fun o : Option τ => o.elim z fun i => algebraMap κ L (y i)) P :=
  ⟨aeval (fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)) P, fun L _ _ z =>
    (comp_aeval_apply _ _ _).trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> simp))⟩

theorem w839047 (s : k →+* Ω) {a : Ω} (h : a ≠ 0) : ∃ (φ : Ω →+ k) (Φ : MvPolynomial σ Ω → MvPolynomial σ k),
    φ a ≠ 0 ∧ (∀ b t, φ (b * s t) = φ b * t) ∧ ∀ H, (∀ μ, (Φ H).coeff μ = φ (H.coeff μ)) ∧
      (∀ m, H.IsHomogeneous m → (Φ H).IsHomogeneous m) ∧ ∀ x, eval x (Φ H) = φ (eval (s ∘ x) H) := by
  classical
  let _ := s.toAlgebra
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k a).1 h)
  have e : ∀ b t, φ (b * s t) = φ b * t := fun b t => by
    rw [mul_comm, mul_comm (φ b)]; exact _root_.map_smul φ t b
  have c : ∀ (H : MvPolynomial σ Ω) μ, (∑ ν ∈ H.support, monomial ν (φ (H.coeff ν))).coeff μ = φ (H.coeff μ) := fun H μ => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with z
    exacts [rfl, by rw [not_not.1 z, map_zero]]
  refine ⟨φ.toAddMonoidHom, _, hφ, e, fun H => ⟨c H, fun m u μ z => u fun y => z (by rw [c, y, map_zero]), fun x => ?_⟩⟩
  rw [eval_eq (s ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [eval_monomial, ← e, map_finsuppProd]
  simp only [map_pow]
  rfl

theorem w464056 {P : MvPolynomial w248617 κ} {e : ℕ × ℕ} (h : w888657 P e) (a b : W) (y : Fin 3 → W) (s : Fin 2 → W) :
    aeval (Sum.elim (a • y) (b • s)) P = a ^ e.1 * b ^ e.2 * aeval (Sum.elim y s) P := by
  unfold w888657 at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial d r hr =>
    subst hr
    induction d using Finsupp.induction_linear generalizing r with
    | zero => simp
    | add f g hf hg => rw [← mul_one r, ← monomial_mul, map_mul, map_mul, hf, hg, map_add, Prod.fst_add, Prod.snd_add]; ring
    | single i n => rcases i with i | i <;> simp [aeval_monomial, Finsupp.weight_single, mul_pow] <;> ring

theorem w083519 [CharZero κ] (x : Fin 3 → W) (w : Fin 2 → W) : ∃ R : Finset (MvPolynomial w248617 κ),
    (∀ P ∈ R, (∃ e, w888657 P e) ∧ aeval (Sum.elim x w) P = 0) ∧ ∀ P : MvPolynomial w248617 κ,
      (∀ a b : κˣ, aeval (Sum.elim (algebraMap κ W a • x) (algebraMap κ W b • w)) P = 0) →
      ∀ (y : Fin 3 → κ) s, w430761 R y s → aeval (Sum.elim y s) P = 0 := by
  haveI := charZero_of_injective_algebraMap (algebraMap κ W).injective
  obtain ⟨R, r1, r2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {P : MvPolynomial w248617 κ | (∃ e, w888657 P e) ∧ aeval (Sum.elim x w) P = 0}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨R, r1, fun P h y s z => ?_⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ × ℕ → κˣ × κˣ →* W, ∀ e p, χ e p = algebraMap κ W p.1 ^ e.1 * algebraMap κ W p.2 ^ e.2 :=
    ⟨fun e => ⟨⟨fun p => algebraMap κ W p.1 ^ e.1 * algebraMap κ W p.2 ^ e.2, by simp⟩, fun p p' => by
      simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul]; ring⟩, fun _ _ => rfl⟩
  have w842588 : Function.Injective χ := fun e e' c => by
    have c1 := (hχ _ _).symm.trans ((DFunLike.congr_fun c (.mk0 ((2 : ℕ) : κ) (by norm_num), 1)).trans (hχ _ _))
    have c2 := (hχ _ _).symm.trans ((DFunLike.congr_fun c (1, .mk0 ((2 : ℕ) : κ) (by norm_num))).trans (hχ _ _))
    simp only [Units.val_mk0, Units.val_one, map_one, one_pow, mul_one, one_mul, map_natCast, ← Nat.cast_pow,
      Nat.cast_inj] at c1 c2
    exact Prod.ext (Nat.pow_right_injective le_rfl c1) (Nat.pow_right_injective le_rfl c2)
  obtain ⟨T, c, hc, rfl⟩ : ∃ (T : Finset (ℕ × ℕ)) (c : ℕ × ℕ → MvPolynomial w248617 κ), (∀ e, w888657 (c e) e) ∧ ∑ e ∈ T, c e = P :=
    ⟨_, _, fun e => weightedHomogeneousComponent_isWeightedHomogeneous e P,
      (finsum_eq_sum _ (weightedHomogeneousComponent_finsupp P)).symm.trans (sum_weightedHomogeneousComponent _ P)⟩
  have k := linearIndependent_iff'.1 ((linearIndependent_monoidHom (κˣ × κˣ) W).comp χ w842588) T
    (fun e => aeval (Sum.elim x w) (c e)) (_root_.funext fun p => by
      rw [Finset.sum_apply, Pi.zero_apply, ← h p.1 p.2, map_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [w464056 (hc e), ← hχ, mul_comm]; rfl)
  rw [map_sum]
  exact Finset.sum_eq_zero fun e he => (Submodule.span_le.2 z : Submodule.span _ (R : Set (MvPolynomial w248617 κ)) ≤
    RingHom.ker (aeval (Sum.elim y s) : MvPolynomial w248617 κ →ₐ[κ] κ)) (r2.le (Submodule.subset_span ⟨⟨e, hc e⟩, k e he⟩))

variable [IsAlgClosed Ω] [Algebra Ω W] [IsScalarTower κ Ω W] {w : Fin 2 → W} (hw : AlgebraicIndependent Ω w)
include hw

theorem w715738 [IsAlgClosed k] [Fintype τ] {kt : Subfield κ} (ρ : k →+* Ω) (h : w703009 kt ρ) {v : τ → W}
    (w573381 : ∀ i, ∃ Θ : v838904 k 1, v i = (v817012 ρ Θ).v987712 w 0 / (v817012 ρ Θ).v987712 w 1) : w703009 kt v := fun P Q hP hQ => by
  choose Θ w573381 using w573381
  obtain rfl := _root_.funext w573381
  obtain ⟨P', p⟩ := w029846 (fun i => (v817012 ρ (Θ i)).F 0) (fun i => (v817012 ρ (Θ i)).F 1) P
  obtain ⟨Q', q⟩ := w029846 (fun i => (v817012 ρ (Θ i)).F 0) (fun i => (v817012 ρ (Θ i)).F 1) Q
  have d : ∀ i, aeval w ((v817012 ρ (Θ i)).F 1) ≠ 0 := fun i e => w905617 _ _ (hw.eq_zero_of_aeval_eq_zero _ e)
  have P0 : P' = 0 := hw.eq_zero_of_aeval_eq_zero _ ((p W w d).2 hP)
  have w828684 : Q' ≠ 0 := fun e => hQ ((q W w d).1 (by rw [e, map_zero]))
  obtain ⟨s, hs⟩ := not_forall.1 (mt (w018069 ρ) (mul_ne_zero w828684
    (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => w905617 (v817012 ρ (Θ i)) 1)))
  rw [map_mul, map_prod, mul_eq_zero, not_or] at hs
  have d' := fun i => Finset.prod_ne_zero_iff.1 hs.2 i (Finset.mem_univ i)
  obtain ⟨a, e⟩ : ∃ a : τ → k, ρ ∘ a = fun i => aeval (ρ ∘ s) ((v817012 ρ (Θ i)).F 0) / aeval (ρ ∘ s) ((v817012 ρ (Θ i)).F 1) :=
    ⟨_, _root_.funext fun i => (map_div₀ ρ _ _).trans (congrArg₂ (· / ·) (w201548 ρ s _) (w201548 ρ s _)).symm⟩
  obtain ⟨z, w617143, w020316, w209388⟩ := h (rename a P) (rename a Q) (by
    rw [aeval_rename, e]; exact (p Ω _ d').1 (by rw [P0, map_zero])) (by rw [aeval_rename, e]; exact mt (q Ω _ d').2 hs.1)
  rw [eval_rename] at w020316 w209388
  exact ⟨z ∘ a, fun i => w617143 _, w020316, w209388⟩

theorem w566004 [IsAlgClosed κ] (Θ : v838904 Ω 1) (h : Θ.v987712 w 0 / Θ.v987712 w 1 ∈ v510590 κ {w 0 / w 1}) :
    ∃ (ψ : v838904 κ 1) (c : W), ψ.d = Θ.d ∧ ψ.v987712 w = c • Θ.v987712 w := by
  obtain ⟨P, p1, p2⟩ : ∃ P : MvPolynomial (Option Unit) κ,
      aeval (fun o : Option Unit => o.elim (Θ.v987712 w 0 / Θ.v987712 w 1) fun _ => w 0 / w 1) P = 0 ∧ P ≠ 0 := by
    by_contra! c
    have := (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 c)).2
    rw [Set.range_const] at this
    exact this (isAlgebraic_adjoin_iff.1 (w571802.1 h))
  obtain ⟨y, hy⟩ := not_forall.1 (mt (w018069 (RingHom.id κ)) p2)
  obtain ⟨P', p'⟩ := w029846 (fun o : Option Unit => o.elim (Θ.F 0) fun _ => X 0) (fun o => o.elim (Θ.F 1) fun _ => X 1) P
  obtain ⟨P'', p''⟩ := w029846 (σ := Fin 2) (fun o : Option Unit => o.elim (C (algebraMap κ Ω (y none))) fun _ => X 0)
    (fun o => o.elim 1 fun _ => X 1) P
  obtain rfl : P' = 0 := hw.eq_zero_of_aeval_eq_zero _ ((p' W w fun o e => by
    cases o
    exacts [w905617 _ _ (hw.eq_zero_of_aeval_eq_zero _ e), X_ne_zero _ (hw.eq_zero_of_aeval_eq_zero _ e)]).2
    (Eq.trans (congrArg (aeval · P) (_root_.funext fun o => by cases o; exacts [rfl, by simp])) p1))
  have k : ∀ s : Fin 2 → κ, s 1 ≠ 0 → (eval (algebraMap κ Ω ∘ s) P'' = 0 ↔
      aeval (fun o : Option Unit => o.elim (algebraMap κ Ω (y none)) fun _ => algebraMap κ Ω (s 0 / s 1)) P = 0) :=
    fun s z => (p'' Ω _ fun o => by cases o <;> simp [z]).trans (Eq.congr_left (congrArg (aeval · P)
      (_root_.funext fun o => by cases o <;> simp)))
  have n : P'' ≠ 0 := fun e => hy ((map_eq_zero (algebraMap κ Ω)).1 ((aeval_algebraMap_apply Ω y P).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> simp))
      ((k ![y (some ()), 1] one_ne_zero).1 (by rw [e, map_zero])))))
  obtain ⟨μ, hμ⟩ := exists_coeff_ne_zero (w905617 Θ 0)
  obtain ⟨φ, Φ, a, b, d⟩ := w839047 (σ := Fin 2) (algebraMap κ Ω) hμ
  have z : (map (algebraMap κ Ω) (Φ (Θ.F 0)) * Θ.F 1 - map (algebraMap κ Ω) (Φ (Θ.F 1)) * Θ.F 0) * (P'' * X 1) = 0 :=
    w018069 (algebraMap κ Ω) fun s => by
    rw [map_mul, map_mul, eval_X, mul_eq_zero, mul_eq_zero, or_iff_not_imp_right, not_or, map_sub, map_mul, map_mul,
      w201548, w201548, (d _).2.2, (d _).2.2]
    rintro ⟨h1, h2⟩
    by_cases h3 : eval (algebraMap κ Ω ∘ s) (Θ.F 1) = 0
    · rw [h3, map_zero, map_zero, mul_zero, zero_mul, sub_zero]
    obtain ⟨p, hp⟩ := w248023 P fun _ => s 0 / s 1
    obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible
      (show IsAlgebraic κ (eval (algebraMap κ Ω ∘ s) (Θ.F 0) / eval (algebraMap κ Ω ∘ s) (Θ.F 1)) from ⟨p, fun e => h1
        ((k s ((_root_.map_ne_zero _).1 h2)).2 ((hp Ω _).symm.trans (by rw [e, map_zero]))), (hp Ω _).trans (Eq.trans
          (congrArg (aeval · P) (_root_.funext fun o => by cases o; exacts [rfl, by simp])) ((p' Ω (algebraMap κ Ω ∘ s)
            fun o => by cases o; exacts [h3, (aeval_X _ _).trans_ne h2]).1 (map_zero _)))⟩).isIntegral))
    rw [← mul_div_cancel₀ (eval (algebraMap κ Ω ∘ s) (Θ.F 0)) h3, ← hr, b, map_mul]
    ring
  obtain ⟨c, hc⟩ := v870094 Θ (G := fun i => map (algebraMap κ Ω) (Φ (Θ.F i))) (((d _).2.1 _ (Θ.hom 0)).map _)
    (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right (mul_ne_zero n (X_ne_zero _))))
  have c0 : c ≠ 0 := fun e => a (by
    have := hc 0
    rw [e, map_zero, zero_mul] at this
    rw [← (d _).1, (map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap κ Ω).injective)).1 this]
    rfl)
  refine ⟨⟨fun i => Φ (Θ.F i), Θ.d, Θ.d_pos, fun i => (d _).2.1 _ (Θ.hom i), fun s e => _root_.funext fun j =>
    (map_eq_zero (algebraMap κ Ω)).1 (congrFun (Θ.w721993 (algebraMap κ Ω ∘ s) fun i => ?_) j)⟩, algebraMap Ω W c, rfl,
    _root_.funext fun i => ?_⟩
  · have := congrArg (eval (algebraMap κ Ω ∘ s)) (hc i)
    rw [w201548, e, map_zero, map_mul, eval_C] at this
    exact (mul_eq_zero.1 this.symm).resolve_left c0
  · have := congrArg (aeval w) (hc i)
    rwa [aeval_map_algebraMap, map_mul, aeval_C] at this

end
end w901613.w736679
