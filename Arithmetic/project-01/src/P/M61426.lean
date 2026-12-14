import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w039315
open MvPolynomial Set Matrix
open scoped Pointwise
variable {k σ τ : Type} [Field k]

theorem w217862 (R : Type) [CommRing R] (e : ℕ) : homogeneousSubmodule τ R e = Submodule.span R (range (X : τ → MvPolynomial τ R) ^ e) := by
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Submodule.span_pow]

theorem v489398 [Fintype τ] {e : ℕ} {H : MvPolynomial τ k} (h : H.IsHomogeneous e) : ∃ p : (Fin e → τ) → k, ∀ v : τ → k, eval v H = p ⬝ᵥ fun w => ∏ s, v (w s) := by
  classical
  have m : H ∈ Submodule.span k (range (X : τ → MvPolynomial τ k) ^ e) := (w217862 k e).le h
  clear h
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
    choose w hw using fun s => (f s).2
    refine ⟨Pi.single w 1, fun v => ?_⟩
    rw [single_one_dotProduct, List.prod_ofFn, map_prod]
    exact Finset.prod_congr rfl fun s _ => by rw [← hw, eval_X]
  | zero => exact ⟨0, fun v => by rw [map_zero, zero_dotProduct]⟩
  | add _ _ _ _ a b =>
    obtain ⟨p, a⟩ := a
    obtain ⟨q, b⟩ := b
    exact ⟨p + q, fun v => by rw [map_add, a, b, add_dotProduct]⟩
  | smul c _ _ a =>
    obtain ⟨p, a⟩ := a
    exact ⟨c • p, fun v => by rw [smul_eval, a, smul_dotProduct, smul_eq_mul]⟩

theorem w277842 [Fintype τ] {e : ℕ} (p : (Fin e → τ) → k) (c : k) (v : τ → k) : (p ⬝ᵥ fun w => ∏ s, (c • v) (w s)) = c ^ e * p ⬝ᵥ fun w => ∏ s, v (w s) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem w455305 [Fintype τ] {e : ℕ} (p : (Fin e → τ) → k) (u : τ → MvPolynomial σ k) : ∃ P : MvPolynomial σ k, ∀ v, eval v P = p ⬝ᵥ fun w => ∏ s, eval v (u (w s)) :=
  ⟨∑ w, C (p w) * ∏ s, u (w s), fun v => by simp only [dotProduct, map_sum, map_mul, map_prod, eval_C]⟩

theorem v804236 [Fintype τ] [Infinite k] {g : MvPolynomial τ k} {v : τ → k} (h : ∀ c : k, c ≠ 0 → eval (c • v) g = 0) (e : ℕ) : eval v (homogeneousComponent e g) = 0 := by
  have z : ∑ n ∈ Finset.range (g.totalDegree + 1), Polynomial.monomial n (eval v (homogeneousComponent n g)) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((finite_singleton (0 : k)).infinite_compl.mono fun c m => by
      refine Eq.trans ?_ (h c m)
      conv_rhs => rw [← sum_homogeneousComponent g, map_sum]
      refine (map_sum (Polynomial.evalRingHom c) _ _).trans (Finset.sum_congr rfl fun n _ => ?_)
      obtain ⟨p, hp⟩ := v489398 (homogeneousComponent_isHomogeneous n g)
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, hp, hp, w277842, mul_comm])
  by_cases l : g.totalDegree < e
  · rw [homogeneousComponent_eq_zero _ _ l, map_zero]
  · have c := (map_sum (Polynomial.lcoeff k e) _ _).symm.trans (congrArg (Polynomial.lcoeff k e) z)
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.coeff_zero] at c
    rwa [if_pos (Finset.mem_range.2 (by omega))] at c

def w065886 (S : Set (σ → k)) : Set (σ → k) := {x | ∀ P, (∀ w ∈ S, eval w P = 0) → eval x P = 0}

theorem w065886.w373349 {S : Set (σ → k)} {T : Set (τ → k)} {x : σ → k} (h : x ∈ w065886 S) (f : τ → σ) (m : ∀ w ∈ S, w ∘ f ∈ T) : x ∘ f ∈ w065886 T :=
  fun P z => (eval_rename f x P).symm.trans (h _ fun w o => (eval_rename f w P).trans (z _ (m w o)))

theorem w653539 (s : k ≃+* k) (x : σ → k) (P : MvPolynomial σ k) : eval (s ∘ x) P = s (eval x (map (s.symm : k →+* k) P)) := by
  have e : (s : k →+* k).comp (s.symm : k →+* k) = RingHom.id k := RingHom.ext s.apply_symm_apply
  refine Eq.trans ?_ (eval₂_comp (s : k →+* k) x _).symm
  rw [eval₂_map, e]
  rfl

theorem w065886.w731930 {S T : Set (σ → k)} {x : σ → k} (h : x ∈ w065886 S) (s : k ≃+* k) (m : ∀ w ∈ S, s ∘ w ∈ T) : s ∘ x ∈ w065886 T := fun P z => by
  rw [w653539, h _ fun w o => s.injective ((w653539 s w P).symm.trans ((z _ (m w o)).trans (map_zero s).symm)), map_zero]

theorem v439092 [Fintype τ] [Infinite k] {G : Type} {y : G → τ → k} {S : Set G} {x : τ → k}
    (h : ∀ e (p : (Fin e → τ) → k), (∀ a ∈ S, (p ⬝ᵥ fun w => ∏ s, y a (w s)) = 0) → (p ⬝ᵥ fun w => ∏ s, x (w s)) = 0) :
    x ∈ w065886 {w | ∃ a ∈ S, ∃ c : k, c ≠ 0 ∧ w = c • y a} := fun P z => by
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  obtain ⟨p, hp⟩ := v489398 (homogeneousComponent_isHomogeneous n P)
  exact (hp x).trans (h n p fun a m => (hp _).symm.trans (v804236 (fun c c0 => z _ ⟨a, m, c, c0, rfl⟩) n))

theorem elim [Fintype τ] [IsAlgClosed k] {A : Type} {u : A → σ → k} {v : A → τ → k} (v0 : ∀ a, v a ≠ 0) {x : σ → k} (h : x ∈ w065886 (range u)) :
    ∃ η ≠ 0, Sum.elim x η ∈ w065886 (range fun p : A × kˣ => Sum.elim (u p.1) (p.2.1 • v p.1)) := by
  classical
  by_contra no
  let J : Ideal (MvPolynomial τ (MvPolynomial σ k)) := ⨅ p : A × kˣ, RingHom.ker ((eval (p.2.1 • v p.1)).comp (map (eval (u p.1))))
  have w359042 : ∀ F, F ∈ J ↔ ∀ p : A × kˣ, eval (p.2.1 • v p.1) (map (eval (u p.1)) F) = 0 := fun F => Ideal.mem_iInf
  have w321856 : ∀ (P : MvPolynomial (σ ⊕ τ) k) (a : σ → k) (b : τ → k), eval b (map (eval a) (eval₂Hom (C.comp C) (Sum.elim (fun i => C (X i)) X) P)) = eval (Sum.elim a b) P :=
    fun P a b => DFunLike.congr_fun (ringHom_ext (f := ((eval b).comp (map (eval a))).comp (eval₂Hom (C.comp C) (Sum.elim (fun i => C (X i)) X))) (g := eval (Sum.elim a b))
      (fun c => by simp) fun i => by cases i <;> simp) P
  have r : Ideal.span (range (X : τ → MvPolynomial τ k)) ≤ (J.map (map (eval x))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), Ideal.span_le]
    rintro _ ⟨j, rfl⟩ η m
    by_contra n
    refine no ⟨η, fun o => n (by rw [aeval_X, o]; rfl), fun P z => (w321856 P x η).symm.trans (m _ (Ideal.mem_map_of_mem _ ((w359042 _).2 fun p => ?_)))⟩
    exact (w321856 P _ _).trans (z _ ⟨p, rfl⟩)
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg r (Submodule.fg_span (finite_range _))
  rw [Ideal.span, Submodule.span_pow] at he
  have hc : ∀ (φ : MvPolynomial σ k →+* k) F, map φ (homogeneousComponent e F) = homogeneousComponent (σ := τ) e (map φ F) := fun φ F => MvPolynomial.ext _ _ fun d => by
    rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map, apply_ite φ, map_zero]
  obtain ⟨ρ, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker (eval x)) (N := J.restrictScalars (MvPolynomial σ k))
    (N' := homogeneousSubmodule τ (MvPolynomial σ k) e) (by rw [w217862, ← Submodule.span_pow]; exact (Submodule.fg_span (finite_range _)).pow e) le_rfl fun H m => by
      have m' : IsHomogeneous H e := m
      obtain ⟨F, f1, f2⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective (eval x) fun c => ⟨C c, eval_C c⟩)).1
        (he (Submodule.span_subset_span k _ _ ((w217862 k e).le (m'.map (eval x)))))
      refine Submodule.mem_sup.2 ⟨homogeneousComponent e F, (w359042 _).2 fun p => ?_, homogeneousComponent e (H - F), ?_, ?_⟩
      · rw [hc]
        exact v804236 (fun c c0 => by
          rw [smul_smul]
          exact (w359042 F).1 f1 (p.1, Units.mk0 c c0 * p.2)) e
      · rw [homogeneousComponent_apply]
        refine sum_mem fun d o => ?_
        rw [← mul_one ((H - F).coeff d), ← smul_eq_mul, ← smul_monomial]
        refine Submodule.smul_mem_smul ?_ (isHomogeneous_monomial _ (Finset.mem_filter.1 o).2)
        rw [RingHom.mem_ker, ← coeff_map, map_sub, f2, sub_self]
        rfl
      · rw [← map_add, add_sub_cancel, homogeneousComponent_of_mem m, if_pos rfl]
  rw [RingHom.mem_ker, map_sub, map_one, h ρ, zero_sub, neg_eq_zero] at r1
  · exact one_ne_zero r1
  rintro _ ⟨a, rfl⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (v0 a)
  have t := (w359042 _).1 (r2 (Submodule.smul_mem_pointwise_smul (X j ^ e) ρ _ (isHomogeneous_X_pow j e))) (a, 1)
  rw [smul_eq_C_mul, map_mul, map_mul, map_C, eval_C, map_pow, map_pow, map_X, eval_X, Units.val_one, one_smul] at t
  exact (mul_eq_zero.1 t).resolve_right (pow_ne_zero _ hj)

theorem v477196 {u w : τ → k} (u0 : u ≠ 0) (w579066 : w ≠ 0) (h : ∀ i j, u i * w j = u j * w i) : ∃ c : k, c ≠ 0 ∧ u = c • w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w579066
  have e : u = (u j / w j) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, h]
  exact ⟨_, fun o => u0 (by rw [e, o, zero_smul]), e⟩

variable {G τ' : Type} {y : G → σ → k} {z : G → τ → k} {z' : G → τ' → k} {S : Set G} {b : G}
def w915899 (y : G → σ → k) (z : G → τ → k) : Set (σ ⊕ τ → k) := {w | ∃ (a : G) (c c' : k), c ≠ 0 ∧ c' ≠ 0 ∧ w = Sum.elim (c • y a) (c' • z a)}
def w265480 (y : G → σ → k) (z : G → τ → k) : Prop := ∀ (b : G) (c : k) η, c ≠ 0 → η ≠ 0 → Sum.elim (c • y b) η ∈ w065886 (w915899 y z) → ∃ c' : k, η = c' • z b

theorem w087714 (s : k ≃+* k) (c : k) (x : σ → k) : s.symm ∘ (c • s ∘ x) = s.symm c • x := funext fun i => by simp

theorem w265480.w731930 (h : w265480 y z) (s : k ≃+* k) : w265480 (fun a => s ∘ y a) fun a => s ∘ z a := fun b c η c0 w512593 m => by
  dsimp only at m
  have t := w065886.w731930 (T := w915899 y z) m s.symm (by
    rintro _ ⟨a, d, d', d0, w761428, rfl⟩
    exact ⟨a, _, _, (map_ne_zero s.symm).2 d0, (map_ne_zero s.symm).2 w761428, by rw [Sum.comp_elim, w087714, w087714]⟩)
  rw [Sum.comp_elim, w087714] at t
  obtain ⟨c', e⟩ := h b _ _ ((map_ne_zero s.symm).2 c0) (fun o => w512593 (funext fun i => (map_eq_zero s.symm).1 (congrFun o i))) t
  exact ⟨s c', funext fun i => (s.symm_apply_eq.1 (congrFun e i)).trans (map_mul s _ _)⟩

theorem w265480.v481252 (h : w265480 y z) (ρ : G → G) {y' : G → σ → k} (e : ∀ a, ∃ c : k, c ≠ 0 ∧ y (ρ a) = c • y' a) : w265480 y' fun a => z (ρ a) := fun b c η c0 w512593 m => by
  have q : ∀ a (c : k), c ≠ 0 → ∃ d : k, d ≠ 0 ∧ c • y' a = d • y (ρ a) := fun a c c0 => (e a).elim fun d o =>
    ⟨c / d, div_ne_zero c0 o.1, by rw [o.2, smul_smul, div_mul_cancel₀ _ o.1]⟩
  obtain ⟨d, d0, r⟩ := q b c c0
  rw [r] at m
  refine h (ρ b) d η d0 w512593 (w065886.w373349 m id ?_)
  rintro _ ⟨a, f, f', w085608, w176980, rfl⟩
  obtain ⟨d, d0, r⟩ := q a f w085608
  exact ⟨ρ a, d, f', d0, w176980, by rw [r]; rfl⟩

theorem v233583 [Fintype τ] [Fintype τ'] [IsAlgClosed k] (g : w265480 y z) (g' : w265480 y z') (z0 : ∀ a, z a ≠ 0) (w884653 : ∀ a, z' a ≠ 0)
    (h : y b ∈ w065886 {w | ∃ a ∈ S, ∃ c : k, c ≠ 0 ∧ w = c • y a}) :
    (∀ e (p : (Fin e → τ) → k), (∀ a ∈ S, (p ⬝ᵥ fun w => ∏ s, z a (w s)) = 0) → (p ⬝ᵥ fun w => ∏ s, z b (w s)) = 0) ∧
      ∀ e (p : (Fin e → τ × τ') → k), (∀ a ∈ S, (p ⬝ᵥ fun w => ∏ s, z a (w s).1 * z' a (w s).2) = 0) → (p ⬝ᵥ fun w => ∏ s, z b (w s).1 * z' b (w s).2) = 0 := by
  obtain ⟨η, w512593, m⟩ := elim (u := fun p : S × kˣ => p.2.1 • y p.1) (v := fun p => z p.1) (fun p => z0 _) (x := y b) (w065886.w373349 h id (by
    rintro _ ⟨a, o, c, c0, rfl⟩
    exact ⟨(⟨a, o⟩, Units.mk0 c c0), rfl⟩))
  obtain ⟨η', w944821, m'⟩ := elim (v := fun p : (S × kˣ) × kˣ => z' p.1.1) (fun p => w884653 _) m
  obtain ⟨c, rfl⟩ := g b 1 η one_ne_zero w512593 (by
    rw [one_smul]
    exact w065886.w373349 m id (by rintro _ ⟨p, rfl⟩; exact ⟨p.1.1, _, _, p.1.2.ne_zero, p.2.ne_zero, rfl⟩))
  obtain ⟨c', rfl⟩ := g' b 1 η' one_ne_zero w944821 (by
    have t := w065886.w373349 (T := w915899 y z') m' (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p.1.1.1, _, _, p.1.1.2.ne_zero, p.2.ne_zero, Sum.comp_elim _ _ _⟩)
    rw [Sum.comp_elim] at t
    rw [one_smul]
    exact t)
  have c0 : c ≠ 0 := left_ne_zero_of_smul w512593
  have w090228 : c' ≠ 0 := left_ne_zero_of_smul w944821
  refine ⟨fun e p o => ?_, fun e p o => ?_⟩
  · obtain ⟨P, hP⟩ := w455305 (σ := σ ⊕ τ) p fun i => X (.inr i)
    simp only [eval_X] at hP
    refine (mul_eq_zero.1 ((w277842 p c (z b)).symm.trans ((hP (Sum.elim (y b) (c • z b))).symm.trans (m P ?_)))).resolve_left (pow_ne_zero _ c0)
    rintro _ ⟨q, rfl⟩
    exact (hP _).trans ((w277842 p q.2.1 (z q.1.1)).trans (mul_eq_zero_of_right _ (o _ q.1.1.2)))
  · obtain ⟨P, hP⟩ := w455305 (σ := (σ ⊕ τ) ⊕ τ') p fun i => X (.inl (.inr i.1)) * X (.inr i.2)
    have t : ∀ (x : σ → k) (d d' : k) a, eval (Sum.elim (Sum.elim x (d • z a)) (d' • z' a)) P = (d * d') ^ e * p ⬝ᵥ fun w => ∏ s, z a (w s).1 * z' a (w s).2 := fun x d d' a => by
      rw [hP, ← w277842 p (d * d') fun i => z a i.1 * z' a i.2]
      simp only [map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm d _ d']
    refine (mul_eq_zero.1 ((t _ c c' b).symm.trans (m' P ?_))).resolve_left (pow_ne_zero _ (mul_ne_zero c0 w090228))
    rintro _ ⟨q, rfl⟩
    exact (t _ _ _ _).trans (mul_eq_zero_of_right _ (o _ q.1.1.1.2))

theorem v957874 [Fintype τ] {u w : G → τ → k} (h : ∀ p : (Fin 1 → τ × τ) → k, (∀ a ∈ S, (p ⬝ᵥ fun v => ∏ s, u a (v s).1 * w a (v s).2) = 0) →
    (p ⬝ᵥ fun v => ∏ s, u b (v s).1 * w b (v s).2) = 0) (o : ∀ a ∈ S, ∃ c : k, c ≠ 0 ∧ u a = c • w a) (i j : τ) : u b i * w b j = u b j * w b i := by
  classical
  have t := h (Pi.single (fun _ => (i, j)) 1 - Pi.single (fun _ => (j, i)) 1)
  simp only [sub_dotProduct, single_one_dotProduct, Fin.prod_univ_one, sub_eq_zero] at t
  refine t fun a m => ?_
  obtain ⟨c, -, e⟩ := o a m
  rw [e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

end w249175.P.w039315
