import P.M13960

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w308390
open MvPolynomial Finset w060607 Filter Topology
open w810138.w250134 (w047994 w260135 w645496)
open w810138.F (w340002 w071643 w410957)
theorem w023634 {σ A : Type} [CommRing A] [Algebra ℤ A] (w : σ → A) (z : A) (Q : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim z w) Q = (optionEquivLeft ℤ σ Q).eval₂ (aeval w : MvPolynomial σ ℤ →ₐ[ℤ] A) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C, aeval_C]; exact (aeval_C _ _).symm
  | add p q a b => rw [map_add, map_add, Polynomial.eval₂_add, a, b]
  | mul_X p i a => cases i <;> simp [a, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]
theorem hat {σ : Type} (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (MvPolynomial.map (algebraMap ℤ ℂ) P) = aeval x P := by
  rw [eval_map, aeval_def]
theorem shift {s : ℕ} {w : Fin s → ℂ} (h : AlgebraicIndependent ℚ w) (t : Fin s → ℤ) {ε : ℚ} (e : ε ≠ 0) :
    AlgebraicIndependent ℚ fun i => t i + ε * w i := by
  have := h.aeval_of_algebraicIndependent (f := fun i => C (t i : ℚ) + C ε * X i) (AlgebraicIndependent.of_aeval
    (x := fun i => (C ε⁻¹ * (X i - C (t i : ℚ)) : MvPolynomial (Fin s) ℚ)) (by
      convert algebraicIndependent_X (Fin s) ℚ using 2 with i
      rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ e, C_1, one_mul,
        add_sub_cancel]))
  simpa using this
theorem w305471 {s R : ℕ} {κ : Type} [Fintype κ] (n : Fintype.card κ ≤ R) (c : κ → MvPolynomial (Fin s) ℤ) (z : ∀ j, c j ≠ 0)
    (d : ∀ j, (c j).totalDegree ≤ R) (w : Fin s → ℂ) : ∃ (t : Fin s → ℤ) (ε : ℚ), ε ≠ 0 ∧ (∀ i, ‖t i + ε * w i‖ ≤ (R * R + 1 : ℕ)) ∧
      ∀ j, 2⁻¹ ≤ ‖aeval (fun i => t i + ε * w i) (c j)‖ := by
  obtain ⟨t, h⟩ := not_forall.1 (mt (eq_zero_of_eval_zero_at_prod_finset (∏ j, c j) (fun _ => Finset.Icc 0 ((R * R : ℕ) : ℤ)) fun i =>
    ((degreeOf_le_totalDegree _ i).trans ((totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul _ _ R fun j _ => d j).trans
      (Nat.mul_le_mul_right R n)))).trans_lt (by rw [Int.card_Icc]; omega)) (prod_ne_zero_iff.2 fun j _ => z j))
  obtain ⟨t1, t2⟩ := Classical.not_imp.1 h
  rw [map_prod] at t2
  have g : Tendsto (fun m : ℕ => fun i => (t i : ℂ) + 1 / (m + 1) * w i) atTop (𝓝 fun i => t i) := tendsto_pi_nhds.2 fun i => by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (w i)).const_add (t i : ℂ)
  obtain ⟨m, m1, w066881⟩ := ((eventually_all.2 fun i => (tendsto_pi_nhds.1 g i).norm.eventually_le_const (u := ((R * R + 1 : ℕ) : ℝ)) (by
    have := mem_Icc.1 (t1 i)
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast this.1)]
    exact_mod_cast Int.lt_add_one_iff.2 this.2)).and (eventually_all.2 fun j =>
      (((continuous_eval (MvPolynomial.map (algebraMap ℤ ℂ) (c j))).tendsto _).comp g).norm.eventually_const_le (u := (2⁻¹ : ℝ)) (by
    rw [hat, show aeval (fun i => (t i : ℂ)) (c j) = ((eval t (c j) : ℤ) : ℂ) from aeval_algebraMap_apply ℂ t (c j), Complex.norm_intCast]
    exact lt_of_lt_of_le (by norm_num) (show (1 : ℝ) ≤ _ by exact_mod_cast Int.one_le_abs (prod_ne_zero_iff.1 t2 j (mem_univ j)))))).exists
  refine ⟨t, 1 / (m + 1), by positivity, by simpa using m1, fun j => ?_⟩
  have := w066881 j
  rw [Function.comp_apply, hat] at this
  simpa using this
theorem w177868 {s : ℕ} {κ : Type} (I : Fin s → κ) (Q : κ → MvPolynomial (Option (Fin s)) ℤ) (z : ∀ j, Q j ≠ 0) {q p : Ideal (MvPolynomial κ ℂ)}
    [q.IsPrime] (l : q ≤ p) (m : ∀ j, MvPolynomial.map (algebraMap ℤ ℂ) (rename (fun o : Option (Fin s) => o.elim j I) (Q j)) ∈ q)
    (i : ∀ g, rename I g ∈ p → g = 0) :
    p ≤ q := fun f h => by_contra fun n => by
  let _ : Algebra (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ q) := ((Ideal.Quotient.mk q).comp (rename I).toRingHom).toAlgebra
  have e : ∀ g, algebraMap (MvPolynomial (Fin s) ℂ) (MvPolynomial κ ℂ ⧸ q) g = Ideal.Quotient.mk q (rename I g) := fun _ => rfl
  have a : ∀ f, IsAlgebraic (MvPolynomial (Fin s) ℂ) (Ideal.Quotient.mk q f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact (rename_C I c ▸ e (C c)) ▸ isAlgebraic_algebraMap _
    | add p q a b => rw [map_add]; exact a.add b
    | mul_X p j a =>
      rw [map_mul]
      refine a.mul ⟨(optionEquivLeft ℤ _ (Q j)).map (MvPolynomial.map (algebraMap ℤ ℂ)), (Polynomial.map_ne_zero_iff
        (map_injective _ (algebraMap ℤ ℂ).injective_int)).2 ((map_ne_zero_iff _ (optionEquivLeft ℤ _).injective).2 (z j)), ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Ideal.Quotient.eq_zero_iff_mem.2 (m j)]
      refine ((congrArg (Polynomial.eval₂ · _ _) (ringHom_ext' (Subsingleton.elim _ _) fun b => by simp [e])).trans
        (w023634 (fun b => Ideal.Quotient.mk q (X (I b))) _ _).symm).trans (RingHom.congr_fun (f := (aeval _ : _ →ₐ[ℤ] _).toRingHom)
          (g := (Ideal.Quotient.mk q).comp ((MvPolynomial.map _).comp (rename _).toRingHom)) (ringHom_ext' (Subsingleton.elim _ _) fun o => ?_) _)
      cases o <;> simp
  refine Ideal.under_ne_bot_of_algebraic_mem (I := p.map (Ideal.Quotient.mk q)) (mt Ideal.Quotient.eq_zero_iff_mem.1 n)
    (Ideal.mem_map_of_mem _ h) (a f) (eq_bot_iff.2 fun g t => i g ?_)
  rwa [Ideal.mem_comap, e, Ideal.mem_quotient_iff_mem l] at t
theorem v481252 (a2 : w410957) {s : ℕ} {w : Fin s → ℂ} (h : AlgebraicIndependent ℚ w) (t : Fin s → ℤ) {ε : ℚ} (e : ε ≠ 0) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ w340002, τ a = a) ∧ ∀ i, τ (w i) = t i + ε * w i :=
  (a2 w340002 ((Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m).to_subtype).1 s _ _ h.algebraicClosure
    (shift h t e).algebraicClosure
theorem w375114 (a2 : w410957) (p1 : w047994) (p2 : w260135) : w675701 := fun s κ _ η I R w641148 n pre => by
  choose Q w087246 w105579 w358612 using pre.2
  have w765248 : 65536 ≤ R := w641148
  have w980156 : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective I pre.1.injective.of_comp).trans n)
  have w685942 : ∀ j i, ((optionEquivLeft ℤ _ (Q j)).coeff i).totalDegree ≤ R := fun j i =>
    (totalDegree_coeff_optionEquivLeft_le ℤ _ _ i).trans (p1 _ _ _ _ (w087246 j)).1
  obtain ⟨t, ε, e, w747348, w583709⟩ := w305471 n (fun j => (optionEquivLeft ℤ _ (Q j)).leadingCoeff) (fun j => mt Polynomial.leadingCoeff_eq_zero.1
    ((map_ne_zero_iff _ (optionEquivLeft ℤ _).injective).2 fun z => w358612 j (by rw [z, map_zero, map_zero]))) (fun j => w685942 j _) (η ∘ I)
  obtain ⟨τ, t1, t2⟩ := v481252 a2 pre.1 t e
  refine ⟨τ, t1, fun j => ?_⟩
  have z := congrArg τ.toRingHom.toIntAlgHom (w105579 j)
  rw [comp_aeval_apply, map_zero, show (fun o : Option (Fin s) => τ.toRingHom.toIntAlgHom (o.elim (η j) (η ∘ I))) =
    fun o => o.elim (τ (η j)) fun i => t i + ε * (η ∘ I) i from funext fun o => by cases o; exacts [rfl, t2 _], w023634,
    Polynomial.eval₂_eq_sum_range] at z
  have := v485831 (v := NormedField.toAbsoluteValue ℂ) one_le_two (fun p q => (norm_add_le p q).trans (by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))) (R := R) ((natDegree_optionEquivLeft ℤ _).trans_le
      ((degreeOf_le_totalDegree _ _).trans (p1 _ _ _ _ (w087246 j)).1)) z fun i => p2 _ _ R (2 ^ R) (w685942 j i) (fun μ => by
        rw [optionEquivLeft_coeff_coeff]; exact (p1 _ _ _ _ (w087246 j)).2 _) _ _ (by exact_mod_cast Nat.le_add_left 1 _) w747348
  rw [map_mul, Fintype.card_fin] at this
  have k := (mul_le_mul_of_nonneg_right (w583709 j) (norm_nonneg (τ (η j)))).trans this
  have u : ∀ {a}, a ≤ w857491 R → a ≤ w857491 (w857491 R) := fun h => h.trans (w962675 _)
  have : 2 ^ (R + 1) * (R + 1) ^ s * (2 ^ R * (R * R + 1) ^ R) ≤ A 1 R := (v904578 (v904578 (u (v049081 (by omega) (by omega)))
    (u (v049081 (by omega) (by omega)))) (v904578 (u (v049081 (by omega) (by omega))) (v049081 (by nlinarith [v032406 R])
      ((w962675 R).trans (by omega))))).trans (w461592 (k := 4) w641148)
  refine le_trans ?_ (Nat.cast_le.2 this)
  push_cast at k ⊢
  rw [pow_succ]
  linarith
theorem w133967 (w001567 : w399838.K.w660895) (f1 : w810138.F.w047994) (a2 : w410957) (p1 : w047994) (w042049 : w645496) : w627434 := fun s κ _ η I R w641148 n pre => by
  choose Q w087246 w105579 w358612 using pre.2
  have w765248 : 65536 ≤ R := w641148
  have l1 : A 1 R ≤ A 2 R := (lt_ack_right 6 _).le
  have w702372 : R ≤ A 2 R := (w461592 (k := 0) w641148).trans l1
  have pr := (f1 κ w340002 η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  let G : MvPolynomial (Option (Fin s)) ℤ → κ → MvPolynomial κ ℂ := fun P j =>
    MvPolynomial.map (algebraMap ℤ ℂ) (rename (fun o : Option (Fin s) => o.elim j I) P)
  have w659517 : ∀ P j (x : κ → ℂ), eval x (G P j) = aeval (fun o : Option (Fin s) => o.elim (x j) (x ∘ I)) P := fun P j x =>
    (hat x _).trans ((aeval_rename _ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> rfl)))
  have cG : ∀ P j, G P j = MvPolynomial.map (algebraMap ℤ ℂ) (rename (fun o : Option (Fin s) => o.elim j I) P) := fun _ _ => rfl
  have V : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ w340002, τ a = a) → ∀ P ∈ w071643 w340002 η, eval (τ ∘ η) P = 0 := fun τ h =>
    (Ideal.span_le (I := RingHom.ker (eval (τ ∘ η)))).2 fun P m => show eval (τ ∘ η) P = 0 by
      simpa [eval_eq', h _ (m.1 _)] using congrArg τ m.2
  have := (w001567 Unit κ (A 2 R) (fun x => ∀ j, eval x.2 (G (Q j) j) = 0 ∧ eval x.2 (G (pderiv none (Q j)) j) ≠ 0) () (w765248.trans w702372)
    (Nat.zero_le _) (n.trans w702372) fun _ x _ y h a j => ?_).2 (w071643 w340002 η) (.inr ⟨⟨pr, fun f m => ?_⟩, fun q m l => ?_⟩)
  · exact this.2 fun j => j.elim
  · have k : ∀ P, w117227 (R + R) P → (eval x.2 (G P j) = 0 ↔ eval y.2 (G P j) = 0) := fun P b => by
      have c := p1 _ _ _ _ (b.w876644 fun o => (.inr (o.elim j I, ()) : v405338.ι ℂ (Unit × (κ → ℂ))))
      have w : w857491 (R + R) ≤ A 2 R := (w369498 (show R + R ≤ w857491 R by nlinarith [v032406 R])).trans ((w461592 (k := 2) w641148).trans l1)
      have := h (MvPolynomial.map (algebraMap ℤ ℂ) _) 0 (w172116 ⟨(Finset.sup_mono (support_map_subset _ _)).trans (c.1.trans (w962675 _)),
        fun μ => by
          rw [coeff_map, eq_intCast]
          exact w758391 (w511838 (R := 2 ^ (R + R)) (by exact_mod_cast c.2 μ) Nat.one_le_two_pow) (v049081 (by omega) (by omega))⟩ w)
        ⟨by simp, fun _ => w031921 (by omega)⟩
      simp only [w864701, ev, hat, aeval_rename, map_zero] at this
      rw [cG, hat, hat, aeval_rename, aeval_rename]
      exact this
    exact ⟨(k _ (w117227.up (w087246 j) (by omega) (by omega))).1 (a j).1, mt (k _ (w117227.w107538 w042049 (w087246 j) none)).2 (a j).2⟩
  · refine (pr.mem_or_mem (y := ∏ j, G (pderiv none (Q j)) j) (pr.isRadical ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le
      fun x u => ?_))).resolve_right fun u => ?_
    · rw [map_mul, map_prod, mul_eq_zero, or_iff_not_imp_right]
      exact fun z => m x fun j => ⟨u _ (Ideal.subset_span ⟨fun μ => by rw [cG, coeff_map, eq_intCast]; exact intCast_mem w340002 _,
        (w659517 _ _ _).trans (w105579 j)⟩), prod_ne_zero_iff.1 z j (mem_univ j)⟩
    · have := V (.refl ℂ) (fun _ _ => rfl) _ u
      rw [map_prod] at this
      exact prod_ne_zero_iff.2 (fun j _ => (w659517 _ j η).trans_ne (w358612 j)) this
  · have := m.1
    refine w177868 I Q (fun j z => w358612 j (by rw [z, map_zero, map_zero])) l (fun j => m.2 fun x u => (u j).1) fun g u =>
      funext_set (fun i => Set.range fun t : ℤ => (t : ℂ) + (1 : ℚ) * (η ∘ I) i) (fun i => Set.infinite_range_of_injective
        fun a b e => Int.cast_injective (add_right_cancel e)) fun x b => ?_
    choose t ht using fun i => b i trivial
    obtain ⟨τ, t1, t2⟩ := v481252 a2 pre.1 t one_ne_zero
    have := V τ t1 _ u
    rwa [eval_rename, show (τ ∘ η) ∘ I = x from funext fun i => (t2 i).trans (ht i), ← map_zero (eval x)] at this
end w399838.Z.w308390
