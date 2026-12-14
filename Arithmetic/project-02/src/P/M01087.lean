module
public import P.M53349
public import P.M04989
public import P.M40460
public import P.M93038
public import P.M88644

@[expose] public section

noncomputable section
namespace w387988.w430892.w056450
open NumberField Height Module MvPolynomial

private theorem w129167 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have w728137 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact w728137.trans (Nat.mul_le_mul_right D this)

private def w814033 {r : ℕ} : Option (Fin (r + 1) ⊕ Fin (r + 1)) → Fin (r + 1) ⊕ Option (Fin (r + 1))
  | none => Sum.inr none
  | some (Sum.inl i) => Sum.inl i
  | some (Sum.inr j) => Sum.inr (some j)

private def w399515 {r : ℕ} (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) :
    MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename w814033 (ql l)) q

private theorem w804649 {σ τ L : Type} [CommRing L] (b : τ → L) (P : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval (Sum.elim X fun o => C (b o)) P =
      map (aeval b : MvPolynomial τ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ σ τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquiv_C_inl, MvPolynomial.algebraMap_apply]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p o hp => rcases o with i | j <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

private theorem w571343 {k L : Type} [Field k] [CommRing L] [Algebra k L] {θ : k} {r : ℕ}
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    w767410 (w607049.w809924 θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y =
      aeval (Sum.elim X fun o : Option (Fin (r + 1)) => C (o.elim (algebraMap k L θ) y)) (w399515 q ql) := by
  set H : Fin (r + 1) ⊕ Option (Fin (r + 1)) → MvPolynomial (Fin (r + 1)) L :=
    Sum.elim X fun o => C (o.elim (algebraMap k L θ) y)
  have h1 : ∀ p : MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ,
      aeval (Sum.elim X fun l' => C (y l'))
          (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) p :
            MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) = aeval (H ∘ w814033) p := by
    intro p
    have := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := ℤ)
      (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) =>
        (o.elim (C θ) X : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k))
      ((aeval (Sum.elim X fun l' => C (y l')) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    rw [this]
    refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) p) (funext fun o => ?_)
    rcases o with _ | i | j <;> simp [H, w814033, MvPolynomial.algebraMap_apply]
  have h2 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => (o.elim (C θ) X : MvPolynomial (Fin (r + 1)) k))
    ((aeval fun l => aeval (Sum.elim X fun l' => C (y l'))
      (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
      MvPolynomial (Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
  have h3 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename w814033 (ql l))
    (aeval H : MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2 h3
  simp only [w767410, w607049.w809924, w399515]
  rw [h2, h3]
  refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) q) (funext fun o => ?_)
  rcases o with _ | l
  · simp [H, MvPolynomial.algebraMap_apply]
  · simp only [Option.elim_some, aeval_X, aeval_rename]
    exact h1 (ql l)

private theorem w814784 {τ : Type} {a b : ℕ} {p : MvPolynomial τ ℤ} (h : a ≤ b)
    (hp : w439130.V.w618655.v992012 a p) : w439130.V.w618655.v992012 b p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w369583 (g : ℕ) : g * max g 1 = g ^ 2 := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · simp
  · rw [max_eq_left h, sq]

private theorem w241246 {g r : ℕ} {q : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ} (hq : w439130.V.w618655.v992012 g q)
    (w329053 : ∀ l, w439130.V.w618655.v992012 g (ql l)) : w439130.V.w618655.v992012 (g ^ 2 + g) (w399515 q ql) := by
  have hf : ∀ o : Option (Fin (r + 1)), w439130.V.w618655.v992012 (max g 1)
      (o.elim (X (Sum.inr none)) fun l => rename w814033 (ql l)) := by
    rintro (_ | l)
    · exact w814784 (le_max_right g 1) ((w439130.V.w618655.w951798 (Fin (r + 1) ⊕ Option (Fin (r + 1)))
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) 0 0 0 0).2.2.1 _)
    · obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w439130.V.w618655.w951798 _
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) g g (ql l) (ql l)
      exact w814784 (le_max_left g 1) (w994600 (w329053 l) w814033)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w372025, -⟩ := w439130.V.w618655.w951798 _ _ g (max g 1) q q
  have := w372025 hq _ hf
  rwa [w369583, add_comm] at this

theorem w741087 {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {σ : MvPolynomial (Fin (r + 1)) k}
    {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hσ : v686540 g θ σ)
    (w451795 : ∀ l, ∃ q, w439130.V.w618655.v992012 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [Algebra k L] (y : Fin (r + 1) → L) : (w767410 σ law y).totalDegree ≤ g ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql w046739 w329053 using w451795
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (w329053 l).symm
  rw [w571343]
  refine (w129167 (D := 1) _ (fun o => ?_) _).trans ?_
  · rcases o with i | o <;> simp [totalDegree_X]
  · rw [mul_one, w399515]
    refine (w129167 (D := max g 1) _ (fun o => ?_) _).trans ?_
    · rcases o with _ | l
      · simp [totalDegree_X]
      · exact (totalDegree_rename_le _ _).trans ((w046739 l).1.trans (le_max_left _ _))
    · rw [← w369583]
      exact Nat.mul_le_mul_right _ hq.1

theorem w946067 {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ}
    {σ : MvPolynomial (Fin (r + 1)) k} {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (w611074 : w439130.V.w618655.v992012 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : v686540 g θ σ)
    (w451795 : ∀ l, ∃ q, w439130.V.w618655.v992012 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [NumberField L] [Algebra k L] (y : Fin (r + 1) → L) (b : Fin (r + 1)) (hb : y b = 1)
    {β : Type} [Finite β] (m : β → Fin (r + 1) →₀ ℕ) :
    logHeight (fun e => (w767410 σ law y).coeff (m e)) ≤
      (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
  have := Fintype.ofFinite β
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql w046739 w329053 using w451795
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (w329053 l).symm
  set t := algebraMap k L θ
  set w : Option (Fin (r + 1)) → L := fun o => o.elim t y
  set Q : (Fin (r + 1) →₀ ℕ) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun a => (sumAlgEquiv ℤ (Fin (r + 1)) (Option (Fin (r + 1))) (w399515 q ql)).coeff a
  obtain ⟨-, w579418, -, -, -, -, -, -, -, -, -, -, -, -, hsplit, -⟩ := w439130.V.w618655.w951798 (Fin (r + 1))
    (Option (Fin (r + 1))) (g ^ 2 + g) 0 0 0
  set E := (Fintype.equivFinOfCardEq (Fintype.card_option (α := β))).symm
  have hQb : ∀ j, w439130.V.w618655.v992012 (g ^ 2 + g) ((E j).elim 0 fun e => Q (m e)) := by
    intro j
    rcases E j with _ | e
    · exact w579418
    · exact hsplit _ (w241246 hq w046739) _
  have hy0 : y ≠ 0 := fun h => by simp [h] at hb
  have hmul : logHeight (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) ≤ logHeight₁ t + logHeight y := by
    rw [logHeight₁_eq_logHeight, ← logHeight_fun_mul_eq (by simp) hy0]
    have : (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) =
        (fun a : Fin 2 × Fin (r + 1) => ![t, 1] a.1 * y a.2) ∘
          fun o => o.elim ((1 : Fin 2), b) fun o' => o'.elim ((0 : Fin 2), b) fun j => ((1 : Fin 2), j) := by
      funext o
      rcases o with _ | _ | j <;> simp [w, hb]
    rw [this]
    exact logHeight_comp_le _ _
  have w038255 : logHeight₁ t ≤ finrank ℚ L * g :=
    w607049.w618655.w274435 hμ w611074 hθ L
  have w107972 := w607049.w782690.w240140 (S := g ^ 2 + g)
    (fun j => (E j).elim 0 fun e => Q (m e)) hQb w
  calc logHeight (fun e => (w767410 (w607049.w809924 θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y).coeff (m e))
      = logHeight (fun e => aeval w (Q (m e))) := by
        congr 1
        funext e
        rw [w571343, w804649, coeff_map]
        rfl
    _ ≤ logHeight (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e))) :=
        logHeight_comp_le (some : β → Option β) (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))
    _ = logHeight (fun j => aeval w ((E j).elim 0 fun e => Q (m e))) :=
        (logHeight_comp_equiv E (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))).symm
    _ ≤ _ := w107972
    _ ≤ (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
        have hS : (0 : ℝ) ≤ (g : ℝ) ^ 2 + g := by positivity
        have hd : (0 : ℝ) ≤ finrank ℚ L := by positivity
        have w463900 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        have e1 := mul_le_mul_of_nonneg_left (hmul.trans (add_le_add w038255 (le_refl (logHeight y)))) hS
        have e2 := mul_le_mul_of_nonneg_left w463900 (mul_nonneg hS hd)
        push_cast
        nlinarith [e1, e2]

end w387988.w430892.w056450
