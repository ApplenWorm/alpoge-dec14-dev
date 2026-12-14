module
public import P.M38560

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private def w210956 : w935068 g M ⊕ w935068 g M → Fin 2 :=
  Sum.elim (fun _ => 0) fun _ => 1

private def w508611 (a c : ℕ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ :=
  weightedHomogeneousComponent (w906431 g M) a
    (weightedHomogeneousComponent (w101779 g M) c P)

private def w125291 (y : w935068 g M ⊕ w935068 g M → ℂ) :
    MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval fun i => C (y i) * X (w210956 i)

private lemma w879355 (y : w935068 g M ⊕ w935068 g M → ℂ)
    (v : Fin 2 → ℂ) (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    eval v (w125291 y P) = eval (fun i => y i * v (w210956 i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w125291]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [w125291] at hp ⊢; exact Or.inl hp

private lemma w159206 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (v : Fin 2 → ℂ) :
    w011706 M τ z (v 0) (v 1) = fun i => w200916 M τ z i * v (w210956 i) := by
  funext i
  cases i <;> simp [w011706, w200916, w210956, w453003, mul_comm]

private lemma w657594 (y : w935068 g M ⊕ w935068 g M → ℂ)
    (n : w935068 g M ⊕ w935068 g M →₀ ℕ) :
    w125291 y (monomial n 1) =
      monomial (n.mapDomain w210956) (eval y (monomial n 1)) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [w125291]
  | add n₁ n₂ h₁ h₂ =>
    have e : (monomial (n₁ + n₂) (1 : ℂ) : MvPolynomial _ ℂ) = monomial n₁ 1 * monomial n₂ 1 := by
      rw [monomial_mul_monomial, one_mul]
    rw [e, map_mul, h₁, h₂, monomial_mul_monomial, Finsupp.mapDomain_add, map_mul (eval y)]
  | single i k =>
    rw [← X_pow_eq_monomial, map_pow, map_pow, eval_X]
    simp only [w125291, aeval_X]
    rw [mul_pow, ← C_pow, X_pow_eq_monomial, C_mul_monomial, mul_one, Finsupp.mapDomain_single]

private lemma w676092 (n : w935068 g M ⊕ w935068 g M →₀ ℕ) :
    n.mapDomain w210956 0 = Finsupp.weight (w906431 g M) n ∧
      n.mapDomain w210956 1 = Finsupp.weight (w101779 g M) n := by
  simp only [Finsupp.mapDomain, Finsupp.weight_apply, Finsupp.sum_apply]
  constructor <;> refine Finsupp.sum_congr fun i _ => ?_ <;>
    cases i <;> simp [w210956, w906431, w101779]

private lemma w835815
    (w : w935068 g M ⊕ w935068 g M → ℕ) (k : ℕ) (n : w935068 g M ⊕ w935068 g M →₀ ℕ) (r : ℂ) :
    weightedHomogeneousComponent w k (monomial n r) =
      if Finsupp.weight w n = k then monomial n r else 0 := by
  classical
  ext d
  rw [coeff_weightedHomogeneousComponent]
  by_cases hn : n = d
  · subst hn; split_ifs <;> simp
  · split_ifs <;> simp [coeff_monomial, hn]

private lemma w216511 (y : w935068 g M ⊕ w935068 g M → ℂ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (m : Fin 2 →₀ ℕ) :
    (w125291 y P).coeff m = eval y (w508611 (m 0) (m 1) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n r =>
    have e : (monomial n r : MvPolynomial _ ℂ) = C r * monomial n 1 := by
      rw [C_mul_monomial, mul_one]
    have hm : n.mapDomain w210956 = m ↔
        Finsupp.weight (w906431 g M) n = m 0 ∧
          Finsupp.weight (w101779 g M) n = m 1 := by
      obtain ⟨h0, h1⟩ := w676092 (g := g) (M := M) n
      rw [← h0, ← h1]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨a, b⟩
        ext j
        fin_cases j
        · exact a
        · exact b
    rw [w508611, w835815]
    conv_lhs => rw [e, map_mul, w657594, algHom_C, algebraMap_eq,
      coeff_C_mul, coeff_monomial]
    by_cases h2 : Finsupp.weight (w101779 g M) n = m 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), w835815]
      by_cases h1 : Finsupp.weight (w906431 g M) n = m 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
          ite_eq_left_of_eq_true _ _ (eq_true (hm.2 ⟨h1, h2⟩)), e, map_mul, eval_C]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => h1 (hm.1 h).1)]
        simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => h2 (hm.1 h).2)]
      simp
  | add p q hp hq => simp [hp, hq, w508611]

private lemma w549078 (a c : ℕ)
    (P : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) :
    w002600 (w508611 a c P) a c := by
  classical
  refine ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  intro n hn
  rw [w508611, coeff_weightedHomogeneousComponent] at hn
  split_ifs at hn with h
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _ hn
  · exact absurd rfl hn

private lemma w134571 (y : w935068 g M ⊕ w935068 g M → ℂ)
    (Q A : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ) (W κ : ℂ)
    (h : ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => y i * v (w210956 i)) Q * (v 0 ^ 2 * v 1 ^ (g + 1) * W) =
        κ * eval (fun i => y i * v (w210956 i)) A) (a c : ℕ) :
    eval y (w508611 a c Q) * W =
      κ * eval y (w508611 (a + 2) (c + (g + 1)) A) := by
  classical
  set e : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 (g + 1) with he
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 c with hm
  have hmono : (monomial e W : MvPolynomial (Fin 2) ℂ) = C W * X 0 ^ 2 * X 1 ^ (g + 1) := by
    simp [he, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial]
  have w724196 : monomial e W * w125291 y Q = C κ * w125291 y A := by
    refine funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun v w573381 => ?_
    have h0 : v 0 ≠ 0 := w573381 0 (Set.mem_univ _)
    have h1 : v 1 ≠ 0 := w573381 1 (Set.mem_univ _)
    rw [hmono]
    simp only [map_mul, w879355, map_pow, eval_C, eval_X]
    rw [← h v h0 h1]
    ring
  have hc := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (e + m)) w724196
  simp only [coeff_monomial_mul, coeff_C_mul, w216511] at hc
  have e0 : (e + m) 0 = a + 2 := by simp [he, hm]; omega
  have e1 : (e + m) 1 = c + (g + 1) := by simp [he, hm]; omega
  have m0 : m 0 = a := by simp [hm]
  have m1 : m 1 = c := by simp [hm]
  rw [e0, e1, m0, m1] at hc
  rw [mul_comm]
  exact hc

private lemma w853772 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (z : Fin g → ℂ) (s t : ℂ) :
    w011706 M τ z s t ∈ zeroLocus ℂ (w211493 g M) := by
  intro p hp
  exact (mem_vanishingIdeal_iff.mp hp) _ ⟨τ, hτ, z, s, t, rfl⟩

private lemma w351683 {d : ℕ} (𝒢 : w969611 (w935068 g M ⊕ w935068 g M) d)
    (R : MvPolynomial (Fin d) ℂ) (x : w935068 g M ⊕ w935068 g M → ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.v812463 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, w969611.v812463]

private lemma w457947 (hAn : w944295) (w449987 : w493425)
    (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (I : Option (Fin g) → w935068 g M) {z : Fin g → ℂ} (hz : w938599 M τ z I ≠ 0) :
    ∃ z₀, w938599 M τ z₀ I ≠ 0 ∧ w304546 M τ z₀ (I none) ≠ 0 := by
  have hcont : Continuous fun w => w938599 M τ w I := by
    unfold w938599
    refine Continuous.matrix_det (continuous_matrix fun s t => ?_)
    cases t with
    | none =>
      exact continuousOn_univ.mp (hAn g M τ hτ (I s)).continuousOn
    | some j =>
      exact (continuousOn_univ.mp (hAn g M τ hτ (I s)).fderiv.continuousOn).clm_apply
        continuous_const
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  have w000881 : (fun w => w304546 M τ w (I none)) =ᶠ[nhds z] 0 := by
    filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hz] with w hw
    exact hcon w hw
  have w579418 := (hAn g M τ hτ (I none)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z) w000881
  obtain ⟨w, hw⟩ := w449987 g M τ hM hτ (I none)
  exact hw (w579418 (Set.mem_univ w))

private lemma w715006 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    (eval (w011706 M τ z s t)).comp
        (MvPolynomial.map (algebraMap ℚ ℂ) :
          MvPolynomial (w935068 g M ⊕ w935068 g M) ℚ →+* _) =
      (aeval (Sum.elim (fun c => s * w667951 M τ c)
        (fun c => t * w304546 M τ z c))).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; cases i <;> simp [w011706, w453003]

private lemma w869459 (I : Option (Fin g) → w935068 g M)
    (q : Polynomial (MvPolynomial (w935068 g M ⊕ w935068 g M) ℚ))
    (hq : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂˣ), w137641 τ →
      q.eval₂ (aeval (Sum.elim (fun c => (s : ℂ) * w667951 M τ c)
          (fun c => (t : ℂ) * w304546 M τ z c))).toRingHom
        ((s : ℂ) ^ 2 * (t : ℂ) ^ (g + 1) * (w938599 M τ z I / (2 * Real.pi * Complex.I) ^ g)) =
          0)
    (x : w935068 g M ⊕ w935068 g M → ℂ) :
    ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
      (w377082 M I x) = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.map_map, Polynomial.eval_map]
  unfold w377082
  split_ifs with h
  · obtain ⟨hτ, hx⟩ := h.choose_spec
    by_cases hs : h.choose.2.2.1 = 0
    · simp [hs]
    by_cases ht : h.choose.2.2.2 = 0
    · simp [ht]
    refine mul_eq_zero_of_right _ ?_
    have key := hq h.choose.1 h.choose.2.1 (Units.mk0 _ hs) (Units.mk0 _ ht) hτ
    have w633072 := w715006 (M := M) h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
    rw [← hx] at w633072
    rw [w633072]
    simpa using key
  · simp

private lemma w640112 (I : Option (Fin g) → w935068 g M)
    (hS : ∀ (I : Option (Fin g) → w935068 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), w137641 τ₁ → w137641 τ₂ →
      w011706 M τ₁ z₁ s₁ t₁ = w011706 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * w938599 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * w938599 M τ₂ z₂ I)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (z : Fin g → ℂ) (s t : ℂ) :
    w377082 M I (w011706 M τ z s t) =
      s ^ 2 * t ^ (g + 1) * (w938599 M τ z I / (2 * Real.pi * Complex.I) ^ g) := by
  have hex : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      w137641 p.1 ∧ w011706 M τ z s t = w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    ⟨(τ, z, s, t), hτ, rfl⟩
  unfold w377082
  rw [dite_eq_left hex]
  have h := hS I _ _ _ _ _ _ _ _ hex.choose_spec.1 hτ hex.choose_spec.2.symm
  rw [← mul_div_assoc, ← mul_div_assoc, h]

theorem w831966 : w217353 := by
  intro w252588 w939350 w635249 w282145 w676830 w065424 w371800 w449987 hAn w001086 w420677 g
  obtain ⟨M₁, hM₁, hF⟩ := w252588 g
  obtain ⟨M₂, hM₂, hS⟩ := w939350 g
  obtain ⟨M₃, w188905, hC⟩ := w635249 g
  obtain ⟨M₄, w117832, hG⟩ := w282145 g
  refine ⟨Nat.lcm (Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄)) 4,
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos hM₁ hM₂) (Nat.lcm_pos w188905 w117832)) (by norm_num), ?_⟩
  intro M hM hdvd τ hτ I b hb ⟨z, hz⟩
  have hL : Nat.lcm (Nat.lcm M₁ M₂) (Nat.lcm M₃ M₄) ∣ M := (Nat.dvd_lcm_left _ _).trans hdvd
  have d1 : M₁ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d2 : M₂ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans hL
  have d3 : M₃ ∣ M := ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have w485701 : M₄ ∣ M := ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _)).trans hL
  have w531433 : 4 ∣ M := (Nat.dvd_lcm_right _ _).trans hdvd
  obtain ⟨z₀, w795349, w230040⟩ := w457947 hAn w449987 hM hτ I hz
  obtain ⟨w396367, 𝒢, h, hpres, w926297, hdisc⟩ := hG M hM w485701 τ z₀ hτ ⟨I none, w230040⟩
  obtain ⟨q, hqm, hq⟩ := hF M hM d1 I
  have hP := w371800 g M hM
  have w102487 : (Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).Monic :=
    Polynomial.monic_X.mul (hqm.map _)
  have w432456 : ∀ x ∈ zeroLocus ℂ (w211493 g M), eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      ((Polynomial.X * q.map (MvPolynomial.map (algebraMap ℚ ℂ))).map (eval x)).eval
        (w377082 M I x) = 0 :=
    fun x _ _ => w869459 I q hq x
  have w903318 : {x | x ∈ zeroLocus ℂ (w211493 g M) ∧ eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0} ⊆
      w802678 g M := fun x hx => w926297 x hx.1 (hpres.2.2.2.2.2.2.1 x hx.1 hx.2).1
  have hwc : ContinuousOn (w377082 M I) (w802678 g M) := hC M hM d3 I
  obtain ⟨A, B, w638418, hAB⟩ :=
    w676830 _ _ h w396367 𝒢 hP hpres _ (w377082 M I) w102487 w432456 (hwc.mono w903318)
  obtain ⟨A', k, hA'⟩ :=
    w065424 _ _ h w396367 𝒢 hP hpres _ (w377082 M I) A B w102487 w432456 w638418 hAB
  have w855606 : ∀ x ∈ w802678 g M,
      eval (𝒢.v812463 x) 𝒢.w739387 ^ k * w377082 M I x = eval x A' := by
    intro x hx
    have w160903 : Continuous fun y : w935068 g M ⊕ w935068 g M → ℂ =>
        eval (𝒢.v812463 y) 𝒢.w739387 :=
      (continuous_eval 𝒢.w739387).comp (continuous_pi fun j => continuous_eval (𝒢.coord j))
    have hFc : ContinuousOn (fun y => eval (𝒢.v812463 y) 𝒢.w739387 ^ k * w377082 M I y -
        eval y A') (w802678 g M) :=
      ((w160903.pow k).continuousOn.mul hwc).sub (continuous_eval A').continuousOn
    have w315607 : {y | y ∈ zeroLocus ℂ (w211493 g M) ∧ eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0 ∧
        eval y B ≠ 0} ⊆ w802678 g M := fun y hy => w903318 ⟨hy.1, hy.2.1⟩
    have w005232 := w001086 _ _ h w396367 𝒢 B hP hpres w638418 hx.1
    have hmem := ((hFc x hx).mono w315607).mem_closure_image w005232
    have hsub : (fun y => eval (𝒢.v812463 y) 𝒢.w739387 ^ k * w377082 M I y - eval y A') ''
        {y | y ∈ zeroLocus ℂ (w211493 g M) ∧ eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0 ∧
          eval y B ≠ 0} ⊆ {0} := by
      rintro _ ⟨y, hy, rfl⟩
      exact sub_eq_zero.mpr (hA' y hy.1 hy.2.1 hy.2.2)
    have h0 := closure_mono hsub hmem
    rw [closure_singleton, Set.mem_singleton_iff, sub_eq_zero] at h0
    exact h0
  set Q : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ := aeval 𝒢.coord 𝒢.w739387 ^ k
    with hQ
  have w038563 : ∀ x, eval x Q = eval (𝒢.v812463 x) 𝒢.w739387 ^ k := fun x => by
    rw [hQ, map_pow, w351683]
  have w759487 : ∀ τ' : Matrix (Fin g) (Fin g) ℂ, w137641 τ' → ∀ z' : Fin g → ℂ,
      w304546 M τ' z' (I none) ≠ 0 → ∀ v : Fin 2 → ℂ, v 0 ≠ 0 → v 1 ≠ 0 →
      eval (fun i => w200916 M τ' z' i * v (w210956 i)) Q *
          (v 0 ^ 2 * v 1 ^ (g + 1) * w938599 M τ' z' I) =
        (2 * Real.pi * Complex.I) ^ g *
          eval (fun i => w200916 M τ' z' i * v (w210956 i)) A' := by
    intro τ' hτ' z' hθ v h0 h1
    rw [← w159206]
    obtain ⟨T, hT, hχ⟩ := w420677 g M hM w531433 τ' hτ'
    have hxg : w011706 M τ' z' (v 0) (v 1) ∈ w802678 g M := by
      refine ⟨w853772 hτ' z' _ _, ⟨T, hT, ?_⟩, ⟨I none, ?_⟩⟩
      · simp only [w787330, map_prod, eval_X] at hχ ⊢
        rw [Finset.prod_ne_zero_iff] at hχ ⊢
        intro c hc
        simpa [w011706, w453003, h0] using hχ c hc
      · simp [w011706, h1, hθ]
    have he := w855606 _ hxg
    rw [w640112 I (hS M hM d2) hτ'] at he
    rw [w038563, ← he]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ^ g ≠ 0 := by
      apply pow_ne_zero
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp
  have w307765 : w125291 (w200916 M τ z₀) Q ≠ 0 := by
    intro h0
    have := congrArg (eval (fun _ => (1 : ℂ))) h0
    rw [w879355, map_zero] at this
    simp only [mul_one] at this
    rw [w038563] at this
    exact pow_ne_zero k hdisc this
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp w307765
  rw [w216511] at hm
  set a := m 0
  set c := m 1
  have w514821 := w549078 (g := g) (M := M) a c Q
  refine ⟨w508611 (a + 2) (c + (g + 1)) A',
    w508611 a c Q * X (Sum.inl b) ^ 2 * X (Sum.inr (I none)) ^ (g + 1), a + 2,
    c + (g + 1), w549078 _ _ _, ⟨?_, ?_⟩, ?_, z₀, ?_, w795349⟩
  · convert (w514821.1.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [w906431]
  · convert (w514821.2.mul ((isWeightedHomogeneous_X ℂ _ (Sum.inl b)).pow 2)).mul
      ((isWeightedHomogeneous_X ℂ _ (Sum.inr (I none))).pow (g + 1)) using 1
    simp [w101779]
  · intro τ' hτ' z'
    by_cases hθ : w304546 M τ' z' (I none) = 0
    · simp [w200916, hθ]
    · have key := w134571 (w200916 M τ' z') Q A' (w938599 M τ' z' I)
        ((2 * Real.pi * Complex.I) ^ g) (w759487 τ' hτ' z' hθ) a c
      simp only [map_mul, map_pow, eval_X, w200916, Sum.elim_inl, Sum.elim_inr]
      simp only [w200916] at key
      linear_combination (w667951 M τ' b ^ 2 * w304546 M τ' z' (I none) ^ (g + 1)) * key
  · simp only [map_mul, map_pow, eval_X, w200916, Sum.elim_inl, Sum.elim_inr]
    exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero _ hb)) (pow_ne_zero _ w230040)

end w439130.w611278
