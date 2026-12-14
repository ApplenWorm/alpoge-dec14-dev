module
public import P.M87805
public import P.M13879
public import P.M01670
public import P.M27283

@[expose] public section

noncomputable section

namespace w439130.w611278


open MvPolynomial NumberField Height Module

private def w584455 (N : ℕ) : ℕ := 1 + N ^ 2 * (N + 1) ^ N

private def w927597 (N : ℕ) : ℕ := 1 + N ^ 3 * w584455 N

private def w669618 (N : ℕ) : ℕ :=
  2 * N ^ 2 * (1 + w927597 N + N * (N ^ 2 + 1))

private theorem w252459 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem w598181 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem w914910 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem w889276 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  w252459.to_comp.comp hf hg

private theorem w186763 : Computable w584455 :=
  show Computable fun N : ℕ => 1 + N ^ 2 * (N + 1) ^ N from
    w598181 (Computable.const 1) (w914910
      (w889276 Computable.id (Computable.const 2))
      (w889276 (w598181 Computable.id (Computable.const 1)) Computable.id))

private theorem w789948 : Computable w927597 :=
  show Computable fun N : ℕ => 1 + N ^ 3 * w584455 N from
    w598181 (Computable.const 1) (w914910
      (w889276 Computable.id (Computable.const 3)) w186763)

private theorem w801034 : Computable w669618 :=
  show Computable fun N : ℕ => 2 * N ^ 2 * (1 + w927597 N + N * (N ^ 2 + 1)) from
    w914910 (w914910 (Computable.const 2)
      (w889276 Computable.id (Computable.const 2)))
      (w598181 (w598181 (Computable.const 1) w789948)
        (w914910 Computable.id (w598181
          (w889276 Computable.id (Computable.const 2)) (Computable.const 1))))

private lemma w797177 {ι : Type} [Fintype ι] (c : MvPolynomial ι ℤ) {N : ℕ}
    (w795580 : c.totalDegree ≤ N) (hι : Fintype.card ι ≤ N) : c.support.card ≤ (N + 1) ^ N := by
  classical
  have hle : ∀ d ∈ c.support, ∀ i, d i ≤ N := by
    intro d hd i
    have h1 : d i ≤ d.sum fun _ e => e := by
      by_cases h : i ∈ d.support
      · exact Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) h
      · rw [Finsupp.notMem_support_iff.mp h]
        exact Nat.zero_le _
    exact h1.trans ((le_totalDegree hd).trans w795580)
  let f : (ι →₀ ℕ) → ι → Fin (N + 1) := fun d i => ⟨min (d i) N, by omega⟩
  have hinj : Set.InjOn f c.support := by
    intro d hd d' hd' h
    ext i
    have h1 := congrFun h i
    simp only [f, Fin.mk.injEq] at h1
    have h2 := hle d hd i
    have h3 := hle d' hd' i
    omega
  calc c.support.card ≤ (Finset.univ : Finset (ι → Fin (N + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = (N + 1) ^ Fintype.card ι := by simp
    _ ≤ (N + 1) ^ N := Nat.pow_le_pow_right (by omega) hι

private lemma w603187 {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {w : σ → ℕ} {H : MvPolynomial σ R} {m : ℕ} (hH : H.IsWeightedHomogeneous w m) (c : A)
    (x : σ → A) : aeval (fun i => c ^ w i * x i) H = c ^ m * aeval x H := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : (∑ i ∈ d.support, w i * d i) = m := by
    have := hH (mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hw]
  ring

private lemma w495815 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (t : 𝒞.θ → L) (y : 𝒞.η → L') (h : ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) (s : L) :
    ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 (fun a => s * t a)
      (fun j => algebraMap L L' s ^ 𝒞.wt j * y j)) G = 0 := by
  classical
  intro G hG
  have w167635 : 𝒞.w071940 (fun a => s * t a) (fun j => algebraMap L L' s ^ 𝒞.wt j * y j) =
      fun i => algebraMap L L' s ^ (Sum.elim (fun _ => 1) 𝒞.wt i) * 𝒞.w071940 t y i := by
    funext i
    cases i <;> simp [Cone.w071940]
  rw [w167635, ← sum_weightedHomogeneousComponent (Sum.elim (fun _ => 1) 𝒞.wt) G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [w603187 (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    h _ (𝒞.w582376 G hG m), mul_zero]

private lemma w198595 {p : Polynomial ℂ} (hp : p.Monic) {a : ℂ}
    (ha : p.IsRoot a) : ‖a‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp.ne_zero ha
  have hsup : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊)
      (fun _ _ => bot_le) hi
  have h2 : ‖a‖₊ < ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ + 1 := by
    refine lt_of_lt_of_le h ?_
    rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one]
    gcongr
  have h3 := NNReal.coe_lt_coe.mpr h2
  push_cast at h3
  linarith

private lemma w694409 {ι : Type} (c : MvPolynomial ι ℤ) (v : ι → ℂ) {M : ℝ} (hM : 1 ≤ M)
    (w573381 : ∀ a, ‖v a‖ ≤ M) :
    ‖aeval v c‖ ≤ (∑ d ∈ c.support, |(c.coeff d : ℝ)|) * M ^ c.totalDegree := by
  classical
  rw [aeval_def, eval₂_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  have h1 : ‖algebraMap ℤ ℂ (c.coeff d)‖ = |(c.coeff d : ℝ)| := by
    rw [eq_intCast, Complex.norm_intCast]
  have h2 : ‖∏ i ∈ d.support, v i ^ d i‖ ≤ M ^ c.totalDegree := by
    rw [norm_prod]
    calc ∏ i ∈ d.support, ‖v i ^ d i‖ ≤ ∏ i ∈ d.support, M ^ d i := by
          gcongr with i
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (w573381 i) _
      _ = M ^ (d.sum fun _ k => k) := by rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
      _ ≤ M ^ c.totalDegree := pow_le_pow_right₀ hM (le_totalDegree hd)
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

private lemma w613286 (𝒞 : Cone) (N : ℕ) (hN : 𝒞.w016848 N) :
    ∃ (K : ℝ) (E : ℕ), 1 ≤ K ∧ K ≤ w584455 N ∧ E ≤ N ∧
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (s : L), (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) →
      (∀ a, IsIntegral ℤ (s * t a)) → ∀ j,
        IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j) ∧
        ∀ τ : L' →+* ℂ, ‖τ (algebraMap L L' s ^ 𝒞.wt j * y j)‖ ≤
          K * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E := by
  classical
  obtain ⟨-, q, -, -, -, hq, hθ, -⟩ := hN
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have w403134 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  let A : 𝒞.η → ℝ := fun j => ∑ i ∈ Finset.range (q j).natDegree,
    ∑ d ∈ ((q j).coeff i).support, |(((q j).coeff i).coeff d : ℝ)|
  have hAN : ∀ j, A j ≤ (N : ℝ) * (((N : ℝ) + 1) ^ N * N) := by
    intro j
    have w660186 : ∀ i, ∑ d ∈ ((q j).coeff i).support, |(((q j).coeff i).coeff d : ℝ)| ≤
        ((N : ℝ) + 1) ^ N * N := by
      intro i
      obtain ⟨w795580, w734129⟩ := (hq j).2.2.2 i
      calc ∑ d ∈ ((q j).coeff i).support, |(((q j).coeff i).coeff d : ℝ)|
          ≤ ∑ _d ∈ ((q j).coeff i).support, (N : ℝ) := Finset.sum_le_sum fun d _ => by
            have h := w734129 d
            rw [← Int.cast_abs]
            exact_mod_cast h
        _ = ((q j).coeff i).support.card * (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N : ℝ) + 1) ^ N * N := by
            gcongr
            exact_mod_cast w797177 _ w795580 hθ
    calc A j ≤ ∑ _i ∈ Finset.range (q j).natDegree, ((N : ℝ) + 1) ^ N * N :=
          Finset.sum_le_sum fun i _ => w660186 i
      _ = (q j).natDegree * (((N : ℝ) + 1) ^ N * N) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (((N : ℝ) + 1) ^ N * N) := by
          gcongr
          exact_mod_cast (hq j).2.2.1
  have hK : (w584455 N : ℝ) = 1 + (N : ℝ) * (((N : ℝ) + 1) ^ N * N) := by
    simp only [w584455]
    push_cast
    ring
  have hK1 : (1 : ℝ) ≤ w584455 N := by
    rw [hK]
    have : (0 : ℝ) ≤ (N : ℝ) * (((N : ℝ) + 1) ^ N * N) := by positivity
    linarith
  refine ⟨w584455 N, N, hK1, le_rfl, le_rfl, ?_⟩
  intro L L' _ _ _ _ _ t y s h hint j
  have w579418 := w495815 𝒞 t y h s _ (w403134 j)
  set P := 𝒞.w071940 (fun a => s * t a) (fun j => algebraMap L L' s ^ 𝒞.wt j * y j) with hP
  set z := algebraMap L L' s ^ 𝒞.wt j * y j with hz
  set φ : MvPolynomial 𝒞.θ ℤ →+* L' := (aeval P).toRingHom.comp (rename Sum.inl).toRingHom
    with hφ
  have w432456 : ((q j).map φ).eval z = 0 := by
    have h1 := Polynomial.hom_eval₂ (q j) (rename Sum.inl).toRingHom (aeval P).toRingHom
      (X (Sum.inr j))
    have h2 : (aeval P : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →ₐ[ℤ] L').toRingHom (X (Sum.inr j)) = z := by
      simp [P, Cone.w071940, z]
    rw [h2] at h1
    rw [Polynomial.eval_map, ← h1]
    exact w579418
  have w108796 : ∀ a, IsIntegral ℤ (algebraMap L L' (s * t a)) := fun a =>
    IsIntegral.algebraMap (B := L') (hint a)
  let u : 𝒞.θ → 𝓞 L' := fun a => ⟨algebraMap L L' (s * t a), w108796 a⟩
  have hcomp : (algebraMap (𝓞 L') L').comp
      (aeval u : MvPolynomial 𝒞.θ ℤ →ₐ[ℤ] 𝓞 L').toRingHom = φ := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [φ]
    · intro a
      change algebraMap (𝓞 L') L' (aeval u (X a)) = φ (X a)
      rw [aeval_X]
      have : φ (X a) = algebraMap L L' (s * t a) := by simp [φ, P, Cone.w071940]
      rw [this]
      rfl
  have hint' : IsIntegral (𝓞 L') z := by
    refine ⟨(q j).map (aeval u : MvPolynomial 𝒞.θ ℤ →ₐ[ℤ] 𝓞 L').toRingHom, (hqm j).map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map, w432456]
  refine ⟨isIntegral_trans z hint', fun τ => ?_⟩
  have hM1 : 1 ≤ max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) := le_max_left _ _
  have w230514 : ∀ a, ‖(fun a => τ (algebraMap L L' (s * t a))) a‖ ≤
      max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) := fun a =>
    le_max_of_le_right (le_ciSup (Finite.bddAbove_range
      (fun a => ‖τ (algebraMap L L' (s * t a))‖)) a)
  have w041316 : τ.comp φ = (aeval fun a => τ (algebraMap L L' (s * t a))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [φ]
    · intro a; simp [φ, P, Cone.w071940]
  have w295639 : ((q j).map (τ.comp φ)).Monic := (hqm j).map _
  have hr : ((q j).map (τ.comp φ)).IsRoot (τ z) := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_hom,
      w432456, map_zero]
  have hc := w198595 w295639 hr
  rw [(hqm j).natDegree_map] at hc
  have hsum : ∑ i ∈ Finset.range (q j).natDegree, ‖((q j).map (τ.comp φ)).coeff i‖ ≤
      A j * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ N := by
    simp only [A]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Polynomial.coeff_map, w041316]
    refine (w694409 _ _ hM1 w230514).trans ?_
    have w795580 : ((q j).coeff i).totalDegree ≤ N := ((hq j).2.2.2 i).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 w795580)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have w601432 : 1 ≤ max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ N := one_le_pow₀ hM1
  have w728137 := mul_le_mul_of_nonneg_right (hAN j) (zero_le_one.trans w601432)
  rw [hK, add_mul, one_mul]
  linarith



private lemma w778337 (L : Type) [Field L] [NumberField L] (α : L) :
    ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L) * α) ∧ Real.log d ≤ logHeight₁ α := by
  obtain ⟨n, hn, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ α
  refine ⟨n, Nat.pos_of_ne_zero hn, hint, ?_⟩
  rw [logHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hle

private lemma w592987 {L : Type} [Field L] (w : InfinitePlace L) (n : ℕ) :
    w (n : L) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private lemma w132277 {L : Type} [Field L] (n : ℕ) : IsIntegral ℤ (n : L) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (n : ℤ)))

private lemma w374702 (L : Type) [Field L] [NumberField L] {ι : Type} [Fintype ι]
    (t : ι → L) : ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
      ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (max 1 (⨆ a, w (s * t a))) ≤
        (finrank ℚ L * Fintype.card ι + 1) * logHeight t := by
  have w639332 : (0 : ℝ) ≤ finrank ℚ L * Fintype.card ι + 1 := by positivity
  by_cases ht : t = 0
  · refine ⟨1, one_ne_zero, fun a => by simp [ht, isIntegral_zero], ?_⟩
    have h0 : ∀ w : InfinitePlace L, Real.log (max 1 (⨆ a, w (1 * t a))) = 0 := by
      intro w
      simp [ht]
    simp only [h0, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg w639332 (logHeight_nonneg t)
  classical
  obtain ⟨a₀, ha₀⟩ : ∃ a, t a ≠ 0 := Function.ne_iff.mp ht
  set v : ι → L := (t a₀)⁻¹ • t with w573381
  have hva : ∀ a, v a = (t a₀)⁻¹ * t a := fun a => rfl
  have w961853 : v a₀ = 1 := by rw [hva, inv_mul_cancel₀ ha₀]
  have w879684 : v ≠ 0 := fun h => by simpa [w961853] using congrFun h a₀
  have w527667 : logHeight v = logHeight t := logHeight_smul_eq_logHeight t (inv_ne_zero ha₀)
  choose d w372449 w175572 w938553 using fun a => w778337 L (v a)
  set D : ℕ := ∏ a, d a with hD
  have w348293 : 0 < D := Finset.prod_pos fun a _ => w372449 a
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast w348293
  refine ⟨(D : L) * (t a₀)⁻¹, mul_ne_zero (by exact_mod_cast w348293.ne') (inv_ne_zero ha₀), ?_, ?_⟩
  · intro a
    have h : (D : L) * (t a₀)⁻¹ * t a =
        ((∏ b ∈ Finset.univ.erase a, d b : ℕ) : L) * ((d a : L) * v a) := by
      rw [hD, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hva]
      push_cast
      ring
    rw [h]
    exact (w132277 _).mul (w175572 a)
  have hS1 : ∀ w : InfinitePlace L, 1 ≤ ⨆ a, w (v a) := fun w => by
    have := le_ciSup (Finite.bddAbove_range fun a => w (v a)) a₀
    simpa [w961853] using this
  have w220495 : ∀ w : InfinitePlace L, Real.log (max 1 (⨆ a, w ((D : L) * (t a₀)⁻¹ * t a))) =
      Real.log D + Real.log (⨆ a, w (v a)) := by
    intro w
    have h1 : (⨆ a, w ((D : L) * (t a₀)⁻¹ * t a)) = (D : ℝ) * ⨆ a, w (v a) := by
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      congr 1
      funext a
      rw [mul_assoc, map_mul, w592987, hva]
    rw [h1, max_eq_right (one_le_mul_of_one_le_of_one_le hD1 (hS1 w)),
      Real.log_mul (by positivity) (by linarith [hS1 w])]
  simp_rw [w220495, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  have w098827 : ∑ w : InfinitePlace L, (w.mult : ℝ) = finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [w098827]
  have w075085 : ∑ w : InfinitePlace L, (w.mult : ℝ) * Real.log (⨆ a, w (v a)) ≤ logHeight v := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq w879684]
    have hF : 1 ≤ ∏ᶠ u : FinitePlace L, ⨆ a, u (v a) := by
      refine one_le_finprod fun u => ?_
      have := le_ciSup (Finite.bddAbove_range fun a => u (v a)) a₀
      simpa [w961853] using this
    have hP : 0 < ∏ w : InfinitePlace L, (⨆ a, w (v a)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (by linarith [hS1 w]) _
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (by linarith [hS1 w])
      _).ne')]
    simp_rw [Real.log_pow]
    linarith [Real.log_nonneg hF]
  have hden : Real.log D ≤ Fintype.card ι * logHeight v := by
    rw [hD, Nat.cast_prod, Real.log_prod (fun a _ => by exact_mod_cast (w372449 a).ne')]
    have hle : ∀ a, Real.log (d a) ≤ logHeight v := by
      intro a
      refine (w938553 a).trans ?_
      rw [logHeight₁_eq_logHeight]
      have hcomp : ![v a, 1] = v ∘ ![a, a₀] := by
        funext i
        fin_cases i <;> simp [w961853]
      rw [hcomp]
      exact logHeight_comp_le _ _
    calc ∑ a, Real.log (d a) ≤ ∑ _a : ι, logHeight v := Finset.sum_le_sum fun a _ => hle a
      _ = Fintype.card ι * logHeight v := by simp
  have hm : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  rw [← w527667]
  nlinarith [logHeight_nonneg v]


private lemma w436117 {N d w178794 w254364 E : ℕ} {K : ℝ} (w490760 : d ≤ N) (w467238 : w178794 ≤ N)
    (w101105 : w254364 ≤ N) (w530810 : E ≤ N) (hK1 : 1 ≤ K) (hKN : K ≤ w584455 N) :
    2 * (d : ℝ) ^ 2 * ((1 + Real.log (1 + w254364 * ((d * d : ℕ) : ℝ) * K)) + E * (d * w178794 + 1)) ≤
      w669618 N := by
  set A : ℝ := 1 + w254364 * ((d * d : ℕ) : ℝ) * K with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (w254364 : ℝ) * ((d * d : ℕ) : ℝ) * K := by positivity
    linarith
  have w826553 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hd' : (d : ℝ) ≤ N := by exact_mod_cast w490760
  have w018422 : (w254364 : ℝ) ≤ N := by exact_mod_cast w101105
  have w425588 : (w178794 : ℝ) ≤ N := by exact_mod_cast w467238
  have w745764 : (E : ℝ) ≤ N := by exact_mod_cast w530810
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w965683 : (0 : ℝ) ≤ w178794 := Nat.cast_nonneg _
  have w463900 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w261986 : A ≤ w927597 N := by
    have hP : (w927597 N : ℝ) = 1 + (N : ℝ) * (N : ℝ) ^ 2 * w584455 N := by
      simp only [w927597]
      push_cast
      ring
    have w223204 : ((d * d : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      push_cast
      nlinarith
    rw [hP, hA]
    gcongr
  have hX : (1 + Real.log A) + E * (d * w178794 + 1) ≤
      (1 + w927597 N) + (N : ℝ) * ((N : ℝ) ^ 2 + 1) := by
    have h1 : (d : ℝ) * w178794 ≤ (N : ℝ) ^ 2 := by nlinarith
    have h2 : (E : ℝ) * (d * w178794 + 1) ≤ (N : ℝ) * ((N : ℝ) ^ 2 + 1) :=
      mul_le_mul w745764 (by linarith) (by positivity) (Nat.cast_nonneg _)
    linarith
  have w966046 : 0 ≤ (1 + Real.log A) + E * (d * w178794 + 1) := by positivity
  have w469865 : (d : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ w579870 hd' 2
  have hF : (w669618 N : ℝ) =
      2 * ((N : ℝ) ^ 2 * ((1 + w927597 N) + (N : ℝ) * ((N : ℝ) ^ 2 + 1))) := by
    simp only [w669618]
    push_cast
    ring
  rw [hF, mul_assoc]
  have := mul_le_mul w469865 hX w966046 (by positivity)
  linarith

private lemma w706385 (𝒞 : Cone) (d : ℕ) {K : ℝ} {E : ℕ} (hK1 : 1 ≤ K)
    (w075212 : ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (s : L), (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) →
      (∀ a, IsIntegral ℤ (s * t a)) → ∀ j,
        IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j) ∧
        ∀ τ : L' →+* ℂ, ‖τ (algebraMap L L' s ^ 𝒞.wt j * y j)‖ ≤
          K * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E)
    (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (hd : finrank ℚ L' ≤ d) (t : 𝒞.θ → L) (y : 𝒞.η → L')
    (hy : IntermediateField.adjoin L (Set.range y) = ⊤)
    (hI : ∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) :
    Real.log |(discr L' : ℝ)| ≤ finrank L L' * Real.log |(discr L : ℝ)| +
      2 * (d : ℝ) ^ 2 * ((1 + Real.log (1 + Fintype.card 𝒞.η * ((d * d : ℕ) : ℝ) * K)) +
        E * (d * Fintype.card 𝒞.θ + 1)) * (logHeight t + finrank ℚ L) := by
  set A : ℝ := 1 + Fintype.card 𝒞.η * ((d * d : ℕ) : ℝ) * K with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (Fintype.card 𝒞.η : ℝ) * ((d * d : ℕ) : ℝ) * K := by positivity
    linarith
  have w826553 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hfin : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hmul : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have hm1 : 1 ≤ finrank ℚ L := Module.finrank_pos
  have hr1 : 1 ≤ finrank L L' := Module.finrank_pos
  have hrd : finrank L L' ≤ d := by nlinarith
  have w424745 : finrank ℚ L ≤ d := by nlinarith
  obtain ⟨s, hs0, hsint, hsum⟩ := w374702 L t
  set z : 𝒞.η → L' := fun j => algebraMap L L' s ^ 𝒞.wt j * y j with hz
  have hzint : ∀ j, IsIntegral ℤ (z j) := fun j => (w075212 L L' t y s hI hsint j).1
  have hzb : ∀ j, ∀ τ : L' →+* ℂ, ‖τ (z j)‖ ≤
      K * max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E := fun j => (w075212 L L' t y s hI hsint j).2
  have w705594 : IntermediateField.adjoin L (Set.range z) = ⊤ := by
    rw [eq_top_iff, ← hy, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hs' : algebraMap L L' s ≠ 0 := (map_ne_zero _).2 hs0
    have : y j = algebraMap L L' (s⁻¹ ^ 𝒞.wt j) * z j := by
      simp only [hz, map_pow, map_inv₀]
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs', one_pow, one_mul]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  obtain ⟨c, w133564, -, w027884⟩ := w473802 hrd z Finset.univ
  have hcx : IntermediateField.adjoin L {∑ j, (c j : L') * z j} = ⊤ := by
    rw [w027884, Finset.coe_univ, Set.image_univ, w705594]
  set x : L' := ∑ j, (c j : L') * z j with hx
  have w314189 : IsIntegral ℤ x := IsIntegral.sum _ fun j _ => by
    have h := (isIntegral_algebraMap (R := ℤ) (A := L') (x := ((c j : ℕ) : ℤ))).mul (hzint j)
    simpa using h
  set B : InfinitePlace L → ℝ := fun w => A * max 1 (⨆ a, w (s * t a)) ^ E with hB
  have hB1 : ∀ w, 1 ≤ B w := fun w => by
    have : 1 ≤ max 1 (⨆ a, w (s * t a)) ^ E := one_le_pow₀ (le_max_left _ _)
    nlinarith
  have hxB : ∀ τ : L' →+* ℂ, ‖τ x‖ ≤ B (InfinitePlace.mk (τ.comp (algebraMap L L'))) := by
    intro τ
    set w018854 := max 1 (⨆ a, ‖τ (algebraMap L L' (s * t a))‖) ^ E
    have w083570 : 1 ≤ w018854 := one_le_pow₀ (le_max_left _ _)
    have w190944 : B (InfinitePlace.mk (τ.comp (algebraMap L L'))) = A * w018854 := by
      simp only [hB, InfinitePlace.apply, RingHom.comp_apply, w018854]
    rw [w190944]
    calc ‖τ x‖ ≤ ∑ j, ‖τ ((c j : L') * z j)‖ := by rw [hx, map_sum]; exact norm_sum_le _ _
      _ ≤ ∑ _j : 𝒞.η, (((d * d : ℕ) : ℝ) * (K * w018854)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast w133564 j) (hzb j τ) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = Fintype.card 𝒞.η * ((d * d : ℕ) : ℝ) * K * w018854 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ A * w018854 := by
          rw [hA]; nlinarith [show (0 : ℝ) ≤ Fintype.card 𝒞.η * ((d * d : ℕ) : ℝ) * K by positivity]
  have hchain := w391390 L L' x w314189 hcx B hB1 hxB
  have w662413 : ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) ≤
      finrank ℚ L * (1 + Real.log A) +
        E * ((finrank ℚ L * Fintype.card 𝒞.θ + 1) * logHeight t) := by
    have hsplit : ∀ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) =
        (w.mult : ℝ) * (1 + Real.log A) +
          E * ((w.mult : ℝ) * Real.log (max 1 (⨆ a, w (s * t a)))) := by
      intro w
      have h1 : (0 : ℝ) < max 1 (⨆ a, w (s * t a)) := lt_of_lt_of_le one_pos (le_max_left _ _)
      simp only [hB]
      rw [Real.log_mul (by linarith) (pow_pos h1 E).ne', Real.log_pow]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hm : ∑ w : InfinitePlace L, (w.mult : ℝ) = finrank ℚ L := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [hm]
    have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
    nlinarith
  have hh : 0 ≤ logHeight t := logHeight_nonneg t
  have w914835 : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd
  have w731127 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast w424745
  have hr0 : (0 : ℝ) ≤ finrank L L' := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hθ : (0 : ℝ) ≤ Fintype.card 𝒞.θ := Nat.cast_nonneg _
  have w367731 : (finrank L L' : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ hr0 w914835 2
  have key : finrank ℚ L * (1 + Real.log A) + E * ((finrank ℚ L * Fintype.card 𝒞.θ + 1) *
      logHeight t) ≤ ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) *
        (logHeight t + finrank ℚ L) := by
    have h1 : (finrank ℚ L * Fintype.card 𝒞.θ + 1) * logHeight t ≤
        (d * Fintype.card 𝒞.θ + 1) * logHeight t := by
      apply mul_le_mul_of_nonneg_right _ hh
      nlinarith
    have h2 : 0 ≤ (1 + Real.log A) * logHeight t := by positivity
    have h3 : 0 ≤ E * (d * Fintype.card 𝒞.θ + 1) * (finrank ℚ L : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 hE]
  have hS0 : 0 ≤ ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) :=
    Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _)
      (by have := Real.log_nonneg (hB1 w); linarith)
  have hK0 : 0 ≤ ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) := by positivity
  calc Real.log |(discr L' : ℝ)|
      ≤ finrank L L' * Real.log |(discr L : ℝ)| +
          2 * (finrank L L' : ℝ) ^ 2 *
            ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := hchain
    _ ≤ finrank L L' * Real.log |(discr L : ℝ)| + 2 * (d : ℝ) ^ 2 *
          (((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) * (logHeight t + finrank ℚ L)) := by
        have := mul_le_mul w367731 (w662413.trans key) hS0 (by positivity)
        nlinarith
    _ = finrank L L' * Real.log |(discr L : ℝ)| +
          2 * (d : ℝ) ^ 2 * ((1 + Real.log A) + E * (d * Fintype.card 𝒞.θ + 1)) *
            (logHeight t + finrank ℚ L) := by ring

theorem w740085 : w100920 := by
  refine ⟨w669618, w801034, ?_⟩
  intro 𝒞 N d hN w490760 L L' _ _ _ _ _ hd t y hy hI
  obtain ⟨K, E, hK1, hKN, w530810, w075212⟩ := w613286 𝒞 N hN
  obtain ⟨-, -, -, -, -, -, w467238, w101105, -⟩ := hN
  have h := w706385 𝒞 d hK1 w075212 L L' hd t y hy hI
  have hCF := w436117 (w178794 := Fintype.card 𝒞.θ) (w254364 := Fintype.card 𝒞.η) w490760 w467238 w101105
    w530810 hK1 hKN
  have h0 : 0 ≤ logHeight t + finrank ℚ L := add_nonneg (logHeight_nonneg t) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_right hCF h0
  linarith

end w439130.w611278
