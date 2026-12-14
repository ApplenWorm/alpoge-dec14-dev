module
public import P.M63977
public import P.M31816
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

section Descent

variable {ι : Type} [Fintype ι]

private theorem w025949 {d : ℕ} {F : w034115 g} (hF : w912376 d F) (n : ℕ) :
    w912376 (d * n) (F ^ n) := by
  induction n with
  | zero => simpa using w817499 (g := g) 1
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hF

private theorem w599207 {κ : Type*} (s : Finset κ) {d : κ → ℕ} {G : κ → w034115 g}
    (h : ∀ i ∈ s, w912376 (d i) (G i)) : w912376 (∑ i ∈ s, d i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w817499 (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w052424 {κ : Type*} (s : Finset κ) {d : ℕ} {G : κ → w034115 g}
    (h : ∀ i ∈ s, w912376 d (G i)) : w912376 d (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w583883 (g := g) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem w007899 {S : Type*} [CommRing S] [Algebra S (w034115 g)]
    (h0 : ∀ c : S, w912376 0 (algebraMap S (w034115 g) c)) {k : ℕ} {F : ι → w034115 g}
    (hF : ∀ i, w912376 k (F i)) {e : ℕ} {R : MvPolynomial ι S} (hR : R.IsHomogeneous e) :
    w912376 (k * e) (MvPolynomial.aeval F R) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine w052424 _ fun s hs => ?_
  have w795580 : ∑ i, s i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hR.degree_eq_sum_deg_support hs).symm
  have h1 := (h0 (R.coeff s)).mul
    (w599207 Finset.univ fun i _ => w025949 (hF i) (s i))
  rwa [zero_add, ← Finset.mul_sum, w795580] at h1

omit [Fintype ι] in
private theorem w861264 {S : Type*} [CommRing S] [Algebra S (w034115 g)]
    {F : ι → w034115 g} {P : w034115 g} (h : IsIntegral (Algebra.adjoin S (Set.range F)) P) :
    ∃ (m : ℕ) (R : ℕ → MvPolynomial ι S),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0 := by
  obtain ⟨p, hp, hpP⟩ := h
  have hc : ∀ j, ∃ R : MvPolynomial ι S, MvPolynomial.aeval F R = (p.coeff j : w034115 g) := by
    intro j
    have hj : (p.coeff j : w034115 g) ∈ (MvPolynomial.aeval (R := S) F).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨R, hR⟩ := hj
    exact ⟨R, hR⟩
  choose R hR using hc
  refine ⟨p.natDegree, R, ?_⟩
  rw [hp.as_sum] at hpP
  simpa [Polynomial.eval₂_finsetSum, hR] using hpP

private theorem w616259 {S : Type*} [CommRing S] [Algebra S (w034115 g)]
    (h0 : ∀ c : S, w912376 0 (algebraMap S (w034115 g) c)) {k T : ℕ} (hk : 0 < k)
    {F : ι → w034115 g} (hF : ∀ i, w912376 k (F i)) {P : w034115 g} (hP : w912376 (k * T) P)
    {m : ℕ} {R : ℕ → MvPolynomial ι S}
    (h : P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0) :
    P ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval F (MvPolynomial.homogeneousComponent ((m - j) * T) (R j)) * P ^ j = 0 := by
  classical
  set N := ∑ j ∈ Finset.range m, (R j).totalDegree + 1 with hN
  have w266954 : ∀ j ∈ Finset.range m,
      ∑ e ∈ Finset.range N, MvPolynomial.homogeneousComponent e (R j) = R j := by
    intro j hj
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (R j)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun e he w681963 => ?_).symm
    · have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _) hj
      omega
    · refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      simp only [Finset.mem_range] at w681963
      omega
  let G : ℕ → w034115 g := fun d => (if d = k * T * m then P ^ m else 0) +
    ∑ j ∈ Finset.range m, ∑ e ∈ Finset.range N,
      if k * e + k * T * j = d then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent e (R j)) * P ^ j
      else 0
  have hG : ∀ d, w912376 d (G d) := by
    intro d
    refine w912376.add ?_ (w052424 _ fun j _ => w052424 _ fun e _ => ?_)
    · split_ifs with hd
      · subst hd
        exact w025949 hP m
      · exact w583883 d
    · split_ifs with hd
      · subst hd
        exact (w007899 h0 hF (MvPolynomial.homogeneousComponent_isHomogeneous e (R j))).mul
          (w025949 hP j)
      · exact w583883 d
  set D := k * T * m + k * N + 1 with hD
  have hsum : ∑ d ∈ Finset.range D, G d = 0 := by
    refine Eq.trans ?_ h
    simp only [G, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range D)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    conv_rhs => rw [← w266954 j hj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    simp only [Finset.mem_range] at hj he ⊢
    have h1 : k * e < k * N := Nat.mul_lt_mul_of_pos_left he hk
    have h2 : k * T * j ≤ k * T * m := Nat.mul_le_mul_left _ hj.le
    omega
  have hz := w521681 hG hsum (k * T * m) (by omega)
  simp only [G] at hz
  rw [← hz]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [Finset.sum_eq_single ((m - j) * T)]
  · rw [ite_eq_left]
    have hl : m = j + (m - j) := by omega
    conv_rhs => rw [hl]
    ring
  · intro e _ he
    rw [ite_eq_right]
    intro w759457
    apply he
    have h4 : e + j * T = m * T := Nat.eq_of_mul_eq_mul_left hk (by linarith)
    rw [Nat.sub_mul]
    omega
  · intro he
    simp only [Finset.mem_range, not_lt] at he
    have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private theorem w711347 {M : ℕ} (hM : 0 < M) : IsIntegral ℚ (w794249 M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : w794249 M ^ (8 * M ^ 2) = 1 := by
    rw [w794249, ← Complex.exp_nat_mul]
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [show ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by
      push_cast
      field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [h1]
  exact isIntegral_one

private theorem w448893 {M : ℕ} (hM : 0 < M) {s : Set (w034115 g)} (hs : s ⊆ w666587 g M)
    {x : w034115 g} (hx : x ∈ w666587 g M) (h : x ∈ Submodule.span ℂ s) :
    x ∈ Submodule.span (IntermediateField.adjoin ℚ {w794249 M}) s := by
  set K := IntermediateField.adjoin ℚ {w794249 M}
  obtain ⟨t, w082701, w477261, hli⟩ := exists_linearIndependent K s
  rw [← w477261]
  by_contra hxt
  have w348813 : x ∉ t := fun hx' => hxt (Submodule.subset_span hx')
  have hK : LinearIndepOn K id (insert x t) := (linearIndepOn_id_insert w348813).2 ⟨hli, hxt⟩
  have hmem : ∀ y : ↥(insert x t), (y : w034115 g) ∈ w666587 g M := by
    intro y
    rcases y.2 with hy | hy
    · rw [hy]
      exact hx
    · exact hs (w082701 hy)
  have hC : LinearIndepOn ℂ id (insert x t) :=
    w502087 (g := g) hM _ (fun y : ↥(insert x t) => (y : w034115 g)) hmem hK
  refine ((linearIndepOn_id_insert w348813).1 hC).2 ?_
  refine Submodule.span_le.2 (fun y hy => ?_) h
  have hy' : y ∈ Submodule.span K t := w477261 ▸ Submodule.subset_span hy
  exact Submodule.span_le_restrictScalars K ℂ t hy'

private theorem w934065 {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {x : B}
    {m : ℕ} (h : x ^ m ∈ Submodule.span A (Set.range fun j : Fin m => x ^ (j : ℕ))) : IsIntegral A x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  refine ⟨Polynomial.X ^ m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, sub_eq_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Algebra.smul_def]

private theorem w852479 {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {x : B} (h : IsIntegral (integralClosure R B) x) : IsIntegral R x :=
  isIntegral_trans x h

private theorem w945877 {M : ℕ} (hM : 0 < M) {k T : ℕ} (hk : 0 < k) {F : ι → w034115 g}
    {P : w034115 g} (hF : ∀ i, F i ∈ w666587 g M ∧ w912376 k (F i)) (hP : P ∈ w666587 g M)
    (w248363 : w912376 (k * T) P) (hInt : IsIntegral (Algebra.adjoin ℂ (Set.range F)) P) :
    ∃ m : ℕ, P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {w794249 M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j} := by
  obtain ⟨m, R, hR⟩ := w861264 hInt
  have hRh := w616259 (fun c => w817499 c) hk (fun i => (hF i).2) w248363 hR
  refine ⟨m, w448893 hM ?_ (pow_mem hP m) ?_⟩
  · rintro y ⟨α, j, -, rfl⟩
    exact mul_mem (prod_mem fun i _ => pow_mem (hF i).1 _) (pow_mem hP j)
  · rw [eq_neg_of_add_eq_zero_left hRh]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, j, Finset.mem_range.1 hj, rfl⟩)

private theorem w618667 {M : ℕ} (hM : 0 < M) {F : ι → w034115 g} {P : w034115 g} {m : ℕ}
    (h : P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {w794249 M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j}) :
    IsIntegral (Algebra.adjoin ℚ (Set.range F)) P := by
  set C := Algebra.adjoin ℚ (Set.range F)
  have w025541 : ∀ c : IntermediateField.adjoin ℚ {w794249 M}, IsIntegral C (algebraMap ℂ (w034115 g) c) := by
    intro c
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {w794249 M}) :=
      IntermediateField.adjoin.finiteDimensional (w711347 hM)
    have h1 : IsIntegral ℚ (c : ℂ) := (Algebra.IsIntegral.isIntegral c).algebraMap
    have h2 : IsIntegral ℚ (algebraMap ℂ (w034115 g) c) := h1.algebraMap
    exact h2.tower_top
  have w586385 : ∀ y ∈ C, IsIntegral C y := fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : C))
  have w360960 : P ^ m ∈ Submodule.span (integralClosure C (w034115 g))
      (Set.range fun j : Fin m => P ^ (j : ℕ)) := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ h
    · rintro y ⟨α, j, hj, rfl⟩
      have hα : (∏ i, F i ^ α i) ∈ integralClosure C (w034115 g) :=
        w586385 _ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
      exact Submodule.smul_mem _ (⟨_, hα⟩ : integralClosure C (w034115 g))
        (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin m)))
    · intro c y _ hy
      have hc : algebraMap ℂ (w034115 g) c ∈ integralClosure C (w034115 g) := w025541 c
      have h1 := Submodule.smul_mem _ (⟨_, hc⟩ : integralClosure C (w034115 g)) hy
      convert h1 using 1
      change (c : ℂ) • y = algebraMap ℂ (w034115 g) c * y
      exact Algebra.smul_def (c : ℂ) y
  exact w852479 (w934065 w360960)

end Descent

theorem w710795 {g M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    w906356 g M := by
  intro ι _ k T F P hF hk hP w248363 w700477
  have hM : 0 < M := hL.v585129
  have hInt := w813028 hL ι k T F P
    (fun i => ⟨Algebra.subset_adjoin (hF i).1, (hF i).2⟩) hk (Algebra.subset_adjoin hP) w248363 w700477
  obtain ⟨m, hm⟩ := w945877 hM hk hF hP w248363 hInt
  obtain ⟨m', R', hR'⟩ := w861264 (w618667 hM hm)
  have w815161 : ∀ c : ℚ, w912376 0 (algebraMap ℚ (w034115 g) c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (w034115 g)]
    exact w817499 _
  have w503680 := w616259 w815161 hk (fun i => (hF i).2) w248363 hR'
  refine ⟨m', fun i => MvPolynomial.homogeneousComponent (i * T) (R' (m' - i)),
    fun i => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← w503680]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Nat.sub_sub_self (Finset.mem_range.1 hj).le]

theorem w767023 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    w906356 g M := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M w071698 hM h4 => w710795 (w140021 M w071698 hM h4)⟩

end w439130.w611278
