module
public import P.M72827
public import P.M16194

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial Module

section w410055

variable {κ S : Type}

private lemma w498777 (w : κ → S → ℂ) (G : MvPolynomial κ ℂ) (z : S) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma w847304 {G : MvPolynomial κ ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (r : ℂ) (x : κ → ℂ) : eval (r • x) G = r ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private def w456546 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P * X b ^ (e - j)

private lemma w395220 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) :
    (w456546 b e P).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow b (e - j))
  rwa [Nat.add_sub_cancel' hj'] at h

private lemma w100200 (P : MvPolynomial κ ℂ) {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P = P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hd) (Nat.succ_le_succ hP))
  · intro d _ hnd
    simp only [Finset.mem_range, not_lt] at hnd
    exact homogeneousComponent_eq_zero _ _ (by omega)

private lemma w720934 (b : κ) {e : ℕ} (P : MvPolynomial κ ℂ) (hP : P.totalDegree ≤ e)
    (x : κ → ℂ) (hx : x b ≠ 0) :
    eval x (w456546 b e P) = x b ^ e * eval (fun c => x c / x b) P := by
  have hxy : x = x b • fun c => x c / x b := by
    funext c
    simp [mul_div_cancel₀ _ hx]
  conv_rhs => rw [← w100200 P hP]
  rw [w456546, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : eval x (homogeneousComponent j P) =
      x b ^ j * eval (fun c => x c / x b) (homogeneousComponent j P) := by
    rw [← w847304 (homogeneousComponent_isHomogeneous j P), ← hxy]
  rw [eval_mul, eval_pow, eval_X, h1, ← pow_mul_pow_sub (x b) hj']
  ring

private lemma w822497 [Finite κ] (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule κ ℂ d) :=
  have := Fintype.ofFinite κ
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree κ ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

private lemma w686440 (n m : ℕ) :
    LinearIndependent ℂ (fun α : Fin n → Fin (m + 1) =>
      (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1 :
        MvPolynomial (Fin n) ℂ)) := by
  refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
  intro α β h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

end w410055

private lemma w543458 (n e N : ℕ) :
    ((n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2) ^ n <
      (((n + 1) * e * N ^ 2) ^ n + 1) ^ (n + 1) := by
  have h : (n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2 =
      ((n + 1) * e * N ^ 2) * ((n + 1) * e * N ^ 2) ^ n := by ring
  rw [h, mul_pow, ← pow_succ']
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero n)

variable {g M : ℕ}

private lemma w298428 (τ : Matrix (Fin g) (Fin g) ℂ) (b : w935068 g M)
    (a : w558961 M τ b) :
    ∃ P : MvPolynomial (w935068 g M) ℂ,
      aeval (w225383 M τ b) P = (a : w748910 M τ b → ℂ) := by
  have ha : (a : w748910 M τ b → ℂ) ∈
      Algebra.adjoin ℂ (Set.range (w225383 M τ b)) := a.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  exact (AlgHom.mem_range _).mp ha

private lemma w539452 (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (b : w935068 g M) (v : Fin (g + 1) → w558961 M τ b) :
    ¬ AlgebraicIndependent ℂ v := by
  classical
  choose P hP using fun i => w298428 τ b (v i)
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  have hPe : ∀ i, (P i).totalDegree ≤ e := fun i =>
    (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ _)
  set m := ((g + 1) * e * M ^ 2) ^ g with hm
  set k := (g + 1) * e * m with hk
  have he1 : 0 < e := by omega
  have hm1 : 0 < m := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) (pow_pos hM 2)) g
  have w578897 : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) hm1
  let H : Fin (g + 1) → MvPolynomial (w935068 g M) ℂ := fun i => w456546 b e (P i)
  let G : (Fin (g + 1) → Fin (m + 1)) → MvPolynomial (w935068 g M) ℂ := fun α =>
    ∏ i, H i ^ (α i : ℕ) * X b ^ (e * (m - α i))
  have hG : ∀ α, (G α).IsHomogeneous k := by
    intro α
    have h := IsHomogeneous.prod Finset.univ (fun i => H i ^ (α i : ℕ) * X b ^ (e * (m - α i)))
      (fun _ => e * m) fun i _ => by
        have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
        have h := ((w395220 b e (P i)).pow (α i : ℕ)).mul
          (isHomogeneous_X_pow b (e * (m - α i)))
        rwa [← Nat.mul_add, Nat.add_sub_cancel' hα] at h
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, mul_assoc] using h
  have w137131 : ∀ α, ∀ z : w748910 M τ b,
      eval (w352600 M τ z) (G α) =
        w304546 M τ z b ^ k * ∏ i, ((v i : w558961 M τ b) :
          w748910 M τ b → ℂ) z ^ (α i : ℕ) := by
    intro α z
    have w387121 : ∀ i, eval (w352600 M τ z) (H i) =
        w304546 M τ z b ^ e * ((v i : w558961 M τ b) : w748910 M τ b → ℂ) z := by
      intro i
      change eval _ (w456546 b e (P i)) = _
      rw [w720934 b (P i) (hPe i) (w352600 M τ z) z.2, ← hP i,
        w498777]
      rfl
    have hfac : ∀ i, (w304546 M τ z b ^ e *
        ((v i : w558961 M τ b) : w748910 M τ b → ℂ) z) ^ (α i : ℕ) *
          w352600 M τ z b ^ (e * (m - α i)) = w304546 M τ z b ^ (e * m) *
            ((v i : w558961 M τ b) : w748910 M τ b → ℂ) z ^ (α i : ℕ) := by
      intro i
      have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
      unfold w352600
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hα]
    simp only [G, map_prod, map_mul, map_pow, eval_X, w387121]
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, hk]
    ring
  let f : (Fin (g + 1) → Fin (m + 1)) → (Fin g → ℂ) → ℂ := fun α z =>
    eval (w352600 M τ z) (G α)
  let Φ := Fintype.linearCombination ℂ f
  set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
    ∃ G : MvPolynomial (w935068 g M) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (w352600 M τ z) G} with hT
  have w438916 : T ≤ (homogeneousSubmodule _ ℂ k).map
      (aeval fun c (z : Fin g → ℂ) => w304546 M τ z c).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
      funext fun z => by
        change aeval (fun c (z : Fin g → ℂ) => w304546 M τ z c) G z = _
        rw [w498777]
        rfl⟩
  have := w822497 (κ := w935068 g M) k
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le w438916
  have hrange : LinearMap.range Φ ≤ T := by
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun α =>
      Submodule.subset_span ⟨G α, hG α, rfl⟩)
  have w510510 : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 := (Submodule.finrank_mono hrange).trans (w339409 g M k τ hM w578897 hτ)
    rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact absurd h2 (not_le.mpr (w543458 g e M))
  obtain ⟨c, hc0, hc⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra w713276
    simp only [not_exists, not_and, not_not] at w713276
    exact w510510 ((injective_iff_map_eq_zero Φ).mpr w713276)
  set Q : MvPolynomial (Fin (g + 1)) ℂ := ∑ α, c α •
    (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1) with hQ
  have w307765 : Q ≠ 0 := by
    intro h
    exact hc (funext (Fintype.linearIndependent_iff.mp (w686440 _ m) c h))
  have hQz : ∀ y : Fin (g + 1) → ℂ, eval y Q = ∑ α, c α * ∏ i, y i ^ (α i : ℕ) := by
    intro y
    simp [hQ, map_sum, eval_monomial, Finsupp.prod_fintype]
  intro w573381
  apply w307765
  refine (algebraicIndependent_iff.mp w573381) Q ?_
  apply Subtype.ext
  funext z
  have w107972 : ((aeval v Q : w558961 M τ b) : w748910 M τ b → ℂ) =
      aeval (fun i => ((v i : w558961 M τ b) : w748910 M τ b → ℂ)) Q := by
    change (w558961 M τ b).val (aeval v Q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have w027037 := congrFun hc0 (z : Fin g → ℂ)
  rw [Fintype.linearCombination_apply, Finset.sum_apply] at w027037
  simp only [Pi.smul_apply, smul_eq_mul, f, w137131 _ z, Pi.zero_apply] at w027037
  have hsum : w304546 M τ z b ^ k * eval
      (fun i => ((v i : w558961 M τ b) : w748910 M τ b → ℂ) z) Q = 0 := by
    rw [hQz, Finset.mul_sum]
    rw [← w027037]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [w107972, w498777]
  simpa using (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ z.2)

theorem w131473 : w417181 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ τ hτ b => ?_⟩
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  by_contra hlt
  rw [not_le, Fintype.card_fin] at hlt
  have hle : Cardinal.mk (Fin (g + 1)) ≤ Cardinal.mk s.1 := by
    have h := Order.succ_le_of_lt hlt
    rw [Cardinal.succ_natCast] at h
    rw [Cardinal.mk_fin]
    exact_mod_cast h
  obtain ⟨φ⟩ := Cardinal.le_def _ _ |>.mp hle
  exact w539452 hM hτ b _ (s.2.comp φ φ.injective)

end w439130.w611278
