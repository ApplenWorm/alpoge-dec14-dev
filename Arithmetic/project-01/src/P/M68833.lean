import P.M45419

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.w933697

variable {F : Type} [Field F] {M : ℕ}

theorem w465852 {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w227754 [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      w465852 (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with w603913
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, w603913,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [w603913, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def w714054 (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem w360756 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ w714054 Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [w714054, Submodule.mem_iInf, RingHom.mem_ker]

theorem w607584 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ w714054 Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [w360756]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [w465852 hg, h x hx, mul_zero]

theorem w165331 [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ w714054 Q) (d : ℕ) : homogeneousComponent d p ∈ w714054 Q := by
  rw [w607584 (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (w227754 p x.rep).1 (w360756.1 hp x hx) d

theorem w521293 {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    w714054 Q ≤ w714054 Q' := fun _ hp =>
  w360756.2 fun x hx c => w360756.1 hp x (h hx) c

theorem v381762 {P : Set (Projectivization F (Fin (M + 1) → F))}
    (hP : P.Infinite) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite (Projectivization F (Fin (M + 1) → F)) :=
    Finite.of_injective (fun x => x.rep) fun x y h => by
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul]; exact h.symm⟩
        _ = y := Projectivization.mk_rep y
  exact hP (Set.toFinite P)

theorem v067215 (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → w714054 Q' = w714054 Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = w714054 Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra w713276
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (w521293 hQ') (Ne.symm w713276))

theorem w564268 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → w714054 Q' = w714054 Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ w714054 {x ∈ Q | aeval x.rep g = 0} :=
    (w607584 hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (w607584 hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem w356080 [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → w714054 Q' = w714054 Q) :
    (w714054 Q).IsPrime := by
  have hhom : (w714054 Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact w165331 hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ w714054 Q := htop ▸ Submodule.mem_top
    simpa using (w607584 (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have w573381 := (w607584 (ha.mul hb)).1 hab
    rw [w607584 ha, w607584 hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (w564268 hmax ha hA)
    · refine Or.inr (w564268 hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := w573381 x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def w475112 (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem w799693 (q : Polynomial F) (i b : Fin (M + 1)) :
    (w475112 q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem w212706 {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (w475112 q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [w475112, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem w240595 (V : w475708 F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.v724479 p = algebraMap _ V.w045115 (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.v724479 : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.w045115) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.w045115).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [w475708.v724479]
  rw [this]
  rfl

theorem v583550 (V : w475708 F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.v724479 p = 0 := by
  rw [w240595, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev w316977 (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (w714054 Q).IsPrime)
    (hh : ∀ p ∈ w714054 Q, ∀ d, homogeneousComponent d p ∈ w714054 Q) (b : Fin (M + 1))
    (hb : X b ∉ w714054 Q) : w475708 F where
  M := M
  ideal := w714054 Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem w263965 (V : w475708 F) : V.v777681.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.v724479 i / V.v724479 j}.Finite :=
    (Set.finite_range fun w842588 : Fin (V.M + 1) × Fin (V.M + 1) => V.v724479 w842588.1 / V.v724479 w842588.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem w991367 (V : w475708 F) : ∃ n, w502629 F V.v777681 n ∧
    (n = 0 → Algebra.IsAlgebraic F V.v777681) := by
  have : Algebra.EssFiniteType F V.v777681 :=
    IntermediateField.essFiniteType_iff.2 (w263965 V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.v777681
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem w820092 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (w714054 Q).IsPrime) (hh : ∀ p ∈ w714054 Q, ∀ d, homogeneousComponent d p ∈ w714054 Q)
    (b : Fin (M + 1)) (hb : X b ∉ w714054 Q) (w802037 : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (w316977 Q hp hh b hb).v777681) : Q.Finite := by
  classical
  have hcb : (w316977 Q hp hh b hb).v724479 b ≠ 0 := by
    simpa using (v583550 (w316977 Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (w316977 Q hp hh b hb).v777681 := fun i =>
    ⟨(w316977 Q hp hh b hb).v724479 i / (w316977 Q hp hh b hb).v724479 b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q w190203 hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, w475112 (q i) i b ∈ w714054 Q := by
    intro i
    have h := congrArg (IntermediateField.val (w316977 Q hp hh b hb).v777681) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (v583550 (w316977 Q hp hh b hb) (w475112 (q i) i b)).2 ?_
    rw [w212706 _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have w432456 : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (w607584 (w799693 _ _ _)).1 (hG i) x hx
    rw [w212706 _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (w190203 i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact w432456 x hx hxb i
    · rintro x ⟨_, hxb⟩ y ⟨_, hyb⟩ hxy
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero := by
          refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            ⟨x.rep b / y.rep b, funext fun i => ?_⟩
          have h := congrFun hxy i
          simp only at h
          rw [div_eq_div_iff hxb hyb] at h
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hyb]
          linear_combination -h
        _ = y := Projectivization.mk_rep y
  refine (w802037.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end w439130.w772194.w933697

namespace w439130.w772194

open w933697

theorem w119210 : v442897 := by
  intro F _ M P hP
  have := v381762 hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := v067215 P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have w755456 : X b ∉ w714054 Q := fun h => hb (by
    simpa using (w607584 (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := w356080 hQ hmax
  have hh : ∀ p ∈ w714054 Q, ∀ d, homogeneousComponent d p ∈ w714054 Q :=
    fun _ hp d => w165331 hp d
  have w802037 : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine w755456 ((w607584 (isHomogeneous_X F b)).2 ?_)
    exact w564268 hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, w592256, h0⟩ := w991367 (w316977 Q hp hh b w755456)
  refine ⟨w316977 Q hp hh b w755456, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (w820092 hp hh b w755456 w802037 (h0 hn)), w592256, hQP,
    fun g e hg => ⟨?_, w564268 hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ w714054 Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (w607584 hg).symm

end w439130.w772194
