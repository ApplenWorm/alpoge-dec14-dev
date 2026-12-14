import P.M91589

noncomputable section

open Set

namespace w439130.w705092.v746865

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private lemma w238608 [Algebra k ℂ] {A : Subalgebra k K} (φ : w703009 A) {s : K} (hs : s ∈ A) :
    φ.val s = (show A →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp [w703009.val, hs]

private lemma w085869 [Algebra k ℂ] {A : Subalgebra k K} (φ : w703009 A) {s : K} (hs : s ∉ A) :
    φ.val s = 0 := by
  simp [w703009.val, hs]

private def v045441 (x : ι → K) : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) :=
  MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

private lemma w528991 (x : ι → K) (h : MvPolynomial ι k) :
    (v045441 x h : K) = MvPolynomial.aeval x h := by
  rw [v045441, ← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
  rfl

private lemma w381260 (x : ι → K) : Function.Surjective (v045441 (k := k) x) := by
  intro y
  have hy : (y : K) ∈ (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] K).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact y.2
  obtain ⟨h, hh⟩ := hy
  exact ⟨h, Subtype.ext ((w528991 x h).trans hh)⟩

private lemma w921950 [Algebra k ℂ] (x : ι → K) (φ : w703009 (Algebra.adjoin k (range x))) (h : MvPolynomial ι k) :
    φ.val (MvPolynomial.aeval x h) = MvPolynomial.aeval (w703009.v821038 x φ) h := by
  have hm : MvPolynomial.aeval x h ∈ Algebra.adjoin k (range x) := by
    rw [← w528991]; exact (v045441 x h).2
  rw [w238608 φ hm]
  have : (⟨MvPolynomial.aeval x h, hm⟩ : Algebra.adjoin k (range x)) = v045441 x h :=
    Subtype.ext (w528991 x h).symm
  rw [this, v045441, MvPolynomial.comp_aeval_apply]
  exact congrArg (fun f => MvPolynomial.aeval f h) (funext fun i => (w238608 φ _).symm)

private lemma v264325 [Algebra k ℂ] (h : MvPolynomial ι k) :
    Continuous fun v : ι → ℂ => MvPolynomial.aeval v h := by
  have : (fun v : ι → ℂ => MvPolynomial.aeval v h) =
      fun v => MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) h) := by
    funext v; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rw [this]; exact MvPolynomial.continuous_eval _

theorem w017299 : w348891 := by
  intro k K ι _ _ _ _ A x hA
  subst hA
  classical
  let pre : K → MvPolynomial ι k := fun s =>
    if hs : s ∈ Algebra.adjoin k (range x) then (w381260 (k := k) x ⟨s, hs⟩).choose else 0
  let G : (ι → ℂ) → K → ℂ := fun v s =>
    if s ∈ Algebra.adjoin k (range x) then MvPolynomial.aeval v (pre s) else 0
  have hG : Continuous G := by
    refine continuous_pi fun s => ?_
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]; exact v264325 _
    · simp only [G, hs, ite_false]; exact continuous_const
  have w405861 : ∀ φ : w703009 (Algebra.adjoin k (range x)), G (w703009.v821038 x φ) = fun s => φ.val s := by
    intro φ; funext s
    by_cases hs : s ∈ Algebra.adjoin k (range x)
    · simp only [G, hs, ite_true]
      rw [← w921950]
      congr 1
      have := (w381260 (k := k) x ⟨s, hs⟩).choose_spec
      simp only [pre, hs, ↓reduceDIte]
      rw [← w528991, this]
    · simp only [G, hs, ite_false]; exact (w085869 φ hs).symm
  have hind : Topology.IsInducing (fun φ : w703009 (Algebra.adjoin k (range x)) => fun s => φ.val s) :=
    ⟨rfl⟩
  have hcont : Continuous (w703009.v821038 x : w703009 (Algebra.adjoin k (range x)) → ι → ℂ) :=
    continuous_pi fun i => (continuous_apply (x i)).comp hind.continuous
  have hinj : Function.Injective (w703009.v821038 x : w703009 (Algebra.adjoin k (range x)) → ι → ℂ) := by
    intro φ ψ e
    have w573381 := congrArg G e
    rw [w405861, w405861] at w573381
    refine AlgHom.ext fun y => ?_
    have := congrFun w573381 y
    rwa [w238608 φ y.2, w238608 ψ y.2] at this
  have hrange : range (w703009.v821038 x : w703009 (Algebra.adjoin k (range x)) → ι → ℂ) =
      {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} := by
    ext v
    constructor
    · rintro ⟨φ, rfl⟩ h hh
      rw [← w921950, hh, w238608 φ (Subalgebra.zero_mem _)]
      exact map_zero (show Algebra.adjoin k (range x) →ₐ[k] ℂ from φ)
    · intro w573381
      have w441061 : ∀ h ∈ RingHom.ker (v045441 (k := k) x), MvPolynomial.aeval v h = 0 := by
        intro h hh
        apply w573381
        rw [← w528991, RingHom.mem_ker.mp hh]; rfl
      let φ : w703009 (Algebra.adjoin k (range x)) :=
        (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) w441061).comp
          (Ideal.quotientKerAlgEquivOfSurjective (w381260 (k := k) x)).symm.toAlgHom
      refine ⟨φ, funext fun i => ?_⟩
      have hx : (⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range x)) =
          v045441 x (MvPolynomial.X i) := by
        rw [v045441, MvPolynomial.aeval_X]
      simp only [w703009.v821038]
      rw [w238608 φ (Algebra.subset_adjoin ⟨i, rfl⟩), hx]
      simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Ideal.Quotient.liftₐ_apply]
      exact MvPolynomial.aeval_X v i
  have hclosed : IsClosed (range (w703009.v821038 x : w703009 (Algebra.adjoin k (range x)) → ι → ℂ)) := by
    rw [hrange]
    have : {v : ι → ℂ | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0} =
        ⋂ h : MvPolynomial ι k, ⋂ _ : MvPolynomial.aeval x h = 0, {v | MvPolynomial.aeval v h = 0} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun _ =>
      isClosed_eq (v264325 h) continuous_const
  have w782402 : Topology.IsInducing (w703009.v821038 x : w703009 (Algebra.adjoin k (range x)) → ι → ℂ) :=
    Topology.IsInducing.of_comp hcont hG (by
      have : G ∘ w703009.v821038 x = fun φ : w703009 (Algebra.adjoin k (range x)) => fun s => φ.val s :=
        funext w405861
      rw [this]; exact hind)
  exact ⟨⟨⟨w782402, hinj⟩, hclosed⟩, hrange⟩

end w439130.w705092.v746865
