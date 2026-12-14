import P.M43846

set_option autoImplicit false

noncomputable section

open MvPolynomial Set IntermediateField NumberField IsDedekindDomain w675311.w785506

namespace w675311.B.w424436
variable {N m : ℕ} {K Ω R R₂ : Type} [Field K] [Field Ω] [Field R] [Field R₂] [Algebra K R] [Algebra K R₂] {I : Ideal (MvPolynomial (Fin N) K)} {x : Fin N → R} {l : Fin N}
theorem v081207 {f : MvPolynomial (Fin N) K} (h : f.IsHomogeneous m) (c : R) (x : Fin N → R) : aeval (c • x) f = c ^ m * aeval x f := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α q => ?_
  have : ∑ j, α j = m := by rw [← h (mem_support_iff.1 q), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w225675 (h : w199692 I x) (n : x l ≠ 0) : w199692 I ((x l)⁻¹ • x) ∧ ((x l)⁻¹ • x) l = 1 :=
  ⟨⟨fun f m q => by rw [v081207 q, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero n)), h.1 f m q],
    by simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero n)] using h.2⟩, inv_mul_cancel₀ n⟩
theorem v754230 (h : adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : adjoin K (range x) = ⊤ :=
  top_unique (h.ge.trans (adjoin_le_iff.2 fun _ ⟨i, j, e⟩ => e ▸ div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)))
theorem w425014 (e : x l = 1) (h : adjoin K (range x) = ⊤) : adjoin K {w | ∃ i j, w = x i / x j} = ⊤ :=
  top_unique (h.ge.trans (adjoin.mono K _ _ fun _ ⟨i, q⟩ => ⟨i, l, by rw [e, div_one, q]⟩))
theorem v362421 (l : Fin N) (f : MvPolynomial (Fin N) K) (d : f.totalDegree ≤ m) : ∃ F : MvPolynomial (Fin N) K, F.IsHomogeneous m ∧
    ∀ (R : Type) [Field R] [Algebra K R] (y : Fin N → R), y l = 1 → aeval y F = aeval y f := by
  refine ⟨∑ k ∈ Finset.range (f.totalDegree + 1), homogeneousComponent k f * X l ^ (m - k), IsHomogeneous.sum _ _ _ fun k q => ?_, fun R _ _ y e => ?_⟩
  · have := (homogeneousComponent_isHomogeneous k f).mul (isHomogeneous_X_pow l (m - k))
    rwa [Nat.add_sub_cancel' ((Nat.lt_succ_iff.1 (Finset.mem_range.1 q)).trans d)] at this
  · simp only [map_sum, map_mul, map_pow, aeval_X, e, one_pow, mul_one]
    rw [← map_sum, sum_homogeneousComponent]
theorem w497739 {z : Fin N → R₂} (h : ∀ f : MvPolynomial (Fin N) K, aeval x f = 0 ↔ aeval z f = 0) (t : adjoin K (range x) = ⊤) (t' : adjoin K (range z) = ⊤) : Nonempty (R ≃ₐ[K] R₂) := by
  let μ : MvPolynomial (Fin N) K →ₐ[K] R := aeval x
  have : IsFractionRing μ.range R := .of_field _ _ fun w => ((mem_adjoin_range_iff K x w).1 (t.ge trivial)).elim fun r q => q.elim fun s e => ⟨⟨_, r, rfl⟩, ⟨_, s, rfl⟩, e⟩
  let g := AlgHom.liftOfSurjective μ.rangeRestrict μ.rangeRestrict_surjective (aeval z) fun f q => (h f).1 (congrArg Subtype.val q)
  have e : ∀ f, g (μ.rangeRestrict f) = aeval z f := AlgHom.liftOfSurjective_apply _ _ _ _
  have i : Function.Injective g := (injective_iff_map_eq_zero g).2 (μ.rangeRestrict_surjective.forall.2 fun f q => Subtype.ext ((h f).2 ((e f).symm.trans q)))
  let φ : R →ₐ[K] R₂ := IsFractionRing.liftAlgHom i
  have q : ∀ f, φ (μ f) = aeval z f := fun f => (IsFractionRing.lift_algebraMap i (μ.rangeRestrict f)).trans (e f)
  refine ⟨.ofBijective φ ⟨φ.toRingHom.injective, fun w => ?_⟩⟩
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff K z w).1 (t'.ge trivial)
  exact ⟨μ r / μ s, by rw [map_div₀, q, q]⟩
theorem v939934 {z : Fin N → R₂} (h : w199692 I x) (h' : w199692 I z) : Nonempty (R ≃ₐ[K] R₂) := by
  have a : ∀ i, x i = 0 ↔ z i = 0 := fun i => by simpa only [aeval_X] using (h.1 _ 1 (isHomogeneous_X K i)).symm.trans (h'.1 _ 1 (isHomogeneous_X K i))
  rcases eq_or_ne x 0 with rfl | n
  · obtain rfl : z = 0 := _root_.funext fun i => (a i).1 rfl
    exact w497739 (fun f => by rw [aeval_zero, aeval_zero, map_eq_zero (algebraMap K R), map_eq_zero (algebraMap K R₂)]) (v754230 h.2) (v754230 h'.2)
  obtain ⟨l, n⟩ := Function.ne_iff.1 n
  obtain ⟨u, e⟩ := w225675 h n
  obtain ⟨u', e'⟩ := w225675 h' (mt (a l).2 n)
  refine w497739 (fun f => ?_) (v754230 u.2) (v754230 u'.2)
  obtain ⟨F, q, v⟩ := v362421 l f le_rfl
  rw [← v _ _ e, ← v _ _ e', ← u.1 F _ q, u'.1 F _ q]
theorem v159054 (φ : R ≃ₐ[K] R₂) (h : w199692 I x) (e : x l = 1) : w199692 I (fun i => φ (x i)) ∧ φ (x l) = 1 := by
  have e' : φ (x l) = 1 := by rw [e, map_one]
  have q : ∀ f : MvPolynomial (Fin N) K, φ (aeval x f) = aeval (fun i => φ (x i)) f := comp_aeval_apply x φ.toAlgHom
  refine ⟨⟨fun f m p => by rw [h.1 f m p, ← q, map_eq_zero φ], w425014 e' (top_unique fun w _ => ?_)⟩, e'⟩
  obtain ⟨r, s, p⟩ := (mem_adjoin_range_iff K x (φ.symm w)).1 ((v754230 h.2).ge trivial)
  exact (mem_adjoin_range_iff K _ w).2 ⟨r, s, by rw [← q, ← q, ← map_div₀, ← p, φ.apply_symm_apply]⟩
variable [Algebra K Ω]
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem v888293 (I : Ideal (MvPolynomial (Fin N) K)) : (I.map (map (algebraMap K Ω))).comap (map (algebraMap K Ω)) = I :=
  have : Module.FaithfullyFlat (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) Ω) :=
    .of_linearEquiv _ _ (Algebra.IsPushout.equiv K (MvPolynomial (Fin N) K) Ω (MvPolynomial (Fin N) Ω)).symm.toLinearEquiv
  Ideal.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial (Fin N) Ω) I
variable [Algebra Ω R] [IsScalarTower K Ω R] (h : w199692 (I.map (map (algebraMap K Ω))) x) (e : x l = 1)
include h e
theorem w807418 {W : IntermediateField K R} (w : W = adjoin K (range x)) : ∃ y : Fin N → W, w199692 I y := by
  subst w
  obtain ⟨y, v⟩ : ∃ y : Fin N → adjoin K (range x), (fun i => (y i : R)) = x := ⟨fun i => ⟨x i, subset_adjoin K _ ⟨i, rfl⟩⟩, rfl⟩
  have q : ∀ f : MvPolynomial (Fin N) K, (aeval y f).1 = aeval x f := fun f => (comp_aeval_apply y (adjoin K (range x)).val f).trans (congrArg (aeval · f) v)
  refine ⟨y, fun f m p => ?_, w425014 (l := l) (Subtype.ext ((congrFun v l).trans e)) (top_unique fun w _ => ?_)⟩
  · rw [← v888293 (Ω := Ω) I, Ideal.mem_comap, h.1 _ m (p.map _), aeval_map_algebraMap, ← q, ZeroMemClass.coe_eq_zero]
  obtain ⟨r, s, p⟩ := (mem_adjoin_range_iff K x w).1 w.2
  exact (mem_adjoin_range_iff K y w).2 ⟨r, s, Subtype.ext (by rw [p, ← q, ← q]; rfl)⟩
theorem w281695 [IsGalois K Ω] [IsAlgClosed Ω] (a : adjoin K (range x)) (p : IsAlgebraic K a) : a ∈ (⊥ : IntermediateField K (adjoin K (range x))) := by
  obtain ⟨c, hc⟩ : ∃ c, algebraMap Ω R c = a := minpoly.mem_range_of_degree_eq_one Ω a.1 (IsAlgClosed.degree_eq_one_of_irreducible Ω
    (minpoly.irreducible (p.isIntegral.map (adjoin K (range x)).val).tower_top))
  obtain ⟨r, s, q⟩ := (mem_adjoin_range_iff K x a).1 a.2
  obtain ⟨F, f, u⟩ := v362421 l r (le_max_left _ s.totalDegree)
  obtain ⟨G, g, v⟩ := v362421 l s (le_max_right r.totalDegree _)
  rw [← u _ _ e, ← v _ _ e, ← hc] at q
  have k : ∀ c : Ω, map (algebraMap K Ω) F - C c * map (algebraMap K Ω) G ∈ I.map (map (algebraMap K Ω)) ↔ aeval x F = algebraMap Ω R c * aeval x G := fun c => by
    rw [h.1 _ _ ((f.map _).sub ((g.map _).C_mul c)), map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, sub_eq_zero]
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) c).2 fun σ => by
    by_cases z : aeval x G = 0
    · rw [z, div_zero, map_eq_zero] at q
      rw [q, map_zero]
    have y : ∀ P : MvPolynomial (Fin N) K, map (σ : Ω →+* Ω) (map (algebraMap K Ω) P) = map (algebraMap K Ω) P := fun P => by
      rw [MvPolynomial.map_map, show (σ : Ω →+* Ω).comp (algebraMap K Ω) = algebraMap K Ω from RingHom.ext σ.commutes]
    have t := Ideal.mem_map_of_mem (map (σ : Ω →+* Ω)) ((k c).2 ((div_eq_iff z).1 q.symm))
    rw [Ideal.map_map, show (map (σ : Ω →+* Ω)).comp (map (algebraMap K Ω)) = map (algebraMap K Ω) from RingHom.ext y, map_sub, map_mul, y, y, map_C, k, ← div_eq_iff z, ← q] at t
    exact (algebraMap Ω R).injective t.symm
  exact ⟨b, Subtype.ext ((IsScalarTower.algebraMap_apply K Ω R b).trans hc)⟩
omit e in
theorem w504903 : adjoin Ω (adjoin K (range x) : Set R) = ⊤ := top_unique ((v754230 h.2).ge.trans (adjoin.mono Ω _ _ (subset_adjoin K _)))
omit h e
theorem v791575 [CharZero K] (O : ValuationSubring Ω) (n : m ≠ 0) (h : algebraMap K Ω (m : K)⁻¹ ∈ O) : O.valuation (m : Ω) = 1 := by
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [map_inv₀, map_natCast, ← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (Nat.cast_ne_zero.2 n)))] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O m)).antisymm h
theorem w511153 {α β : Type} {p : α → Prop} {q : α → β → Prop} {r : α → α → Prop} {T : Set β} (f : T.Finite) (h : ∀ a, p a → ∃ b ∈ T, q a b)
    (k : ∀ b, ∀ a₀, p a₀ → q a₀ b → ∃ s : Finset α, ∀ a, p a → q a b → ∃ a' ∈ s, r a a') : ∃ s : Finset α, ∀ a, p a → ∃ a' ∈ s, r a a' := by
  classical
  have : ∀ b, ∃ s : Finset α, ∀ a, p a → q a b → ∃ a' ∈ s, r a a' := fun b => by_contra fun n => n ⟨∅, fun a u v => (n (k b a u v)).elim⟩
  choose s hs using this
  refine ⟨f.toFinset.biUnion s, fun a u => ?_⟩
  obtain ⟨b, m, v⟩ := h a u
  exact (hs b a u v).imp fun a' w => ⟨Finset.mem_biUnion.2 ⟨b, f.mem_toFinset.2 m, w.1⟩, w.2⟩
end w675311.B.w424436
