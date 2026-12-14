import P.M82773
set_option autoImplicit false

open MvPolynomial Set

namespace w803620.w023148
variable {k Ω L ι ν σ : Type} [Field k] [Field Ω] [Field L] {O : ValuationSubring L}

theorem v048702 (f : Ω →+* L) (O : ValuationSubring L) : (O.comap f).valuation.IsEquiv (O.valuation.comap f) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => ((O.comap f).valuation_le_one_iff x).trans (O.valuation_le_one_iff (f x)).symm
theorem v482476 {x : L} (x0 : x ≠ 0) (h : x ∈ O) (h' : x⁻¹ ∈ O) : O.valuation x = 1 := by
  rw [← O.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 x0))] at h'
  exact le_antisymm h h'
theorem small {x y : L} (hx : O.valuation x < 1) (hy : y ∈ O) : O.valuation (x * y) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)).trans_lt hx
theorem v485831 {A : Type} [CommRing A] (f : A →+* L) (h : ∀ a, f a ∈ O) {q : Polynomial A} (m : q.Monic) {d z : L}
    (e : q.eval₂ f (d * z) = 0) (hd : O.valuation d = 1) : z ∈ O := by
  obtain ⟨x, hx⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (x := d * z)).1
    ⟨q.map (f.codRestrict O h), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩
  have : O.valuation (d * z) ≤ 1 := (O.valuation_le_one_iff _).2 (hx ▸ x.2)
  rwa [map_mul, hd, one_mul, O.valuation_le_one_iff] at this

section
variable [Algebra k L]
theorem up {A : Type} [CommRing A] [Algebra A L] [FaithfulSMul A L] (E : IntermediateField k L) (h : ∀ a, algebraMap A L a ∈ E) {z : L}
    (hz : IsAlgebraic A z) : IsAlgebraic E z :=
  hz.ringHom_of_comp_eq ((algebraMap A L).codRestrict E h) (RingHom.id L)
    (fun _ _ e => FaithfulSMul.algebraMap_injective A L (congrArg Subtype.val e)) rfl
theorem w382937 [Finite ν] (ξ : ν → L) {Y₀ : Set ν} (i : AlgebraicIndepOn k ξ Y₀) :
    ∃ Y, Y₀ ⊆ Y ∧ AlgebraicIndepOn k ξ Y ∧ ∀ j, IsAlgebraic (Algebra.adjoin k (ξ '' Y)) (ξ j) := by
  obtain ⟨Y, l, m⟩ := _root_.Finite.exists_le_maximal (p := fun Y => AlgebraicIndepOn k ξ Y) i
  refine ⟨Y, l, m.1, fun j => ?_⟩
  by_cases y : j ∈ Y
  · exact isAlgebraic_algebraMap (⟨ξ j, Algebra.subset_adjoin ⟨j, y, rfl⟩⟩ : Algebra.adjoin k (ξ '' Y))
  · by_contra t
    exact y (m.2 ((AlgebraicIndepOn.insert_iff y).2 ⟨m.1, t⟩) (subset_insert _ _) (mem_insert _ _))
theorem v072991 [Finite ν] (ξ : ν → L) (top : IntermediateField.adjoin k (range ξ) = ⊤) :
    ∃ Y : Set ν, IsTranscendenceBasis k fun j : Y => ξ j := by
  obtain ⟨Y, -, i, a⟩ := w382937 (k := k) ξ (Y₀ := ∅) (algebraicIndependent_empty_type_iff.2 (algebraMap k L).injective)
  refine ⟨Y, isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨i, ?_⟩⟩
  rw [← image_eq_range, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  have : IntermediateField.adjoin k (range ξ) ≤ (algebraicClosure (IntermediateField.adjoin k (ξ '' Y)) L).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun j =>
      mem_algebraicClosure_iff.2 (IntermediateField.isAlgebraic_adjoin_iff.2 (a j)))
  exact ⟨fun x => mem_algebraicClosure_iff.1 (this (top ▸ IntermediateField.mem_top))⟩
theorem gen (x : ι → L) : IntermediateField.adjoin k (range fun i =>
    (⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (range x))) = ⊤ := by
  refine IntermediateField.lift_injective _ ?_
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← range_comp]; rfl
theorem w731930 (E : IntermediateField k L) (F : IntermediateField E L) : IsScalarTower k F L ∧ IsScalarTower k E F ∧ IsScalarTower E F L :=
  ⟨.of_algebraMap_eq fun _ => rfl, .of_algebraMap_eq fun _ => rfl, inferInstance⟩
theorem v704198 [Finite ι] {x : ι → L} (top : IntermediateField.adjoin k (range x) = ⊤) : (⊤ : IntermediateField k L).FG :=
  top ▸ IntermediateField.fg_adjoin_of_finite (finite_range x)
theorem lift {S : Type} [Field S] [Algebra k S] (x : ι → L) (w : ι → S) (h : ∀ P : MvPolynomial ι k, aeval w P = 0 ↔ aeval x P = 0) :
    ∃ j : IntermediateField.adjoin k (range x) →ₐ[k] S, ∀ m, w m ∈ range j := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let f : MvPolynomial ι k →ₐ[k] Algebra.adjoin k (range x) := (aeval x).codRestrict _ fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have hf : Function.Surjective f := fun ⟨a, m⟩ => by
    rw [Algebra.adjoin_range_eq_range_aeval] at m
    obtain ⟨P, rfl⟩ := m
    exact ⟨P, rfl⟩
  have ap := AlgHom.liftOfSurjective_apply f hf (aeval w) fun P m => (h P).2 (congrArg Subtype.val m)
  have inj : Function.Injective (AlgHom.liftOfSurjective f hf (aeval w) fun P m => (h P).2 (congrArg Subtype.val m)) :=
    (injective_iff_map_eq_zero _).2 fun a z => by
      obtain ⟨P, rfl⟩ := hf a
      exact Subtype.ext ((h P).1 (ap P ▸ z))
  open scoped IntermediateField.algebraAdjoinAdjoin in
  exact ⟨IsFractionRing.liftAlgHom inj, fun m => ⟨algebraMap _ _ (f (X m)), by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]; exact (ap _).trans (aeval_X _ _)⟩⟩
theorem rel (x : σ → L) {z : L} (h : IsAlgebraic (Algebra.adjoin k (range x)) z) :
    ∃ (D : MvPolynomial σ k) (q : Polynomial (MvPolynomial σ k)), aeval x D ≠ 0 ∧ q.Monic ∧
      q.eval₂ (aeval x : _ →ₐ[k] L).toRingHom (aeval x D * z) = 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨⟨_, D, rfl⟩, d0, p, m, e⟩ := h.exists_integral_multiple
  obtain ⟨q, rfl, -, w246276⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts _).2
    (Polynomial.map_surjective (aeval x : _ →ₐ[k] L).rangeRestrict.toRingHom (AlgHom.rangeRestrict_surjective _) p)) m
  rw [Polynomial.eval₂_map] at e
  exact ⟨D, q, fun z => d0 (Subtype.ext z), w246276, e⟩
theorem v657442 (c : ι → k) (x : ν → L) (Q : MvPolynomial (ι ⊕ ν) k) :
    aeval x (aeval (Sum.elim (C ∘ c) X) Q : MvPolynomial ν k) = aeval (Sum.elim (algebraMap k L ∘ c) x) Q := by
  rw [comp_aeval_apply]
  exact congrArg (fun y => aeval y Q) (funext fun o => by cases o <;> simp)
theorem v159054 (f : σ → ν) (x : ν → L) (D : MvPolynomial σ k) (q : Polynomial (MvPolynomial σ k)) (j : ν) :
    aeval x (q.eval₂ (rename f : _ →ₐ[k] MvPolynomial ν k).toRingHom (rename f D * X j)) =
      q.eval₂ (aeval (x ∘ f) : _ →ₐ[k] L).toRingHom (aeval (x ∘ f) D * x j) := by
  refine (Polynomial.hom_eval₂ q _ (aeval x : _ →ₐ[k] L).toRingHom _).trans ?_
  congr 1
  · exact RingHom.ext fun P => aeval_rename _ _ _
  · simp [aeval_rename]

variable (hk : ∀ a : k, algebraMap k L a ∈ O)
include hk
theorem v748064 {a : k} (a0 : a ≠ 0) : O.valuation (algebraMap k L a) = 1 :=
  v482476 ((_root_.map_ne_zero _).2 a0) (hk a) (map_inv₀ (algebraMap k L) a ▸ hk _)
theorem w053718 {x : σ → L} (hx : ∀ i, x i ∈ O) (P : MvPolynomial σ k) : aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hx i)
theorem w305471 {x y : σ → L} (hy : ∀ i, y i ∈ O) (h : ∀ i, O.valuation (x i - y i) < 1) (P : MvPolynomial σ k) :
    O.valuation (aeval x P - aeval y P) < 1 := by
  have hx : ∀ i, x i ∈ O := fun i => sub_add_cancel (x i) (y i) ▸ add_mem ((O.valuation_le_one_iff _).1 (h i).le) (hy i)
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, sub_self, map_zero]; exact zero_lt_one
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact O.valuation.map_add_lt hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, show aeval x p * x i - aeval y p * y i =
      (x i - y i) * aeval x p + (aeval x p - aeval y p) * y i by ring]
    exact O.valuation.map_add_lt (small (h i) (w053718 hk hx p)) (small hp (hy i))
theorem w040689 {c : ι → L} {ξ : ν → L} {c' : ι → k} (hc : ∀ i, O.valuation (c i - algebraMap k L (c' i)) < 1) (hξ : ∀ j, ξ j ∈ O)
    (Q : MvPolynomial (ι ⊕ ν) k) : O.valuation (aeval (Sum.elim c ξ) Q) < 1 ↔
      O.valuation (aeval ξ (aeval (Sum.elim (C ∘ c') X) Q : MvPolynomial ν k)) < 1 := by
  have := w305471 hk (x := Sum.elim c ξ) (y := Sum.elim (algebraMap k L ∘ c') ξ) (Sum.forall.2 ⟨fun _ => hk _, hξ⟩)
    (Sum.forall.2 ⟨hc, fun _ => by simp⟩) Q
  rw [v657442]
  exact ⟨fun h => by simpa using O.valuation.map_sub_lt h this, fun h => by simpa using O.valuation.map_add_lt this h⟩
theorem w814753 [IsAlgClosed k] [Finite ν] {c : ι → L} {ξ : ν → L} {c' : ι → k} (hc : ∀ i, O.valuation (c i - algebraMap k L (c' i)) < 1)
    (hξ : ∀ j, ξ j ∈ O) (P : MvPolynomial ν k) (h : ∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim c ξ) Q = 0 →
      aeval (Sum.elim c' x) Q = 0) → aeval x P = 0) : O.valuation (aeval ξ P) < 1 := by
  let 𝔮 := (IsLocalRing.maximalIdeal O).comap ((aeval ξ : _ →ₐ[k] L).toRingHom.codRestrict O (w053718 hk hξ))
  have m : ∀ P, P ∈ 𝔮 ↔ O.valuation (aeval ξ P) < 1 := fun P => O.valuation_lt_one_iff _
  rw [← m, ← IsPrime.vanishingIdeal_zeroLocus (K := k) 𝔮]
  refine fun x hx => h x fun Q hQ => (v657442 c' x Q).symm.trans (hx _ ((m _).2 ((w040689 hk hc hξ Q).1 ?_)))
  rw [hQ, map_zero]; exact zero_lt_one
theorem inj {L' : Type} [Field L'] [Algebra k L'] {ξ : ν → L} {w005195 : ν → L'} (hξ : ∀ j, ξ j ∈ O) (f : σ → ν)
    (al : ∀ j, IsAlgebraic (aeval (w005195 ∘ f) : _ →ₐ[k] L').range (w005195 j))
    (N : ∀ P : MvPolynomial ν k, aeval w005195 P = 0 → O.valuation (aeval ξ P) < 1)
    (U : ∀ Q : MvPolynomial σ k, Q ≠ 0 → O.valuation (aeval (ξ ∘ f) Q) = 1) (P : MvPolynomial ν k)
    (h : O.valuation (aeval ξ P) < 1) : aeval w005195 P = 0 := by
  by_contra w579066
  have a : ∀ P : MvPolynomial ν k, IsAlgebraic (aeval (w005195 ∘ f) : _ →ₐ[k] L').range (aeval w005195 P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact isAlgebraic_algebraMap (algebraMap k (aeval (w005195 ∘ f) : _ →ₐ[k] L').range a)
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (al i)
  obtain ⟨t, mt, ⟨_, Q, rfl⟩, w575353, e⟩ := (a P).exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero w579066)
  obtain ⟨T, rfl⟩ : t ∈ (aeval w005195 : _ →ₐ[k] L').range := Algebra.adjoin_induction (fun x hx => ⟨P, hx.symm⟩)
    (fun ⟨_, Q, e⟩ => ⟨rename f Q, (aeval_rename _ _ _).trans e⟩) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) mt
  have := N (P * T - rename f Q) (by rw [map_sub, map_mul, aeval_rename]; exact sub_eq_zero.2 e)
  rw [map_sub, map_mul, aeval_rename] at this
  refine absurd (U Q fun z => w575353 (Subtype.ext (by rw [z]; exact map_zero _))) (ne_of_lt ?_)
  simpa using O.valuation.map_sub_lt (small h (w053718 hk hξ T)) this
theorem v952861 {S : Type} [Field S] [Algebra k S] (φ : O →+* S) (hc : ∀ c : k, φ ⟨algebraMap k L c, hk c⟩ = algebraMap k S c)
    (η : σ → L) (h : ∀ m, η m ∈ O) (P : MvPolynomial σ k) : aeval (fun m => φ ⟨η m, h m⟩) P = φ ⟨aeval η P, w053718 hk h P⟩ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, hc]
  | add p q hp hq => rw [map_add, hp, hq, ← map_add]; exact congrArg φ (Subtype.ext (map_add (aeval η) p q).symm)
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X, ← map_mul]
    exact congrArg φ (Subtype.ext (show aeval η p * η i = aeval η (p * X i) by rw [map_mul, aeval_X]))
theorem v163401 : ∃ (S : Type) (_ : Field S) (_ : Algebra k S) (φ : O →+* S), Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) ∧ ∀ (η : σ → L) (h : ∀ m, η m ∈ O) (P : MvPolynomial σ k),
      aeval (fun m => φ ⟨η m, h m⟩) P = 0 ↔ O.valuation (aeval η P) < 1 := by
  let I : Algebra k (IsLocalRing.ResidueField O) := ((IsLocalRing.residue O).comp ((algebraMap k L).codRestrict O hk)).toAlgebra
  refine ⟨IsLocalRing.ResidueField O, inferInstance, I, IsLocalRing.residue O, IsLocalRing.residue_surjective, inferInstance,
    fun c => ⟨hk c, rfl⟩, fun η h P => ?_⟩
  rw [v952861 hk (IsLocalRing.residue O) (fun _ => rfl), IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]
omit hk
theorem v903378 [IsAlgClosed k] [Finite ι] (c : ι → L) (c' : ι → k) (h : ∀ P : MvPolynomial ι k, aeval c P = 0 → aeval c' P = 0)
    (ne : ∃ i, c i ≠ algebraMap k L (c' i)) : ∃ (A : Subalgebra k L) (a : L), A.FG ∧ a ∈ A ∧ a ≠ 0 ∧ a⁻¹ ∉ A ∧
      ∀ O : ValuationSubring L, (A : Set L) ⊆ O → O.valuation a < 1 → ∀ i, O.valuation (c i - algebraMap k L (c' i)) < 1 := by
  have H := fun P m => h P (congrArg Subtype.val (m : (aeval c : _ →ₐ[k] L).rangeRestrict P = 0))
  obtain ⟨O, l, φ, e, z⟩ := w955610.w593874 (aeval c : _ →ₐ[k] L).range.toSubring
    (AlgHom.liftOfSurjective _ (AlgHom.rangeRestrict_surjective _) (aeval c') H).toRingHom
  have s : ∀ i, O.valuation (c i - algebraMap k L (c' i)) < 1 := fun i => by
    have := (z _).1 ((e _).trans ((AlgHom.liftOfSurjective_apply _ _ _ H (X i - C (c' i))).trans (by simp)))
    have e : aeval c (X i - C (c' i) : MvPolynomial ι k) = c i - algebraMap k L (c' i) := by simp
    exact e ▸ this
  obtain ⟨i₁, n⟩ := ne
  have : Nonempty ι := ⟨i₁⟩
  obtain ⟨i₀, m⟩ := _root_.Finite.exists_max fun i => O.valuation (c i - algebraMap k L (c' i))
  have p := (zero_lt_iff.2 ((Valuation.ne_zero_iff O.valuation).2 (sub_ne_zero.2 n))).trans_le (m i₁)
  have a0 := (Valuation.ne_zero_iff _).1 p.ne'
  have s₀ := s i₀
  generalize c i₀ - algebraMap k L (c' i₀) = a at m p a0 s₀
  have w654381 := (O.valuation_le_one_iff _).1 s₀.le
  refine ⟨Algebra.adjoin k (insert a (range fun i => (c i - algebraMap k L (c' i)) / a)), a,
    Subalgebra.fg_def.2 ⟨_, (finite_range _).insert _, rfl⟩, Algebra.subset_adjoin (mem_insert _ _), a0,
    fun u => s₀.ne (v482476 a0 w654381 (Algebra.adjoin_induction ?_ (fun x => l (Subalgebra.algebraMap_mem _ x)) (fun _ _ _ _ => add_mem)
      (fun _ _ _ _ => mul_mem) u)), fun O' l' s' i => ?_⟩
  · have := small s' (l' (Algebra.subset_adjoin (mem_insert_of_mem _ ⟨i, rfl⟩)))
    rwa [mul_div_cancel₀ _ a0] at this
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact w654381
    · rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ p]; exact m i
end

variable [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
theorem w255767 (y : σ → L) (f : ι → Ω) (P : MvPolynomial (σ ⊕ ι) k) : aeval (Sum.elim y (algebraMap Ω L ∘ f)) P =
    aeval y (map (aeval f : _ →ₐ[k] Ω).toRingHom (sumAlgEquiv k σ ι P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem w638629 (a : (⊤ : IntermediateField k Ω).FG) (b : (⊤ : IntermediateField Ω L).FG) : (⊤ : IntermediateField k L).FG := by
  rw [IntermediateField.fg_top_iff] at *
  exact Algebra.EssFiniteType.comp k Ω L
theorem w654096 (a : (⊤ : IntermediateField k L).FG) : (⊤ : IntermediateField Ω L).FG := by
  rw [IntermediateField.fg_top_iff] at *
  exact Algebra.EssFiniteType.of_comp k Ω L
theorem v784864 {w : σ → L} (hw : IsTranscendenceBasis k w) (E : IntermediateField Ω L) (h : ∀ o, w o ∈ E) : Algebra.IsAlgebraic E L :=
  ⟨fun x => up E (fun a => (IntermediateField.adjoin_le_iff (T := E.restrictScalars k)).2 (range_subset_iff.2 h) a.2)
    (hw.isAlgebraic_field.isAlgebraic x)⟩
theorem v042171 {t : ι → Ω} {y : σ → L} (ht : IsTranscendenceBasis k t) (hy : IsTranscendenceBasis Ω y) :
    IsTranscendenceBasis k (Sum.elim (algebraMap Ω L ∘ t) y) := by
  convert (isTranscendenceBasis_equiv (Equiv.sumComm ι σ)).2 (ht.sumElim_comp hy) using 1
  funext o; cases o <;> rfl

variable [IsAlgClosed k] [Finite ν]
theorem v537254 (c : ι → Ω) (top : IntermediateField.adjoin k (range c) = ⊤) (ξ : ν → L) (f : σ → ν) (ind : AlgebraicIndependent Ω (ξ ∘ f))
    (al : ∀ j, IsAlgebraic (Algebra.adjoin Ω (range (ξ ∘ f))) (ξ j)) : ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧
    ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (w005195 : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') w005195) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval w005195 P = 0 → aeval x P = 0) →
      ∀ w848696 : ValuationSubring Ω, (∀ a : k, algebraMap k Ω a ∈ w848696) → (∀ i, w848696.valuation (c i - algebraMap k Ω (c' i)) < 1) →
        ∃ O : ValuationSubring L, O.comap (algebraMap Ω L) = w848696 ∧ (∀ j, ξ j ∈ O) ∧
          (∀ P : MvPolynomial ν k, O.valuation (aeval ξ P) < 1 ↔ aeval w005195 P = 0) ∧
          ∀ (τ : Type) (t : τ → Ω), (∀ Q : MvPolynomial τ k, Q ≠ 0 → w848696.valuation (aeval t Q) = 1) →
            ∀ P : MvPolynomial (σ ⊕ τ) k, P ≠ 0 → O.valuation (aeval (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ t)) P) = 1 := by
  have := Fintype.ofFinite ν
  have w976298 : ∀ a, algebraMap Ω L a ∈ IntermediateField.adjoin k (range (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ c))) := fun a => by
    have : IntermediateField.adjoin k (range c) ≤ (IntermediateField.adjoin k (range (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ c)))).comap
        (IsScalarTower.toAlgHom k Ω L) := IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun i =>
      IntermediateField.subset_adjoin k (range (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ c))) ⟨.inr i, rfl⟩)
    exact this (x := a) (top ▸ IntermediateField.mem_top)
  have hA : ∀ a ∈ Algebra.adjoin Ω (range (ξ ∘ f)), a ∈ IntermediateField.adjoin k (range (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ c))) :=
    fun a m => by
      refine Algebra.adjoin_induction ?_ w976298 (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) m
      rintro _ ⟨i, h⟩
      exact IntermediateField.subset_adjoin k _ ⟨.inl i, h⟩
  choose D q w109557 w246276 e using fun j => rel (k := k) (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ c)) (z := ξ j)
    (IntermediateField.isAlgebraic_adjoin_iff.1 (up (A := Algebra.adjoin Ω (range (ξ ∘ f))) _ (fun a => hA a a.2) (al j)))
  have : ∀ j, ∃ α, aeval c ((sumAlgEquiv k σ ι (D j)).coeff α) ≠ 0 := fun j => not_forall.1 fun z => w109557 j (by
    rw [w255767, show map (aeval c : _ →ₐ[k] Ω).toRingHom (sumAlgEquiv k σ ι (D j)) = 0 from
      MvPolynomial.ext _ _ fun α => by rw [coeff_map]; exact z α, map_zero])
  choose α hα using this
  refine ⟨∏ j, (sumAlgEquiv k σ ι (D j)).coeff (α j), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hα j,
    fun c' L' _ _ w005195 s0 spec w715738 w848696 k₀ c₀ => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at s0
  obtain ⟨O, rfl, G⟩ := w955610.w776436 w848696 _ ind
  have v := v048702 (algebraMap Ω L) O
  have hk : ∀ a : k, algebraMap k L a ∈ O := fun a => IsScalarTower.algebraMap_apply k Ω L a ▸ k₀ a
  have hc : ∀ i, O.valuation ((algebraMap Ω L ∘ c) i - algebraMap k L (c' i)) < 1 := fun i => by
    have := v.lt_one_iff_lt_one.1 (c₀ i)
    rwa [Valuation.comap_apply, map_sub, ← IsScalarTower.algebraMap_apply] at this
  have w752463 : ∀ i, c i ∈ O.comap (algebraMap Ω L) := fun i =>
    sub_add_cancel (c i) _ ▸ add_mem ((ValuationSubring.valuation_le_one_iff _ _).1 (c₀ i).le) (k₀ _)
  have g1 : ∀ {A : Type} [CommRing A] (γ : A →+* Ω) (P : MvPolynomial σ A) β, (∀ a, γ a ∈ O.comap (algebraMap Ω L)) →
      (O.comap (algebraMap Ω L)).valuation (γ (P.coeff β)) = 1 → O.valuation (aeval (ξ ∘ f) (map γ P)) = 1 := fun γ P β a b => by
    rw [G]
    refine le_antisymm (Finset.sup_le fun β _ => (O.valuation_le_one_iff _).2 (coeff_map γ P β ▸ a _)) ?_
    rw [← coeff_map] at b
    exact (v.eq_one_iff_eq_one.1 b).ge.trans (Finset.le_sup (f := fun β => O.valuation (algebraMap Ω L ((map γ P).coeff β)))
      (mem_support_iff.2 fun z => zero_ne_one (by rwa [z, map_zero] at b)))
  have U : ∀ Q : MvPolynomial σ k, Q ≠ 0 → O.valuation (aeval (ξ ∘ f) Q) = 1 := fun Q q0 => by
    obtain ⟨β, h⟩ := ne_zero_iff.1 q0
    rw [← aeval_map_algebraMap Ω]
    exact g1 _ Q β k₀ (v748064 k₀ h)
  have w653931 : ∀ j, O.valuation (aeval (Sum.elim (ξ ∘ f) (algebraMap Ω L ∘ c)) (D j)) = 1 := fun j => by
    rw [w255767]
    refine g1 _ _ (α j) (w053718 k₀ w752463) ?_
    have a := w305471 k₀ (x := c) (y := algebraMap k Ω ∘ c') (fun _ => k₀ _) c₀ ((sumAlgEquiv k σ ι (D j)).coeff (α j))
    have b := v748064 k₀ (s0 j (Finset.mem_univ _))
    rw [aeval_algebraMap_apply, ← b] at a
    exact (Valuation.map_eq_of_sub_lt _ a).trans b
  have hξ : ∀ j, ξ j ∈ O := fun j => v485831 _ (w053718 hk (Sum.forall.2 ⟨fun i => (O.valuation_le_one_iff _).1 (by
    simpa using (U (X i) (X_ne_zero i)).le), w752463⟩)) (w246276 j) (e j) (w653931 j)
  have N : ∀ P : MvPolynomial ν k, aeval w005195 P = 0 → O.valuation (aeval ξ P) < 1 := fun P z =>
    w814753 hk hc hξ P fun x hx => w715738 x hx P z
  have cp : ∀ {M : Type} (a : ι → M) (b : ν → M), Sum.elim a b ∘ Sum.elim (.inr ∘ f) .inl = Sum.elim (b ∘ f) a := fun a b =>
    funext fun o => by cases o <;> rfl
  refine ⟨O, rfl, hξ, fun P => ⟨inj hk hξ f (fun j => ?_) N U P, N P⟩, fun τ t ht P p0 => ?_⟩
  · have e' := spec _ ((v159054 (Sum.elim (.inr ∘ f) .inl) _ (D j) (q j) (.inr j)).trans (by rw [cp]; exact e j))
    rw [v159054, cp] at e'
    have d0 : aeval (Sum.elim (w005195 ∘ f) (algebraMap k L' ∘ c')) (D j) ≠ 0 := fun z => by
      have := (w040689 hk hc hξ (rename (Sum.elim (.inr ∘ f) .inl) (D j))).2 (N _ (by rwa [v657442, aeval_rename, cp]))
      rw [aeval_rename, cp] at this
      exact this.ne (w653931 j)
    have m : ∀ b : MvPolynomial (σ ⊕ ι) k, aeval (Sum.elim (w005195 ∘ f) (algebraMap k L' ∘ c')) b ∈ (aeval (w005195 ∘ f) : _ →ₐ[k] L').range :=
      fun b => ⟨_, (w255767 (Ω := k) _ _ b).symm⟩
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero d0) (isAlgebraic_algebraMap (⟨_, m _⟩ : AlgHom.range _))
      (IsIntegral.isAlgebraic ⟨(q j).map (AlgHom.codRestrict _ _ m).toRingHom, (w246276 j).map _, ?_⟩)
    rw [Polynomial.eval₂_map]
    exact e'
  · obtain ⟨β, h⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv k σ τ).injective).2 p0)
    rw [w255767]
    refine g1 _ _ β (w053718 k₀ fun i => (ValuationSubring.valuation_le_one_iff _ _).1 ?_) (ht _ h)
    simpa using (ht (X i) (X_ne_zero i)).le

omit [IsAlgClosed k] [Finite ν] [IsScalarTower k Ω L] [Algebra Ω L] in
theorem w121142 {τ : Type} {w848696 : ValuationSubring Ω} (φ : Ω → L) (y : ν → L) (g : σ → ν) (w583643 : Function.Injective g) (t : τ → Ω) (i : τ)
    (U : (∀ Q : MvPolynomial {j // j ≠ i} k, Q ≠ 0 → w848696.valuation (aeval (t ∘ Subtype.val) Q) = 1) →
      ∀ P : MvPolynomial (ν ⊕ {j // j ≠ i}) k, P ≠ 0 → O.valuation (aeval (Sum.elim y (φ ∘ t ∘ Subtype.val)) P) = 1)
    (ht : ∀ Q : MvPolynomial τ k, Q ≠ 0 → i ∉ Q.vars → w848696.valuation (aeval t Q) = 1) (P : MvPolynomial (τ ⊕ σ) k) (p0 : P ≠ 0)
    (n : .inl i ∉ P.vars) : O.valuation (aeval (Sum.elim (φ ∘ t) (y ∘ g)) P) = 1 := by
  classical
  obtain ⟨P₁, rfl⟩ := exists_rename_eq_of_vars_subset_range P (Sum.swap ∘ Sum.map id (Subtype.val : {j // j ≠ i} → τ))
    (Sum.swap_leftInverse.injective.comp (Function.injective_id.sumMap Subtype.val_injective)) (by
      rintro (j | j) hj
      exacts [⟨.inr ⟨j, fun z => n (z ▸ hj)⟩, rfl⟩, ⟨.inl j, rfl⟩])
  have := U (fun Q q0 => by
    rw [← aeval_rename]
    refine ht _ ((map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).2 q0) fun m => ?_
    obtain ⟨j, -, z⟩ := mem_vars_rename _ _ m
    exact j.2 z) (rename (Sum.map g id) P₁) ((map_ne_zero_iff _ (rename_injective _ (w583643.sumMap Function.injective_id))).2
        fun z => p0 (by rw [z, map_zero]))
  have e : Sum.elim (φ ∘ t) (y ∘ g) ∘ Sum.swap ∘ Sum.map id (Subtype.val : {j // j ≠ i} → τ) =
      Sum.elim y (φ ∘ t ∘ Subtype.val) ∘ Sum.map g id := funext fun o => by cases o <;> rfl
  rw [aeval_rename] at this
  rw [aeval_rename, e, this]

theorem pre {R μ : Type} [Field R] [Finite μ] [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L]
    (c : ι → Ω) (top : IntermediateField.adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) (b : σ → μ) (ind : AlgebraicIndependent Ω (η ∘ b)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (w005195 : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') w005195) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval w005195 P = 0 → aeval x P = 0) →
      (∀ P : MvPolynomial ι k, aeval c P = 0 → aeval c' P = 0) ∧
      ((∀ i, c i = algebraMap k Ω (c' i)) → ∀ P : MvPolynomial μ k, aeval η P = 0 ↔ aeval (w005195 ∘ e) P = 0) ∧
      ∀ w848696 : ValuationSubring Ω, (∀ a : k, algebraMap k Ω a ∈ w848696) → (∀ i, w848696.valuation (c i - algebraMap k Ω (c' i)) < 1) →
        ∃ O : ValuationSubring R, (∀ a, w848696.valuation a < 1 → O.valuation (algebraMap Ω R a) < 1) ∧ (∀ m, η m ∈ O) ∧
          (∀ P : MvPolynomial μ k, O.valuation (aeval η P) < 1 ↔ aeval (w005195 ∘ e) P = 0) ∧
          ∀ (τ : Type) (t : τ → Ω) (i : τ), (∀ Q : MvPolynomial τ k, Q ≠ 0 → i ∉ Q.vars → w848696.valuation (aeval t Q) = 1) →
            ∀ P : MvPolynomial (τ ⊕ σ) k, P ≠ 0 → .inl i ∉ P.vars →
              O.valuation (aeval (Sum.elim (algebraMap Ω R ∘ t) (η ∘ b)) P) = 1 := by
  classical
  have i0 : AlgebraicIndependent Ω (ξ ∘ e ∘ b) := by
    convert ind.map' (f := IsScalarTower.toAlgHom Ω R L) (algebraMap R L).injective using 1
    exact funext fun j => (hη _).symm
  obtain ⟨Y, l, w674330, al⟩ := w382937 (k := Ω) ξ (Y₀ := range (e ∘ b)) (by
    convert i0.comp _ (rangeSplitting_injective (e ∘ b)) using 1
    exact funext fun j => (congrArg ξ (apply_rangeSplitting (e ∘ b) j)).symm)
  rw [image_eq_range] at al
  obtain ⟨s, s0, h⟩ := v537254 c top ξ (Subtype.val : Y → ν) w674330 al
  have ev : ∀ P : MvPolynomial μ k, algebraMap R L (aeval η P) = aeval ξ (rename e P) := fun P => by
    rw [aeval_rename, ← aeval_algebraMap_apply, show algebraMap R L ∘ η = ξ ∘ e from funext hη]
  refine ⟨s, s0, fun c' L' _ _ w005195 s1 spec w715738 => ⟨fun P z => ?_, fun eq P => ?_, fun w848696 k₀ c₀ => ?_⟩⟩
  · have := spec (rename .inl P) (by rw [aeval_rename, Sum.elim_comp_inl, aeval_algebraMap_apply, z, map_zero])
    rwa [aeval_rename, Sum.elim_comp_inl, aeval_algebraMap_apply, _root_.map_eq_zero] at this
  · rw [← _root_.map_eq_zero (algebraMap R L), ev, ← aeval_rename]
    generalize rename e P = Q
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := spec (rename .inr Q) (by rwa [aeval_rename, Sum.elim_comp_inr])
      rwa [aeval_rename, Sum.elim_comp_inr] at this
    by_contra n
    exact (w814753 (O := ⊤) (fun _ => ValuationSubring.mem_top _) (c := algebraMap Ω L ∘ c) (c' := c') (fun i => by
      simp [eq i, ← IsScalarTower.algebraMap_apply]) (fun _ => ValuationSubring.mem_top _) _ fun x hx => w715738 x hx _ z).ne
        (v482476 n (ValuationSubring.mem_top _) (ValuationSubring.mem_top _))
  obtain ⟨O, rfl, hξ, N, U⟩ := h c' L' w005195 s1 spec w715738 w848696 k₀ c₀
  have v := v048702 (algebraMap R L) O
  refine ⟨O.comap (algebraMap R L), fun a ha => v.lt_one_iff_lt_one.2 ?_, fun m => (hη m ▸ hξ (e m) : algebraMap R L (η m) ∈ O),
    fun P => v.lt_one_iff_lt_one.trans ?_, fun τ t i ht P p0 n => v.eq_one_iff_eq_one.2 ?_⟩
  · rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
    exact (v048702 (algebraMap Ω L) O).lt_one_iff_lt_one.1 ha
  · rw [Valuation.comap_apply, ev, N, aeval_rename]
  have w842588 : Function.Injective fun j => (⟨e (b j), l ⟨j, rfl⟩⟩ : Y) := fun j j' z => i0.injective (congrArg (fun y : Y => ξ y) z)
  have e₁ : algebraMap R L ∘ Sum.elim (algebraMap Ω R ∘ t) (η ∘ b) =
      Sum.elim (algebraMap Ω L ∘ t) ((ξ ∘ Subtype.val) ∘ fun j => (⟨e (b j), l ⟨j, rfl⟩⟩ : Y)) := funext fun o => by
    cases o
    exacts [(IsScalarTower.algebraMap_apply Ω R L _).symm, hη _]
  rw [Valuation.comap_apply, ← aeval_algebraMap_apply, e₁]
  exact w121142 _ _ _ w842588 t i (U _ _) ht P p0 n

end w803620.w023148
