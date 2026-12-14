import P.M06471

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.W
open LieAlgebra LieModule Polynomial Matrix
open Module (End)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K L M κ : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M] {H : LieSubalgebra K L} [Fintype κ]

abbrev v116123 (c : ℕ) : ℤ[X] := ∏ i ∈ Finset.Icc (-c : ℤ) c, (X - C i)

omit [CharZero K] [FiniteDimensional K L] in
theorem w506135 (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) : H.IsCartanSubalgebra :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  ⟨inferInstance, le_antisymm (fun y m => a' y fun x k => a x k _ ((H.mem_normalizer_iff' y).1 m x k)) H.le_normalizer⟩

theorem v588094 (D : κ → End K M) (cm : ∀ i j, Commute (D i) (D j)) (z : ∀ i, ∃ c, aeval (D i) (v116123 c) = 0) {G : M → Prop}
    (g : ∀ i (q : ℚ) m, G m → G (m - (q : K) • D i m)) {m} (a : G m) : ∃ m, G m ∧ ∀ i, D i m = 0 := by
  classical
  refine (Finset.induction (motive := fun s => ∃ m, G m ∧ ∀ i ∈ s, D i m = 0) ⟨m, a, by simp⟩
    (fun j s _ ⟨m, a⟩ => ?_) .univ).imp fun _ a => ⟨a.1, fun i => a.2 i (Finset.mem_univ i)⟩
  obtain ⟨c, z⟩ := z j
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d, (G d ∧ ∀ i ∈ s, D i d = 0) ∧ ∃ u : K, d = u • aeval (D j) (∏ i ∈ t, (X - C i)) m :=
    Finset.induction (fun _ => ⟨m, a, 1, by simp⟩) fun i t w706241 ih i0 => by
      obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
      refine ⟨_, ⟨g j (i : ℚ)⁻¹ d d1, fun l p => ?_⟩, -(i : K)⁻¹ * u, ?_⟩
      · rw [map_sub, map_smul, ← End.mul_apply, cm l j, End.mul_apply, d2 l p, map_zero, smul_zero, sub_zero]
      · rw [Finset.prod_insert w706241, map_mul, map_sub, aeval_X, aeval_C, End.mul_apply, mul_smul, ← map_smul _ u, ← e,
          LinearMap.sub_apply, eq_intCast, End.intCast_apply, ← Int.cast_smul_eq_zsmul K, neg_smul, smul_sub, neg_sub,
          inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t)), Rat.cast_inv, Rat.cast_intCast]
  obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := key _ ((Finset.Icc (-c : ℤ) c).notMem_erase 0)
  rw [v116123, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, aeval_X] at z
  exact ⟨d, d1, Finset.forall_mem_insert _ _ _ |>.2 ⟨by rw [e, map_smul, ← End.mul_apply, z, LinearMap.zero_apply, smul_zero], d2⟩⟩

theorem w105234 [IsKilling K L] {A : Type} [LieRing A] [LieAlgebra K A] (σ : L →ₗ⁅K⁆ A) {s : L} (h : ∀ x, σ ⁅s, x⁆ = 0) :
    σ s = 0 := by
  obtain ⟨z, w617143, w020316⟩ := w011594 (LieAlgebra.ad K L) (le_sup_right (a := K ∙ s) (b := σ.ker.toSubmodule))
    (fun x => show _ ≤ σ.ker.toSubmodule.comap (LieAlgebra.ad K L x) from sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (show ⁅x, s⁆ ∈ σ.ker by rw [LieHom.mem_ker, ← lie_skew, map_neg, h, neg_zero])) fun _ => σ.ker.lie_mem)
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  rw [w297028.1 ‹_› z fun y => by rw [← lie_skew, show ⁅_, z⁆ = 0 from w617143 _, neg_zero], sub_zero] at w020316
  exact LieHom.mem_ker.1 w020316

variable [IsAlgClosed K] [IsKilling K L]
variable (H) in
theorem v072991 [H.IsCartanSubalgebra] : ∃ (κ : Type) (_ : Fintype κ), Nonempty (Basis κ H) :=
  have : IsAddTorsionFree L := .of_isTorsionFree K L
  ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩

variable (b : Basis κ H) (ρ : L →ₗ⁅K⁆ End K M)
theorem w692204 {p : Submodule K M} (h : ∀ (w : κ → ℤ) v, (∀ i, ρ (b.h i) v = (w i : K) • v) → v ∈ p) : ⊤ ≤ p := by
  let _ := LieRingModule.compLieHom M ρ
  have := LieModule.compLieHom M ρ
  let V := Submodule.span K {v : M | ∃ w : κ → ℤ, ∀ i, ⁅b.h i, v⁆ = (w i : K) • v}
  let S : LieSubalgebra K L :=
    { carrier := {x | ∀ v ∈ V, ⁅x, v⁆ ∈ V}
      add_mem' := fun {x y} p q v m => (add_lie x y v).symm ▸ add_mem (p v m) (q v m)
      zero_mem' := fun v _ => (zero_lie (L := L) v).symm ▸ zero_mem V
      smul_mem' := fun c x p v m => (smul_lie c x v).symm ▸ V.smul_mem c (p v m)
      lie_mem' := fun {x y} p q v m => (lie_lie x y v).symm ▸ sub_mem (p _ (q v m)) (q _ (p v m)) }
  have k : ∀ x (a : κ → ℤ), (∀ j, ⁅b.h j, x⁆ = a j • x) → x ∈ S := fun x a e => (Submodule.span_le (p := V.comap (ρ x))).2
    fun v ⟨w, q⟩ => Submodule.subset_span ⟨a + w, fun j => show ⁅b.h j, ⁅x, v⁆⁆ = _ • ⁅x, v⁆ by
      rw [leibniz_lie, e, q, ← Int.cast_smul_eq_zsmul K, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_smul]⟩
  obtain ⟨C, c⟩ := (w345583 K L ‹_› M).1 ⟨V, fun {x v} => LieSubalgebra.lieSpan_le.2 (Set.union_subset (Set.range_subset_iff.2
    fun i => k _ _ (b.lie_h_e i)) (Set.range_subset_iff.2 fun i => k _ _ (b.lie_h_f i))) (b.span_ef.ge trivial) v⟩
  obtain rfl : C = ⊥ := by_contra fun n => by
    have := (LieSubmodule.nontrivial_iff_ne_bot K L M).2 n
    have := b.isLieAbelian_cartan
    obtain ⟨χ, _⟩ := exists_nontrivial_weightSpace_of_isSolvable K H C
    obtain ⟨v, v0⟩ := exists_ne (0 : weightSpace C χ)
    replace v0 : v.1.1 ≠ 0 := fun z => v0 (Subtype.ext (Subtype.ext z))
    refine v0 (c.inf_eq_bot.le ⟨Submodule.subset_span ((Classical.skolem (p := fun i (w : ℤ) =>
      ⁅b.h i, v.1.1⁆ = (w : K) • v.1.1)).1 fun i => ?_), v.1.2⟩)
    have a : ⁅b.h i, v.1.1⁆ = χ (b.h' i) • v.1.1 := congrArg Subtype.val ((mem_weightSpace χ _).1 v.2 (b.h' i))
    have t := b.sl2 i
    obtain ⟨m, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => (toEnd K L M (b.e i) ^ m) v.1.1 = 0) v0
      (by_contra fun z => Set.infinite_of_injective_forall_mem (f := fun m : ℕ => χ (b.h' i) + 2 * m)
        (fun i j u => by simpa using u) (fun m => End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2
          (t.lie_h_pow_toEnd_e a m), fun u => z ⟨m, u⟩⟩) (toEnd K L M (b.h i)).finite_hasEigenvalue)
    obtain ⟨N, u⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t)
      ⟨p, t.lie_h_pow_toEnd_e a m, (IsSl2Triple.lie_e_pow_toEnd_e m).trans q⟩
    exact ⟨N - 2 * m, a.trans (congrArg (· • _) (by push_cast; linear_combination u))⟩
  exact fun v _ => (show V ≤ p from Submodule.span_le.2 fun v ⟨w, q⟩ => h w v q) ((eq_top_of_isCompl_bot c).ge trivial)

theorem w614006 (i : κ) : ∃ c, aeval (ρ (b.h i)) (v116123 c) = 0 := by
  obtain ⟨c, e⟩ := (((ρ (b.h i)).finite_hasEigenvalue.preimage Int.cast_injective.injOn).image Int.natAbs).bddAbove
  refine ⟨c, LinearMap.ker_eq_top.1 (top_le_iff.1 (w692204 b ρ fun w v q => (eq_or_ne v 0).elim (· ▸ zero_mem _) fun n => ?_))⟩
  have := e ⟨w i, End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (q i), n⟩, rfl⟩
  rw [LinearMap.mem_ker, v116123, ← Finset.prod_erase_mul _ _ (a := w i) (Finset.mem_Icc.2 (by omega)), map_mul, map_sub, aeval_X,
    aeval_C, End.mul_apply, LinearMap.sub_apply, eq_intCast, End.intCast_apply, ← Int.cast_smul_eq_zsmul K, q, sub_self,
    map_zero]

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (σ : L →ₗ⁅K⁆ Matrix ι ι K)
theorem w351206 (i : κ) : ∃ c, w873665 c (σ (b.h i)) := (w614006 b (toLinAlgEquiv'.toAlgHom.toLieHom.comp σ) i).imp fun _ e =>
  toLinAlgEquiv'.injective ((aeval_algHom_apply (toLinAlgEquiv'.toAlgHom.restrictScalars ℤ) _ _).symm.trans
    (e.trans (map_zero _).symm))

omit [IsAlgClosed K] in
theorem w088624 (S : Submodule ℚ K) (c : κ → K) : ∃ d : κ → K, (∀ i, c i - d i ∈ S) ∧
    ∀ w : κ → ℤ, ∑ i, c i * w i ∈ S → ∑ i, d i * w i = 0 := by
  obtain ⟨r, e⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨fun i => c i - r (c i), fun i => by simp, fun w a => ?_⟩
  have : (S.subtype ∘ₗ r) (∑ i, c i * w i) = ∑ i, c i * w i := congrArg Subtype.val (LinearMap.congr_fun e ⟨_, a⟩)
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← this, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [← zsmul_eq_mul', ← zsmul_eq_mul', map_zsmul]; rfl

variable {O : ValuationSubring K} {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O)
include hQ
theorem w934315 (it : ∀ i, w853093 O (σ (b.h i))) :
    (∀ t ∈ w575326 φ hs (H.map σ), t ∈ Submodule.span F {x | ∃ i T, O.subtype.mapMatrix T = σ (b.h i) ∧ φ.mapMatrix T = x}) ∧
    (∀ x ∈ w575326 φ hs σ.range, (∀ t ∈ w575326 φ hs (H.map σ), ⁅t, x⁆ = 0) → x ∈ w575326 φ hs (H.map σ)) ∧
    ∀ t ∈ w575326 φ hs (H.map σ), (∀ x ∈ w575326 φ hs σ.range, ⁅t, x⁆ = 0) → t = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : κ → Matrix ι ι O, ∀ i, O.subtype.mapMatrix (T i) = σ (b.h i) :=
    ⟨fun i => of fun j k => ⟨_, it i j k⟩, fun _ => rfl⟩
  have w842588 : Function.Injective (O.subtype.mapMatrix (m := ι)) := map_injective Subtype.val_injective
  have sp : ∀ x ∈ H, ∃ c : κ → K, ∑ i, c i • b.h i = x := fun x m =>
    (Submodule.mem_span_range_iff_exists_fun K).1 (b.coe_cartan_eq_span.le m)
  have w269440 : ∀ (c d : κ → K) (m : ∀ i, c i - d i ∈ O) t, σ (∑ i, c i • b.h i) = O.subtype.mapMatrix t →
      σ (∑ i, d i • b.h i) = 0 → φ.mapMatrix t = ∑ i, φ ⟨_, m i⟩ • φ.mapMatrix (T i) := fun c d m t e z => by
    rw [show t = ∑ i, (⟨_, m i⟩ : O) • T i from w842588 (by
      rw [← e, ← sub_zero (σ _), ← z, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← sub_smul, ← hT]; rfl), map_sum]
    exact Finset.sum_congr rfl fun i _ => Matrix.ext fun _ _ => map_mul φ _ _
  have ev : ∀ {N : Type} [AddCommGroup N] [Module K N] (τ : L →ₗ[K] N) (w : κ → ℤ) (v : N),
      (∀ i, τ (b.h i) = (w i : K) • v) → ∀ c : κ → K, τ (∑ i, c i • b.h i) = (∑ i, c i * w i) • v := fun τ w v q c => by
    simp only [map_sum, map_smul, q, Finset.sum_smul, mul_smul]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨t, ⟨x, m, e⟩, rfl⟩
    obtain ⟨c, rfl⟩ := sp x m
    obtain ⟨d, d1, d2⟩ := w088624 ⟨O.toSubring.toAddSubgroup.toAddSubmonoid, fun q x a =>
      (Rat.smul_def q x).symm ▸ mul_mem (hQ q) a⟩ c
    rw [w269440 c d d1 t e (toLin'.injective (LinearMap.ker_eq_top.1 (top_le_iff.1 (w692204 b (toLinAlgEquiv'.toAlgHom.toLieHom.comp σ)
      fun w v q => (eq_or_ne v 0).elim (· ▸ zero_mem _) fun n => ?_)) |>.trans (map_zero _).symm))]
    · exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, _, hT i, rfl⟩)
    have q := ev ((mulVecBilin K K).flip v ∘ₗ σ.toLinearMap) w v q
    obtain ⟨j, p, u⟩ := v418731 (O := O) n
    refine (q d).trans (smul_eq_zero_of_left (d2 w ?_) v)
    have : (O.subtype.mapMatrix t *ᵥ v) j = (∑ i, c i * w i) * v j := congrFun ((congrArg (· *ᵥ v) e).symm.trans (q c)) j
    rw [← mul_inv_cancel_right₀ p (∑ i, _), ← this, mulVec, dotProduct, Finset.sum_mul]
    exact sum_mem (S := O) fun k _ => mul_assoc _ (v k) _ ▸ mul_mem (t j k).2 (mul_comm (v k) _ ▸ u k)
  · rintro _ ⟨t, ⟨x, e⟩, rfl⟩ a
    obtain ⟨y, ⟨t, e, q⟩, z⟩ := v588094 (fun i => LieAlgebra.ad K L (b.h i)) (fun i j => sub_eq_zero.1
      (((LieAlgebra.ad K L).map_lie _ _).symm.trans (by rw [b.lie_h_h, map_zero]))) (w614006 b _)
      (G := fun y => ∃ s, σ y = O.subtype.mapMatrix s ∧ φ.mapMatrix s = φ.mapMatrix t) (fun i q y ⟨s, e, r⟩ =>
        ⟨s - (⟨_, hQ q⟩ : O) • (T i * s - s * T i), by
          rw [map_sub, map_smul, ad_apply, σ.map_lie, e, ← hT, Ring.lie_def, ← map_mul, ← map_mul, ← map_sub]; rfl, by
          rw [map_sub, show φ.mapMatrix (_ • _) = φ _ • φ.mapMatrix _ from Matrix.ext fun _ _ => map_mul φ _ _, map_sub,
            map_mul, map_mul, r, ← Ring.lie_def, a _ ⟨_, ⟨_, (b.h' i).2, (hT i).symm⟩, rfl⟩, smul_zero, sub_zero]⟩) ⟨t, e, rfl⟩
    refine ⟨t, ⟨y, b.isCartanSubalgebra.2.le ((H.mem_normalizer_iff' y).2 fun x m => ?_), e⟩, q⟩
    obtain ⟨c, rfl⟩ := sp x m
    rw [show ⁅_, y⁆ = _ from ev ((LieAlgebra.ad K L).toLinearMap.flip y) 0 0 (fun i => (z i).trans (smul_zero _).symm) c,
      smul_zero]
    exact zero_mem H
  rintro _ ⟨t, ⟨x, m, e⟩, rfl⟩ a
  obtain ⟨c, rfl⟩ := sp x m
  obtain ⟨d, d1, d2⟩ := w088624 ⟨⟨⟨{x | O.valuation x < 1}, O.valuation.map_add_lt⟩, by simp⟩, fun q x a => show O.valuation (q • x) < 1 by
    rw [Rat.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hQ q))).trans_lt a⟩ c
  replace d1 : ∀ i, O.valuation (c i - d i) < 1 := d1
  suffices ⊤ ≤ LinearMap.ker (σ.toLinearMap ∘ₗ LieAlgebra.ad K L (∑ i, d i • b.h i)) by
    rw [w269440 c d (fun i => (O.valuation_le_one_iff _).1 (d1 i).le) t e (w105234 σ fun x => this (x := x) trivial)]
    exact Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left ((w579291 φ hs (a := ⟨c i - d i, _⟩)).2 (d1 i)) _
  refine w692204 b (LieAlgebra.ad K L) fun w v q => ?_
  replace q : ∀ c : κ → K, ⁅∑ i, c i • b.h i, v⁆ = _ := ev ((LieAlgebra.ad K L).toLinearMap.flip v) w v q
  change σ ⁅_, v⁆ = 0
  rw [q, map_smul]
  refine by_contra fun n => n (smul_eq_zero_of_left (d2 w ?_) _)
  obtain ⟨j, p, u⟩ := v418731 (O := O) (x := fun p : ι × ι => σ v p.1 p.2) fun z =>
    n (smul_eq_zero_of_right _ (Matrix.ext fun i j => congrFun z (i, j)))
  obtain ⟨s, r⟩ : ∃ s, (σ v j.1 j.2)⁻¹ • σ v = O.subtype.mapMatrix s := ⟨of fun i k => ⟨_, u (i, k)⟩, rfl⟩
  have : O.subtype.mapMatrix (t * s - s * t) = (∑ i, c i * w i) • (σ v j.1 j.2)⁻¹ • σ v := by
    rw [map_sub, map_mul, map_mul, ← r, ← Ring.lie_def, lie_smul, smul_comm, ← map_smul, ← q c]
    exact congrArg _ ((congrArg (⁅·, _⁆) e.symm).trans (σ.map_lie _ _).symm)
  replace this : ((t * s - s * t) j.1 j.2 : K) = _ * (_ * _) := congrFun₂ this j.1 j.2
  rw [inv_mul_cancel₀ p, mul_one] at this
  change O.valuation _ < 1
  rw [← this]
  refine (w579291 φ hs).1 (congrFun₂ (show φ.mapMatrix (t * s - s * t) = 0 from ?_) j.1 j.2)
  rw [map_sub, map_mul, map_mul]
  exact a _ ⟨s, ⟨_, (map_smul σ _ _).trans r⟩, rfl⟩

end w581521.w260135.W
