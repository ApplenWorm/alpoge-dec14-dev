import P.M98012
import P.M48642

set_option autoImplicit false
noncomputable section
namespace w581521.LT
open Matrix w581521.Lie LieAlgebra LieModule LieSubalgebra Finset
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤} {ι : Type} [Fintype ι]
  [DecidableEq ι] (b : Basis ι H) {x : H} {y : 𝔤} {p q v : ι → ℤ}

theorem w322225 [IsSimple ℂ 𝔤] : w661643 b.A := by
  let := b.isCartanSubalgebra
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  refine ⟨b.A_diag_eq_two, (w861340 b).1, (w861340 b).2, fun S ⟨i, m⟩ c => Set.eq_univ_of_forall fun j => ?_⟩
  simpa using b.base.induction_on_cartanMatrix (fun k => b.baseSupportEquiv.symm k ∈ S) (i := b.baseSupportEquiv i)
    (j := b.baseSupportEquiv j) (by simpa) fun k l a z => c _ a _ (by
      rwa [Ne, b.base.cartanMatrix_apply_eq_zero_iff_symm, b.cartanMatrix_base_eq] at z)
omit [FiniteDimensional ℂ 𝔤] in
theorem w009577 (ν : ι → ℂ) : ∃ x : H, ∀ i, b.baseSupp i x = ν i := by
  obtain ⟨c, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det (b.A.map (Int.cast : ℤ → ℂ))).2
    (Int.cast_det (R := ℂ) b.A ▸ Int.cast_ne_zero.2 b.nondegen.det_ne_zero).isUnit) ν
  exact ⟨∑ j, c j • b.h' j, fun i => by simp [← e, mulVec, dotProduct, mul_comm]⟩
omit [FiniteDimensional ℂ 𝔤] [DecidableEq ι] in
include b in
theorem w906766 : Module.finrank ℂ H.toSubmodule = Fintype.card ι := by
  rw [show H.toSubmodule = _ from b.coe_cartan_eq_span, finrank_span_eq_card b.linInd]
def w550987 (x : H) (p : ι → ℤ) : Prop := ∀ i, b.baseSupp i x = p i
structure w103826 {I : Type} [Fintype I] (B : Module.Basis I ℂ 𝔤) (w : I → ι → ℤ) : Prop where
  w648953 : ∀ (x : H) j, ⁅x.1, B j⁆ = (∑ k, w j k * b.baseSupp k x) • B j
  tor : ∀ j, w j = 0 → B j ∈ H
  inj : ∀ j j', w j = w j' → w j ≠ 0 → j = j'
  w022064 : ∀ j, w j ≠ 0 → v375591 b.A (w j)
theorem w117333 [IsKilling ℂ 𝔤] : ∃ (I : Type) (_ : Fintype I) (B : Module.Basis I ℂ 𝔤) (w : I → ι → ℤ), w103826 b B w := by
  classical
  let := b.isCartanSubalgebra
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  have k : ∀ χ : Weight ℂ H 𝔤, ∃ v : ι → ℤ, (χ.IsZero → v = 0) ∧ (v ≠ 0 → v375591 b.A v) ∧ ∀ x, χ x = ∑ k, v k * b.baseSupp k x :=
    fun χ => by
    by_cases z : χ.IsZero
    · exact ⟨0, fun _ => rfl, fun n => (n rfl).elim, fun x => by simp [z.eq]⟩
    refine (b.base.induction_reflect ⟨χ, by simpa using z⟩ (p := fun χ => ∃ v, v375591 b.A v ∧ ∀ x,
      (IsKilling.rootSystem H).root χ x = ∑ k, v k * b.baseSupp k x) (fun i ⟨v, r, e⟩ => ⟨-v, w363656 b.A_diag_eq_two r, fun x => by
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, LinearMap.neg_apply, e]; simp⟩)
      (fun j m => ?_) fun i j ⟨v, r, e⟩ m => ?_).imp fun v a => ⟨fun y => (z y).elim, fun _ => a.1, a.2⟩
    all_goals obtain ⟨l, rfl⟩ : ∃ l, (b.baseSupportEquiv l).1 = j := ⟨_, congrArg _ (b.baseSupportEquiv.apply_symm_apply ⟨j, m⟩)⟩
    · exact ⟨_, w093693 l, fun x => by simp [Pi.single_apply]⟩
    refine ⟨_, w013993 r l, fun x => ?_⟩
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root, IsKilling.rootSystem_pairing_apply, b.coroot_eq_h',
      LinearMap.sub_apply, e, show i.1 (b.h' l) = _ from e _]
    simp [w785338, Pi.single_apply, sub_mul, vecMul, dotProduct]
  choose v v1 v2 v3 using k
  have d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (A := fun χ : Weight ℂ H 𝔤 =>
    (genWeightSpace 𝔤 χ).toSubmodule) (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ H 𝔤)) (by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule])
  have m := d.collectedBasis_mem fun χ => Module.finBasis ℂ _
  refine ⟨_, inferInstance, d.collectedBasis fun χ => Module.finBasis ℂ _, fun j => v j.1, fun x j =>
    v3 _ x ▸ IsKilling.lie_eq_smul_of_mem_rootSpace (m j) x, fun j z => (rootSpace_zero_eq ℂ 𝔤 H).le ?_, ?_, fun j => v2 _⟩
  · exact (show ⇑j.1 = 0 from funext fun x => by simp [v3, show v j.1 = 0 from z]) ▸ m j
  rintro ⟨χ, a⟩ ⟨χ', a'⟩ (e : v χ = v χ') n
  obtain rfl : χ = χ' := Weight.ext fun x => by rw [v3, v3, e]
  have s : Module.finrank ℂ (genWeightSpace 𝔤 χ).toSubmodule = 1 := IsKilling.finrank_rootSpace_eq_one χ fun z => n (v1 _ z)
  exact congrArg _ (Fin.ext (by omega))
variable {b}
omit [FiniteDimensional ℂ 𝔤] [DecidableEq ι] in
theorem w550987.v078602 (h : w550987 b x p) (v : ι → ℤ) : ∑ k, v k * b.baseSupp k x = (v ⬝ᵥ p : ℤ) := by simp [h _, dotProduct]
omit [FiniteDimensional ℂ 𝔤] [DecidableEq ι] in
theorem w383916 (v : ι → ℤ) : w550987 b (∑ j, v j • b.h' j) (b.A *ᵥ v) := fun i => by simp [mulVec, dotProduct, mul_comm]
theorem v049065 {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (B : Module.Basis I ℂ V) {W : Submodule ℂ V} {y : V}
    (h : ∀ j, B.repr y j ≠ 0 → B j ∈ W) : y ∈ W := B.sum_repr y ▸ sum_mem fun j _ => by
  by_cases z : B.repr y j = 0
  exacts [by simp [z], W.smul_mem _ (h j z)]
namespace w103826
variable {I : Type} [Fintype I] {B : Module.Basis I ℂ 𝔤} {w : I → ι → ℤ} (h : w103826 b B w) {j : I} {c : ℂ}
include h
omit [FiniteDimensional ℂ 𝔤]
theorem v479243 (e : ⁅x.1, y⁆ = c • y) (n : B.repr y j ≠ 0) : ∑ k, w j k * b.baseSupp k x = c := by
  classical
  have := LinearMap.congr_fun (B.ext (f₁ := B.coord j ∘ₗ LieAlgebra.ad ℂ 𝔤 x) (f₂ := (∑ k, w j k * b.baseSupp k x) • B.coord j)
    fun l => by
      rw [LinearMap.comp_apply, ad_apply, h.w648953, map_smul]
      by_cases q : l = j <;> simp [q]) y
  rw [LinearMap.comp_apply, ad_apply, e, map_smul] at this
  exact mul_right_cancel₀ n this.symm
theorem wt (e : ∀ x : H, ⁅x.1, y⁆ = (∑ k, v k * b.baseSupp k x) • y) (n : B.repr y j ≠ 0) : w j = v := funext fun i => by
  obtain ⟨x, a⟩ := w009577 b (Pi.single i 1)
  simpa [a, Pi.single_apply] using h.v479243 (e x) n
theorem card [FiniteDimensional ℂ 𝔤] : #{j | w j = 0} = Fintype.card ι := by
  rw [← w906766 b, ← Fintype.card_subtype, ← finrank_span_eq_card (B.linearIndependent.comp _ Subtype.val_injective)]
  have := b.isLieAbelian_cartan
  exact congrArg (fun W : Submodule ℂ 𝔤 => Module.finrank ℂ W) (le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j =>
    h.tor _ j.2)) fun y m => v049065 B fun j n => Submodule.subset_span ⟨⟨j, h.wt (fun x => by
      simpa using congrArg Subtype.val (trivial_lie_zero H H x ⟨y, m⟩)) n⟩, rfl⟩)
theorem v062926 (m : y ∈ Lie.v062926 x.1) (n : B.repr y j ≠ 0) : ∃ t : ℤ, ∑ k, w j k * b.baseSupp k x = t := by_contra fun z =>
  n (LinearMap.mem_ker.1 ((iSup_le fun t y e => LinearMap.mem_ker.2 (by_contra fun n => z ⟨t, h.v479243 (y := y)
    (Module.End.mem_eigenspace_iff.1 e :) n⟩) : Lie.v062926 x.1 ≤ LinearMap.ker (B.coord j)) m) :)
theorem w903388 (a : w550987 b x p) : Lie.v062926 x.1 = ⊤ := eq_top_iff.2 fun _ _ => v049065 B fun j _ =>
  Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2 (a.v078602 _ ▸ h.w648953 x j))
theorem v532100 {N} (g : w331343 b.A N) (r : v375591 b.A v) (a : w550987 b x (b.A *ᵥ v)) (e : ⁅x.1, y⁆ = (2 : ℂ) • y) (n : B.repr y j ≠ 0) :
    w j = v := by
  have k : w j ⬝ᵥ b.A *ᵥ v = 2 := by exact_mod_cast (a.v078602 _).symm.trans (h.v479243 e n)
  exact g.v224196 (g.w607493 (h.w022064 j fun z => by simp [z] at k)) (g.w607493 r) k.ge
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
theorem ex (r : v375591 b.A v) : ∃ j, w j = v := by
  obtain ⟨y, n, e⟩ := w485869 b id r
  obtain ⟨j, n⟩ := Finsupp.ne_iff.1 (B.repr.map_ne_zero_iff.2 n)
  exact ⟨j, h.wt e n⟩
omit [FiniteDimensional ℂ 𝔤] in
theorem v584265 (a : ∀ i, b.baseSupp i x = 0) : x = 0 := Subtype.ext ((IsKilling.ker_killingForm_eq_bot ℂ 𝔤).le
  (LinearMap.ext fun y => by
    rw [killingForm_apply_apply, show LieAlgebra.ad ℂ 𝔤 x = 0 from B.ext fun j => (h.w648953 x j).trans (by simp [a])]; simp))
end w103826
omit [FiniteDimensional ℂ 𝔤] in
theorem w115716 {x e f : 𝔤} {c : ℂ} (a : ⁅x, e⁆ = c • e) : killingForm ℂ 𝔤 x ⁅e, f⁆ = c * killingForm ℂ 𝔤 e f := by
  rw [← traceForm_apply_lie_apply, a, map_smul, LinearMap.smul_apply, smul_eq_mul]
section
variable {𝔩 : Type} [LieRing 𝔩] [LieAlgebra ℂ 𝔩] (f : 𝔤 →ₗ⁅ℂ⁆ 𝔩)
omit [FiniteDimensional ℂ 𝔤] in
theorem w211394 (c : w661643 b.A) (s : b.Aᵀ = b.A) (i₀ : ι) : ∃ d : ℂ, ∀ i (x : 𝔩) (t : ℂ), ⁅x, f (b.e i)⁆ = t • f (b.e i) →
    killingForm ℂ 𝔩 x (f (b.h i)) = t * d := by
  have k : ∀ i (x : 𝔩) (t : ℂ), ⁅x, f (b.e i)⁆ = t • f (b.e i) →
      killingForm ℂ 𝔩 x (f (b.h i)) = t * killingForm ℂ 𝔩 (f (b.e i)) (f (b.f i)) := fun i x t a => by
    rw [← (b.sl2 i).lie_e_f, f.map_lie, w115716 a]
  have l := fun i j => k i (f (b.h j)) (b.A i j) (by rw [← f.map_lie, b.lie_h_e, map_zsmul, Int.cast_smul_eq_zsmul])
  exact ⟨_, fun i x t a => (k i x t a).trans (congrArg _ (w543473 c s (fun i j => by
    rw [show b.A i j = b.A j i from congrFun₂ s j i, ← l, traceForm_comm, l, show b.A i j = b.A j i from congrFun₂ s j i]) i₀ i))⟩
omit [FiniteDimensional ℂ 𝔤] [DecidableEq ι] in
theorem w199476 {x : 𝔩} {W : Submodule ℂ 𝔩} (s : ∀ y, ∀ v ∈ W, ⁅f y, v⁆ ∈ W) (a : ∀ i, ⁅x, f (b.e i)⁆ ∈ W ∧ ⁅x, f (b.f i)⁆ ∈ W)
    (y : 𝔤) : ⁅x, f y⁆ ∈ W := (lieSpan_le (K := ⟨W.comap (LieAlgebra.ad ℂ 𝔩 x ∘ₗ f.toLinearMap), fun {u v} p q => by
  change ⁅x, f ⁅u, v⁆⁆ ∈ W
  rw [f.map_lie, leibniz_lie, ← lie_skew]
  exact add_mem (neg_mem (s _ _ p)) (s _ _ q)⟩)).2 (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [(a i).1, (a i).2])
    (b.span_ef.ge (mem_top y))
theorem w578136 [IsKilling ℂ 𝔤] (i : Function.Injective f) {x : 𝔩} (a : x ∈ f.range.normalizer) :
    ∃ z : 𝔤, ∀ y, ⁅x, f y⁆ = f ⁅z, y⁆ := by
  choose D e using fun y => (f.mem_range _).1 ((mem_normalizer_iff _ x).1 a _ (f.mem_range_self y))
  obtain ⟨z, k⟩ := LieDerivation.IsKilling.exists_eq_ad (⟨⟨⟨D, fun u v => i (by simp [e])⟩, fun c u => i (by simp [e])⟩,
    fun u v => i (by
      change f (D _) = f (⁅u, D v⁆ - ⁅v, D u⁆)
      rw [map_sub, f.map_lie, f.map_lie, e, e, e, f.map_lie, leibniz_lie, ← lie_skew, neg_add_eq_sub])⟩ : LieDerivation ℂ 𝔤 𝔤)
  exact ⟨z, fun y => (e y).symm.trans (congrArg f ((DFunLike.congr_fun k y).symm.trans (by simp)))⟩
end
theorem w331461 [IsKilling ℂ 𝔤] {N} (g : w331343 b.A N) (i₀ : ι) : ∃ d : ℂ, d ≠ 0 ∧ ∀ x x' p q, w550987 b x p → w550987 b x' q →
    killingForm ℂ 𝔤 x x' = N p q * d := by
  obtain ⟨I, _, B, w, h⟩ := w117333 b
  obtain ⟨d, e⟩ := w211394 (LieHom.id (R := ℂ)) g.w133764 g.sym i₀
  replace e : ∀ i (x : H), killingForm ℂ 𝔤 x (b.h' i) = b.baseSupp i x * d := fun i x => e i x _ (b.baseSupp_apply_smul_e i x).symm
  refine ⟨d, fun z => ?_, fun x x' p q u v => ?_⟩
  · let := b.isCartanSubalgebra
    exact (b.sl2 i₀).h_ne_zero (congrArg Subtype.val (show b.h' i₀ = 0 from
      (IsKilling.ker_restrict_eq_bot_of_isCartanSubalgebra ℂ 𝔤 H).le (LinearMap.ext fun x =>
        (traceForm_comm ℂ 𝔤 𝔤 _ _).trans ((e i₀ x).trans (by rw [z, mul_zero]; rfl)))))
  obtain ⟨δ, y, δ0, k⟩ := g.w333840 q
  have a := congrArg (fun t : H => killingForm ℂ 𝔤 x t) (sub_eq_zero.1 (h.v584265 (x := δ • x' - ∑ j, y j • b.h' j) fun i => by
    rw [map_sub, w383916, k, map_zsmul, v]; simp))
  have c := congrArg (Rat.cast : ℚ → ℂ) (g.w200568 y p)
  simp only [AddSubgroupClass.coe_zsmul, AddSubmonoidClass.coe_finset_sum, map_sum, map_zsmul, e, k] at a c
  simp only [zsmul_eq_mul, ← mul_assoc, ← sum_mul, u.v078602, Rat.cast_mul, Rat.cast_intCast] at a c
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 δ0.ne') (by rw [a, ← c, mul_assoc])

end w581521.LT
