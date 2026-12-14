import P.M46554
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w556393
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {m n : Type} (K : Type) [Field K] [CharZero K]
omit [CharZero K] in
theorem w414560 {A B : Submodule ℚ (Matrix m n ℚ)} (h : A ≤ B) : w821985 K A ≤ w821985 K B := Submodule.span_mono (Set.image_mono h)
theorem w407574 {U A B : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ A ⊔ B) : w821985 K U ≤ w821985 K A ⊔ w821985 K B :=
  w794988 K (s := A ∪ B) (by rwa [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]) _ fun x hx => hx.elim
    (fun h => Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩))
    fun h => Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
omit [CharZero K] in
theorem w173464 {L : Submodule ℚ (Matrix n n ℚ)} (h : ∀ S ∈ L, S.IsSymm) : ∀ Y ∈ w821985 K L, Y.IsSymm :=
  w133187 (LinearMap.eqLocus (transposeLinearEquiv n n K K).toLinearMap LinearMap.id) LinearMap.id
    fun S hS => (h S hS).map _
end
theorem w713548 (v : w772616 g r ℚ) (S : w599178 r ℚ) : IsNilpotent (v602622 0 0 v S) :=
  IsNilpotent.map (r := fromBlocks 0 (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℚ)) 0)
    (fromBlocks (-(0 : ℚ) • 1) S 0 ((0 : ℚ) • 1))) ⟨3, by
      simp [pow_succ, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromRows_mul_fromCols,
        fromBlocks_mul_fromRows]⟩ (reindexAlgEquiv ℚ ℚ (w694113 g r))
theorem w076223 (l1 : v804937) {𝔩 : Lie g} {τ : w300491 g} (hτ : τ ∈ w499241 g) (h : ∀ A ∈ 𝔩, w040329 τ * toR A = toR A * w040329 τ) :
    w810138.w457948 𝔩 τ = 0 := by
  have : w398963 𝔩 ⊓ v034485 τ = ⊥ := eq_bot_iff.2 fun Y hY => by
    have h1 : w040329 τ * Y = Y * w040329 τ := w133187 (U := 𝔩.toSubmodule)
      (LinearMap.eqLocus (LinearMap.mulLeft ℝ (w040329 τ)) (LinearMap.mulRight ℝ (w040329 τ))) LinearMap.id h Y hY.1
    have h2 : w040329 τ * Y + Y * w040329 τ = 0 := hY.2
    rw [← h1, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
    have h3 := congrArg (w040329 τ * ·) h2
    simpa only [← Matrix.mul_assoc, ((l1 g).1 τ hτ).1, neg_one_mul, mul_zero, neg_eq_zero, Submodule.mem_bot] using h3
  rw [w810138.w457948, this, finrank_bot]
def v407895 (g r : ℕ) (R : Type) [Field R] : LinearMap.BilinForm R (w772616 g r R) :=
  LinearMap.mk₂ R (fun x y => (xᵀ * (J (Fin g) R * y)).trace) (fun _ _ _ => by simp [Matrix.add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) fun _ _ _ => by simp
theorem w689224 {R : Type} [Field R] (x y : w772616 g r R) : v407895 g r R x y = -v407895 g r R y x := by
  simp only [v407895, LinearMap.mk₂_apply]
  rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
theorem w963437 {R : Type} [Field R] {a : v460876 g R} (h : w238469 a) (x y : w772616 g r R) :
    v407895 g r R x (a * y) = -v407895 g r R (a * x) y := by
  simp only [v407895, LinearMap.mk₂_apply]
  rw [← Matrix.mul_assoc (J _ _), eq_neg_of_add_eq_zero_right h, transpose_mul]
  simp only [Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc]
theorem w507046 (l1 : v804937) {B : Submodule ℚ (w772616 g r ℚ)} {τ : w300491 g} (hτ : τ ∈ w499241 g)
    (h : ∀ b ∈ B, w040329 τ * w343542 b ∈ w821985 ℝ B) : IsCompl B ((v407895 g r ℚ).orthogonal B) := by
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => by rw [w689224, h, neg_zero]).2
    (Submodule.disjoint_def.2 fun x hx hx' => ?_)
  have h1 : v407895 g r ℝ (w343542 x) (w040329 τ * w343542 x) = 0 := w133187 ⊥ (v407895 g r ℝ (w343542 x)) (fun y hy => by
    have h2 : v407895 g r ℚ x y = 0 := by rw [w689224, show v407895 g r ℚ y x = 0 from hx' y hy, neg_zero]
    have h3 := (AddMonoidHom.map_trace (Rat.castHom ℝ) (xᵀ * (J (Fin g) ℚ * y))).symm.trans
      ((congrArg (Rat.castHom ℝ) h2).trans (map_zero _))
    rw [Matrix.map_mul, Matrix.map_mul, ← w794504 ℚ, show (w973183 ℚ (J (Fin g) ℤ)).map (Rat.castHom ℝ) = _ from w801420 ℝ _,
      w794504] at h3
    exact h3) _ (h x hx)
  have hp := ((l1 g).1 τ hτ).2.2.1
  have h2 : ∑ j, ((w343542 x)ᵀ * (w814766 τ * w343542 x)) j j = 0 := by
    show ((w343542 x)ᵀ * (w814766 τ * w343542 x)).trace = 0
    rw [w814766, Matrix.neg_mul, Matrix.mul_neg, trace_neg, Matrix.mul_assoc, neg_eq_zero]
    exact h1
  ext i j
  by_contra w713276
  exact (hp.dotProduct_mulVec_pos (x := (w343542 x)ᵀ j) fun e => w713276 (Rat.cast_eq_zero.1 (congrFun e i))).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hp.posSemidef.dotProduct_mulVec_nonneg ((w343542 x)ᵀ j)).1 h2 j
      (Finset.mem_univ j))

theorem w236740 (l1 : v804937) (w285968 : w129794) (t0 : w744651) (m1 : w819929) (w894543 : w907858) (w743280 : w008834) (w605206 : w537219) (w475316 : w149117) {𝔮 𝔟 : Lie (g + r)}
    {𝔲 : Sub r} {T : w300491 (g + r)} (hA : w668408 𝔮 T) (hw : v599993 g r ∈ 𝔮) (h1 : 𝔟 ≤ 𝔮) (h2 : 𝔮 ≤ 𝔟.normalizer) (h3 : v482476 g 𝔲 ≤ 𝔟) :
    ∃ w271382 w200115, 𝔲 ≤ w200115 ∧ v811615 𝔮 𝔟 w271382 w200115 ∧ ((∀ x ∈ v527400 𝔮, ∀ y ∈ v527400 𝔮, w601501 x y ∈ 𝔲) → w200115 = 𝔲) := by
  have w837989 := hA.2.1
  have pb : ∀ A ∈ 𝔟, w155687 A := fun A h => w837989 A (h1 h)
  obtain ⟨w150603, -, eq, -⟩ := (w605206 g r T hA.1).2.2.1 𝔮 w837989 (𝔮.le_normalizer hw)
  replace eq := eq hw
  have nb : ∀ T, w668408 𝔮 T → w496948 𝔟 T := fun T h =>
    (((w743280 g r).2.2 T h.1).2.2.2.1 𝔟 pb).2 ((((w743280 g r).2.2 T h.1).2.1 𝔮 h.2.2).trans h2)
  have gb : ∀ T, w668408 𝔮 T → (w810138.w496948 (v918797 𝔟) (v918804 T) ∧ ∀ b ∈ v527400 𝔟, w040329 (v918804 T) * w343542 b ∈ w821985 ℝ (v527400 𝔟)) ∧ _ := fun T h =>
    have a := (w605206 g r T h.1).2.2.1 𝔟 pb (h2 hw)
    have b := ((w605206 g r T h.1).2.1 _ _ _ a.1).2.1 (a.2.2.2 (nb T h)).1
    ⟨⟨b.1, fun x hx => (b.2.1 x hx).1⟩, (a.2.2.2 (nb T h)).2.1⟩
  have cp := w507046 l1 hA.1.2 (gb T hA).1.2
  have w692547 : v918797 𝔟 ≤ v918797 𝔮 := fun _ h => (w058410 m1 w837989).2 (h1 ((w058410 m1 pb).1 h))
  have w389279 : v527400 𝔟 ≤ v527400 𝔮 := fun _ h => (w993607 m1).2 (h1 ((w993607 m1).1 h))
  have w872992 : v638756 𝔟 ≤ v638756 𝔮 := fun _ h => (w746400 m1).2 (h1 ((w746400 m1).1 h))
  have w352898 : 𝔲 ≤ v638756 𝔟 := fun S h => (w746400 m1).2 (h3 (((m1 g r).2.2.1 𝔲 _).2 ⟨S, h, rfl⟩))
  obtain ⟨L, L1, L2, w556393, w129794, w311857⟩ : ∃ L : Sub r, 𝔲 ≤ L ∧ L ≤ v638756 𝔮 ∧ v638756 𝔮 ≤ L ⊔ v638756 𝔟 ∧ (∀ x ∈ v527400 𝔮, ∀ y ∈ v527400 𝔮, w601501 x y ∈ L) ∧
      ((∀ x ∈ v527400 𝔮, ∀ y ∈ v527400 𝔮, w601501 x y ∈ 𝔲) → L ⊓ v638756 𝔟 = 𝔲) := by
    by_cases hP : ∀ x ∈ v527400 𝔮, ∀ y ∈ v527400 𝔮, w601501 x y ∈ 𝔲
    · obtain ⟨L, a1, a2⟩ := IsModularLattice.exists_inf_eq_and_sup_eq w352898 w872992
      have a3 : 𝔲 ≤ L := a1.ge.trans inf_le_right
      exact ⟨L, a3, le_sup_right.trans a2.le, a2.ge.trans (sup_comm _ _).le, fun x hx y hy => a3 (hP x hx y hy),
        fun _ => (inf_comm _ _).trans a1⟩
    · exact ⟨_, w352898.trans w872992, le_rfl, le_sup_left, w150603.2.2.2, fun h => absurd h hP⟩
  obtain ⟨t, -, ht⟩ := t0 g (v918797 𝔟)
  obtain ⟨𝔷, w617143, w020316⟩ := (w285968 g).2.2.2.1 {t}
  simp only [Set.forall_mem_singleton] at w617143 w020316
  have tr : w279396 (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L := ⟨fun a h => w150603.1 a h.1, fun S h => w150603.2.1 S (L2 h),
    fun a ha v w573381 => ⟨w150603.2.2.1 a ha.1 v w573381.1, fun x hx => by
      have h4 := (𝔟.mem_normalizer_iff _).1 (h2 ((w058410 m1 w837989).1 ha.1)) _ ((w993607 m1).1 hx)
      rw [w474558 _ _ _ _ _ _ m1 (w150603.1 a ha.1) w770359] at h4
      have h5 := (w582376 m1 pb (h2 hw) h4).2.1
      simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, zero_smul] at h5
      exact (w963437 (w150603.1 a ha.1) x v).trans (neg_eq_zero.2 (w573381.2 _ h5))⟩, fun x hx y hy => w129794 x hx.1 y hy.1⟩
  obtain ⟨hm, e0, e1, e2⟩ := (m1 g r).2.2.2 true _ _ _ tr
  have le : mk true (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L ≤ 𝔮 := fun A hA => by
    obtain ⟨c, hc, a, ha, v, w573381, S, hS, e⟩ := (hm A).1 hA
    exact eq.ge ((((m1 g r).2.2.2 true _ _ _ w150603).1 A).2 ⟨c, hc, a, ha.1, v, w573381.1, S, L2 hS, e⟩)
  have hw' := w342153 m1 tr true
  have w437290 := fun T h => ((w605206 g r T h).2.1 _ _ _ tr).1.2
  clear hm
  generalize mk true (v918797 𝔮 ⊓ 𝔷) (v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟)) L = w271382 at *
  refine ⟨w271382, L ⊓ v638756 𝔟, le_inf L1 w352898, ⟨⟨h1, h2, le, fun A hA => ?_⟩, fun T h => ?_⟩, w311857⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 _ A).1 hA
    exact ⟨(w746400 m1).1 (e2.ge hS.1), (w746400 m1).1 hS.2⟩
  obtain ⟨a0, a1, a2⟩ := ((w605206 g r T h.1).2.1 _ _ _ w150603).1.1 (eq ▸ h :)
  obtain ⟨τ', w747348, w583709, w462446⟩ := ht _ (gb T h).1.1
  obtain ⟨x, hx, v', hv', ev⟩ := Submodule.mem_sup.1 (w407574 ℝ (A := v527400 𝔟) (B := v527400 𝔮 ⊓ (v407895 g r ℚ).orthogonal (v527400 𝔟))
    (by rw [inf_comm, ← sup_inf_assoc_of_le _ w389279, cp.sup_eq_top, top_inf_eq]) a1)
  obtain ⟨s', hs', y, hy, w410163⟩ := Submodule.mem_sup.1 (w407574 ℂ w556393 a2)
  obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 g r).2.1 τ' w747348.1 v' s' (w173464 ℂ tr.2.1 _ hs')
  have d1 : w668408 w271382 (v749107 τ' v' s') := w437290 _ c1 (by
    rw [c2, w915672, w905775]
    refine ⟨⟨w747348.1, tr.1, ?_⟩, hv', hs'⟩
    have := (w285968 g).1 {v918797 𝔮, 𝔷}
    rw [sInf_pair, iInf_pair] at this
    rw [this]
    exact ⟨sub_add_cancel (w040329 τ') (w040329 (v918804 T)) ▸ (w398963 (v918797 𝔮)).add_mem (w414560 ℝ (A := (v918797 𝔟).toSubmodule) w692547 w747348.2)
      a0.2.2, (w020316 _).2 w583709⟩)
  have d2 : v749107 τ' v' s' ∈ v460018 𝔟 T := by
    rw [(gb T h).2]
    refine ⟨c1, c2.symm ▸ w747348, ?_, ?_⟩
    · rw [w915672, ← ev, sub_add_cancel_right]
      exact neg_mem hx
    · rw [w905775, ← w410163, sub_add_cancel_left]
      exact neg_mem hy
  have d3 := ((w475316 g r _ _ (((w743280 g r).2.2 _ c1).2.2.1 _ d1).1).2.2.2.1 𝔟 ((w475316 g r 𝔟 T (nb T h)).2.1 _ d2).1).1
  have w485701 := (((w605206 g r _ c1).2.2.1 _ d3.2.1 ((LieSubalgebra.mem_normalizer_iff _ _).2 fun A hA =>
    ⟨(w271382.mem_normalizer_iff _).1 hw' A hA.1, (𝔟.mem_normalizer_iff _).1 (h2 hw) A hA.2⟩)).2.2.2 d3).2.2
  have f1 : v527400 (w271382 ⊓ 𝔟) = ⊥ := eq_bot_iff.2 fun v w573381 => cp.disjoint.le_bot
    ⟨(w993607 m1).2 ((w993607 m1).1 w573381).2, (e1.le ((w993607 m1).2 ((w993607 m1).1 w573381).1)).2⟩
  have f2 : v638756 (w271382 ⊓ 𝔟) = L ⊓ v638756 𝔟 := Submodule.ext fun S => by
    rw [← e2, Submodule.mem_inf, w746400 m1, w746400 m1, w746400 m1, LieSubalgebra.mem_inf]
  rw [f1, f2, c2, finrank_bot, w076223 l1 w747348.1 fun A hA => by
    have := (w058410 m1 d3.2.1).1 hA
    exact w462446 A ((w058410 m1 pb).2 this.2) ((w617143 A).1 (e0.le ((w058410 m1 d1.2.1).2 this.1)).2)] at w485701
  exact ⟨_, d2, d1, by omega⟩

theorem v276258 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (t0 : w744651) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (w743280 : w008834) (w399601 : w573018)
    (w605206 : w537219) (w475316 : w149117) : SL := by
  intro g r 𝔮 𝔟 𝔲 T hA h1 h2 h3
  obtain ⟨⟨v₀, s₀, hs, hw⟩, -⟩ := w605206 g r T hA.1
  have w837989 := w679962 w066881 (one_mem _) v₀ hs
  have hu := w315547 w837989
  obtain ⟨pq', w144888, -, w911673⟩ := w399601 g r _ w837989
  obtain ⟨w735951, w729349⟩ := w922011 hu 𝔮
  obtain ⟨w179003, w246440⟩ := w922011 hu 𝔟
  have A1 := ((w911673 _ _ w729349).2.2 T hA.1).2.1 hA
  obtain ⟨w132848, w200115, w456038, ⟨⟨-, -, w475049, w303567⟩, w824431⟩, w353047⟩ := w236740 l1 w285968 t0 m1 w894543 w743280 w605206 w475316 A1
    (((w743280 g r).2.2 _ A1.1).2.1 _ A1.2.2 hw) ((w907795 hu w246440 w729349).1 h1) ((w907795 hu w729349 (w278286 hu w246440)).1 h2)
    ((w907795 hu (w144888 𝔲) w246440).1 h3)
  obtain ⟨𝔨, w292559⟩ := w648601 hu w132848
  have ci : w773707 (v453658 1 v₀ s₀) (𝔨 ⊓ 𝔟) (w132848 ⊓ w179003) := fun A => and_congr (w292559 A) (w246440 A)
  refine ⟨𝔨, w200115, w456038, ⟨⟨h1, h2, (w907795 hu w292559 w729349).2 w475049, (w907795 hu (w144888 w200115) ci).2 w303567⟩, fun T h => ?_⟩,
    fun hP => w353047 fun x hx y hy => ?_⟩
  · obtain ⟨X, a1, a2, a3⟩ := w824431 _ (((w911673 _ _ w729349).2.2 T h.1).2.1 h)
    rw [← ((w911673 _ _ w246440).2.2 T h.1).2.2.1] at a1
    obtain ⟨T', a1, rfl⟩ := a1
    have w560602 := (((w399601 g r _ pq').2.2.2 _ _ (w066414 hu w292559)).2.2 _ a2.1).2.1 a2
    have w531508 := w891188 w079641 w258653 w399601 pq' a1.1
    rw [nonsing_inv_nonsing_inv _ hu] at w531508
    exact ⟨T', a1, w531508 ▸ w560602, ((w911673 _ _ ci).2.2 T' a1.1).2.2.2.symm.trans a3⟩
  · have w128421 : ∀ x ∈ v527400 w735951, ∃ S, v602622 0 0 x S ∈ 𝔮 := fun x hx => by
      obtain ⟨v', S', w747348, -, w583709⟩ := v037707 m1 w066881 (one_mem _) v₀ hs hA.2.1 w729349 ((w993607 m1).1 hx)
      rw [(w583709 rfl rfl).1, Matrix.mul_zero, Matrix.zero_mul, inv_one, Matrix.one_mul] at w747348
      exact ⟨S', w747348⟩
    obtain ⟨S, hS⟩ := w128421 x hx
    obtain ⟨S', hS'⟩ := w128421 y hy
    obtain ⟨Z, w512847, e⟩ := ((m1 g r).2.2.1 𝔲 _).1 (hP _ hS _ hS' (w713548 _ _) (w713548 _ _)
      ((m1 g r).1 ℚ 0 0 0 0 0 x x S S).2.2.1 ((m1 g r).1 ℚ 0 0 0 0 0 y y S' S').2.2.1)
    have := ((w108492 _ _ _ _ _ _ _ _ m1).1 ((w474558 0 0 x y S S' m1 w770359 w770359).symm.trans e)).2.2.2
    simp only [mul_zero, zero_smul, add_zero, sub_zero] at this
    exact this ▸ w512847

end w228282.w556393
