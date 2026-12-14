import P.M40600
import P.M41786
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w347935
open Matrix Filter Topology w581521.L NormedSpace
variable {D : w063846} {x y : w295602 D.n ℝ} {r : ℝ}
theorem w766213 (x : w295602 D.n ℝ) : Continuous (v494659 D.L x) := (N.w303720.w638194.2 D).1.matrix_mulVec continuous_const
theorem w142938 : Continuous (w178655 (R := ℝ) D.L) := continuous_const.add (((N.w303720.v654344 D).pow 2).const_smul (2 : ℝ))
theorem w348904 (x : w295602 D.n ℝ) : Continuous (w669397 D.L x) := (continuous_const.mul w142938).matrix_trace
theorem w390474 {g : w427199 D.n ℚ} (m : g ∈ w979360 D) : w872068 D g := by
  have k : ∀ {g : w427199 D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) w261683).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, w954675.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (w932100 a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def v692238 : Prop := ∀ (D : w063846) y, D.w296332 y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (w343542 '' {a | w872068 D a})
theorem w283685 (e : w454700) : v692238 := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => w390474 (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem w159558 (sp : v692238) : w178655 D.L x ∈ closure (w343542 '' {a | w872068 D a}) := closure_closure.le (map_mem_closure w142938
  ((w377192 w764984 w926741 D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, w889875⟩) fun y m =>
    mulVec_injective (funext (w618078 (w915505 m.2.1))) ▸ sp D y m.2)
theorem w047769 : y ∈ w283160 D x r ↔ y ∈ D.X ∧ w669397 D.L x y < r := by
  rw [w669397, ← nonsing_inv_mul_cancel_left _ (w178655 D.L x * w178655 D.L y) (w396750 (w915505 h)).det_pos.ne'.isUnit, v385319 (w915505 h)]
  rfl
theorem w455305 (hy : y ∈ D.X) : ∃ Y, w728383 D.L x Y ∧ y = v494659 D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (w062206 (w915505 h)).1.le (w770728 h ▸ hy)
  exact (w858976 (w915505 h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem w494620 (r : ℝ) : IsCompact {Y | w728383 D.L x Y ∧ w669397 D.L x (v494659 D.L x Y) ≤ r} :=
  w115587 (w396750 (w915505 h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((w348904 x).comp (w766213 x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (w915505 h) m.1).trans m.2)
theorem w376774 (r : ℝ) : IsCompact {y ∈ D.X | w669397 D.L x y ≤ r} := by
  convert (w494620 h r).image (w766213 x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := w455305 h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨w421469 Y h, m.2⟩
theorem v748064 {S : Set (w295602 D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, w728383 D.L x Y → v494659 D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → v494659 D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := w915505 h
  have c1 : Continuous fun Y : D.pp x => v494659 D.L x Y := (w766213 x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => v494659 D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((w925571 h0).1 Y.2) ((w925571 h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (w348904 x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (w494620 h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(w925571 h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((w925571 h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => v494659 D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show v494659 D.L x 0 ∈ S from w016844.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (w455305 h (a m)).elim fun Y k =>
    ⟨⟨Y, (w925571 h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : v692238) (hy : y ∈ D.X) : y ∈ closure ((fun a => w343542 a *ᵥ x) '' {a | w872068 D a}) := by
  obtain ⟨Y, p, rfl⟩ := w455305 h hy
  have q := (w676732 p 2⁻¹).ex (w915505 h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => w343542 a *ᵥ x) '' {a | w872068 D a}) (by fun_prop)
    (w159558 (w421469 ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.w178655 (w426225 _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, w805931,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← w512220, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem w253717 (l : D.n < r) : ContractibleSpace (w283160 D x r) :=
  have k := (w913341 (w915505 h)).trans_lt l
  v748064 h (fun _ m => m.1) ((w047769 h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (w047769 h).2 ⟨w421469 _ h, conv (w915505 h) p (w915505 h) k ((w047769 h).1 m).2 t0 t1⟩
omit h
theorem v142819 (sp : v692238) : w846882 := fun D c h => by
  have h0 := w915505 h
  refine ⟨fun r l => w253717 h (by exact_mod_cast l),
    v748064 h le_rfl h fun Y _ _ _ _ _ => w421469 _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := w455305 m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ w283160 D c r → v494659 D.L x Y ∈ w283160 D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, v494659 D.L x (t • Y) ∈ w283160 D c r :=
      fun h a b t i => (w047769 h).2 ⟨w421469 _ a.1, conv (w915505 a.1) p (w915505 h) ((w047769 h).1 a).2 ((w047769 h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => v494659 D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans w016844⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((w766213 x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, w702372, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ w283160 D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((w376774 h (D.n + 1)).diff o).exists_forall_le' (w348904 c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := w455305 h i.1.1
      exact (lt_add_of_pos_right _ ((w396750 h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, w016844]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((w047769 h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, w079641⟩ := exists_between w702372
  obtain ⟨l, w166225, w285968⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have w729349 : Continuous (w814766 D.L) := (continuous_const.mul w142938).neg
  have k : ∀ x ∈ {y ∈ D.X | w669397 D.L c y ≤ r₁}, ∃ a, (w872068 D a ∧ w343542 a *ᵥ c ∈ w283160 D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • w814766 D.L z - w814766 D.L (w343542 a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • w814766 D.L z - w814766 D.L w).IsHermitian := fun a b =>
      ((w396750 (w915505 a)).smul (zero_lt_one.trans w285968)).1.sub (w396750 (w915505 b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((w348904 c).tendsto x).eventually_lt_const (m.2.trans_lt w079641)).and (w924942 (M := fun w => l • w814766 D.L x - w814766 D.L w)
        (continuous_const.sub w729349) (by
          convert (w396750 (w915505 m.1)).smul (sub_pos.2 w285968) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (w047769 h).2 ⟨a3, a1⟩⟩, (w924942 (M := fun z => l • w814766 D.L z - w814766 D.L (w343542 a *ᵥ c))
      ((w729349.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (w376774 h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, w702372, w285968, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨w390474 (one_mem _), by rw [w261683, one_mulVec]; exact (w047769 h).2 ⟨h, (w913341 h0).trans_lt w702372⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (w047769 h).1 m
  rcases lt_or_ge (w669397 D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (w047769 h).2 ⟨hy, i⟩, by rw [w261683, one_mulVec]⟩
  obtain ⟨z, hz, w617143, w020316⟩ : ∃ z ∈ D.X, w669397 D.L c z = r₁ ∧ r₁ * w669397 D.L z y ≤ D.n * w669397 D.L c y := by
    obtain ⟨Y, p, rfl⟩ := w455305 h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => w669397 D.L c (v494659 D.L c (s • Y)))
      ((w348904 c).comp ((w766213 c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, w016844, w913341 h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, w421469 _ h, e, e ▸ w350253 h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, w617143.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (w984431 q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (w047769 h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (w984431 q).1.1).exists_right_inv
  have h1 := w749342 (w396750 (w915505 hy)) (T := l • (w178655 D.L (w343542 (a x) *ᵥ w) * w178655 D.L z) -
    w178655 D.L (w343542 (a x) *ᵥ w) * w178655 D.L (w343542 (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, v385319 (w915505 hy), v385319 (w915505 hy)]
      exact (e hz).posSemidef)
  have h2 : (w178655 D.L (w343542 (a x) *ᵥ w) * w178655 D.L (w343542 (a x) *ᵥ c)).trace = w669397 D.L c w := by
    rw [w954675.w178655 (w381899 q.2.2) u, w954675.w178655 (w381899 q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, w669397]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← w669397, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have w924829 := zero_le_one.trans w285968.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left w020316 w924829,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg w924829 n0), mul_lt_mul_of_pos_right w166225 (n0.trans_lt (w702372.trans_le hr))]
end w581521.w240050.w347935
