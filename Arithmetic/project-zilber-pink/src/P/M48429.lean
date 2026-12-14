import P.M65533
import P.M40600
import P.M26824
import P.M12715

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w166816
open Matrix Filter Topology w581521.L
variable {D : w063846}

theorem w038768 (s1 : w810138.v532899) (w624511 : w810138.w831177) (w407511 : w810138.w672972) (P P' : w473129 D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | w323984 D.L D.y₀ γ ∧ ∃ y, D.v035323 P c y ∧ D.v035323 P' c (v089970 γ y)}.Finite := by
  obtain ⟨C, hC⟩ := w407511 (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((v286093.w939227 (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : w473129 D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (w656176 ℝ (P'⁻¹ * γ * P))ᵀ * ((w656176 ℝ P')ᵀ * D.w569409 (v089970 γ y) * w656176 ℝ P') * w656176 ℝ (P'⁻¹ * γ * P) =
      (w656176 ℝ P)ᵀ * D.w569409 y * w656176 ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← w283727, mul_assoc P'⁻¹, mul_inv_cancel_left, w283727, transpose_mul,
      show D.w569409 (v089970 γ y) = -(w825663 D.L ℝ * w178655 D.L (w656176 ℝ γ *ᵥ y)) from rfl, w954675.w178655 (w787498 a) (w619373 γ).1,
      show D.w569409 y = -(w825663 D.L ℝ * w178655 D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((w656176 ℝ P)ᵀ * w924887 (R := ℝ) a * w178655 D.L y * w656176 ℝ P) -
      (w656176 ℝ P)ᵀ * (w656176 ℝ γ)ᵀ * w825663 D.L ℝ * w656176 ℝ γ * w178655 D.L y * (w619373 (R := ℝ) γ).2 * w656176 ℝ P
  have W := ((w624511 _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (w656176 ℝ P)ᵀ * D.w569409 y * w656176 ℝ P = Q at e W u
  generalize (w656176 ℝ P')ᵀ * D.w569409 (v089970 γ y) * w656176 ℝ P' = Q' at e W u
  have w674330 := (w619373 (R := ℝ) δ).1
  have z : w810138.w163463 (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (w656176 ℝ δ⁻¹) (w656176 ℝ δ) 0 := by
    rw [w810138.w163463, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (w810138.w163463 (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * w810138.w163463 (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (w656176 ℝ δ)ᵀ * Q' = Q * w656176 ℝ δ⁻¹ by rw [← e, mul_assoc, w674330, mul_one], show (w656176 ℝ δ⁻¹)ᵀ * Q = Q' * w656176 ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, w674330, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, w674330, (w619373 δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem w551488 {P : w473129 D.n} {c : ℝ} (c0 : 0 < c) {y : w295602 D.n ℝ} (h : D.v035323 P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.v035323 P (c / 2) x := by
  obtain ⟨-, χ, -, w247127, w187560, w850106⟩ := h
  have cm : Continuous fun x => (w656176 ℝ P)ᵀ * D.w569409 x * w656176 ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((w370994.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [w247127 i, w187560 i j]), (isCompact_sphere (0 : w295602 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((w656176 ℝ P)ᵀ * D.w569409 x * w656176 ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (w247127 i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (w247127 i) (sq_pos_of_ne_zero z)⟩)) (w850106 m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (w396750 (w915505 m)).1, w247127, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem v704198 (s1 : w810138.v532899) (w624511 : w810138.w831177) (w407511 : w810138.w672972) (red : w883958) : v715206 := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.w499190 1 ↔ w323984 D.L D.y₀ γ := fun γ => ((w229411 D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have w379032 := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => w038768 s1 w624511 w407511 P P' (half_pos c0)
  have : Group.FG (D.w499190 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := w473129 D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.v035323 P (c / 2) x}
    have o : ∀ p : w473129 D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.w499190 1 ∧ p δ}, v089970 δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.w499190 1, v089970 δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((w229411 D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((w551488 c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := v286093.w688049 ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, v286093.v834731])⟩
      ⟨_, v286093.w688049 ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← v286093.w963817, mul_inv_cancel, v286093.v834731])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, w694113⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (v286093.w688049 ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset w694113 (v286093.w688049 ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← v286093.w963817, inv_mul_cancel_right], w379032⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.w499190 M).subgroupOf (D.w499190 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.w499190 1).subtype).ker) fun γ k =>
      ((w229411 D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : w427199 D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((w229411 D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end w581521.w240050.w166816
