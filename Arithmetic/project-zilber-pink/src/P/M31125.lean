import P.M80590

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace w581521.N.w109881
open Filter Topology
variable {n : ℕ}

def w283547 (z : w295602 n ℤ) : w295602 n ℝ := w729349 (w684624 z)
theorem w990276 {U : w508236 n} {x : w295602 n ℚ} (h : x ∈ U) : w729349 x ∈ w398963 U := Submodule.subset_span ⟨x, h, rfl⟩
theorem w934931 {U U' : w508236 n} (h : U ≤ U') : w398963 U ≤ w398963 U' := Submodule.span_mono (Set.image_mono h)
theorem w969224 (x y : w295602 n ℚ) : w729349 (x + y) = w729349 x + w729349 y := funext fun _ => Rat.cast_add _ _
theorem w210580 (t : ℚ) (x : w295602 n ℚ) : w729349 (t • x) = (t : ℝ) • w729349 x := funext fun _ => Rat.cast_mul _ _

theorem v279909 {U : w508236 n} {x : w295602 n ℝ} (h : x ∈ w398963 U) {O : Set (w295602 n ℝ)} (o : O ∈ 𝓝 x) :
    ∃ z, w684624 z ∈ U ∧ ∃ s : ℝ, 0 < s ∧ s • w283547 z ∈ O := by
  have : x ∈ closure (w729349 '' (U : Set (w295602 n ℚ))) := by
    clear o
    induction h using Submodule.span_induction with
    | mem x hx => exact subset_closure hx
    | zero => exact subset_closure ⟨0, zero_mem U, funext fun _ => Rat.cast_zero⟩
    | add x y _ _ a b =>
      refine map_mem_closure₂ continuous_add a b ?_
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, add_mem hp hq, w969224 p q⟩
    | smul t x _ a =>
      refine map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_
      rintro _ ⟨p, rfl⟩ _ ⟨q, hq, rfl⟩
      exact ⟨_, U.smul_mem p hq, w210580 p q⟩
  obtain ⟨_, a, q, hq, rfl⟩ := mem_closure_iff_nhds.1 this O o
  choose t ht using fun i => Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  have d0 : 0 < ∏ i, (q i).den := Finset.prod_pos fun i _ => (q i).den_pos
  generalize ∏ i, (q i).den = d at ht d0
  have e : w684624 (fun i => (q i).num * t i) = (d : ℚ) • q := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ht i, w684624]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨_, e ▸ U.smul_mem _ hq, (d : ℝ)⁻¹, by positivity, ?_⟩
  rwa [w283547, e, w210580, Rat.cast_natCast, inv_smul_smul₀ (by positivity)]

theorem v407508 {W : Submodule ℝ (w295602 n ℝ)} {z u : w295602 n ℝ} {φ : w295602 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ z ≠ 0)
    (hu : u ∈ W ⊔ Submodule.span ℝ {z}) (u0 : φ u = 0) : u ∈ W := by
  obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, h w hw, zero_add, map_smul, smul_eq_zero] at u0
  rwa [u0.resolve_right z0, zero_smul, add_zero]
theorem w284116 {W : Submodule ℝ (w295602 n ℝ)} {x : w295602 n ℝ} (h : x ∉ W) : ∃ φ : w295602 n ℝ →ₗ[ℝ] ℝ, φ x = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  obtain ⟨φ, a, b⟩ := W.exists_le_ker_of_notMem h
  exact ⟨(φ x)⁻¹ • φ, inv_mul_cancel₀ a, fun w hw => mul_eq_zero_of_right _ (b hw)⟩
theorem w305471 (S x : w295602 n ℝ) {O : Set (w295602 n ℝ)} (o : O ∈ 𝓝 S) : ∃ t : ℝ, 0 < t ∧ O ∈ 𝓝 (S + t • x) := by
  have c : Tendsto (fun t : ℝ => S + t • x) (𝓝[>] 0) (𝓝 S) :=
    ((show Continuous fun t : ℝ => S + t • x by fun_prop).tendsto' 0 S (by simp)).mono_left nhdsWithin_le_nhds
  exact (Eventually.and (f := 𝓝[>] 0) self_mem_nhdsWithin (c.eventually (eventually_mem_nhds_iff.2 o))).exists
theorem w471834 (φ : w295602 n ℝ →ₗ[ℝ] ℝ) {x : w295602 n ℝ} (h : 0 < φ x) : {y | 0 < φ y} ∈ 𝓝 x :=
  (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h

structure w053045 {ι : Type} [Fintype ι] (W W' : Submodule ℝ (w295602 n ℝ)) (N : ι → w295602 n ℤ) (c : ι → w295602 n ℝ →ₗ[ℝ] ℝ) : Prop where
  one : ∀ j, c j (w283547 (N j)) = 1
  zero : ∀ i j, i ≠ j → c j (w283547 (N i)) = 0
  low : ∀ j, ∀ v ∈ W, c j v = 0
  rem : ∀ v ∈ W', v - ∑ j, c j v • w283547 (N j) ∈ W
def v780494 {ι : Type} [Fintype ι] (N : ι → w295602 n ℤ) (c : ι → w295602 n ℝ →ₗ[ℝ] ℝ) : w295602 n ℝ →ₗ[ℝ] w295602 n ℝ :=
  LinearMap.id - ∑ j, (c j).smulRight (w283547 (N j))
section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {W W₁ W' : Submodule ℝ (w295602 n ℝ)} {N : ι → w295602 n ℤ} {c : ι → w295602 n ℝ →ₗ[ℝ] ℝ}
theorem w803533 (v : w295602 n ℝ) : v780494 N c v = v - ∑ j, c j v • w283547 (N j) := by simp [v780494, LinearMap.sum_apply]
theorem w053045.v062926 (h : w053045 W₁ W' N c) {v} (w573381 : v ∈ W₁) : v780494 N c v = v := by simp [w803533, h.low _ v w573381]
theorem w053045.v769418 {N₀ : κ → w295602 n ℤ} {c₀ : κ → w295602 n ℝ →ₗ[ℝ] ℝ} (h₀ : w053045 W W₁ N₀ c₀) (h : w053045 W₁ W' N c) (le : W ≤ W₁)
    (m : ∀ j, w283547 (N₀ j) ∈ W₁) : w053045 W W' (Sum.elim N₀ N) (Sum.elim (fun j => c₀ j ∘ₗ v780494 N c) c) where
  one := Sum.forall.2 ⟨fun j => (congrArg (c₀ j) (h.v062926 (m j))).trans (h₀.one j), h.one⟩
  zero := by
    rintro (i | i) (j | j) e
    · exact (congrArg (c₀ j) (h.v062926 (m i))).trans (h₀.zero i j fun x => e (congrArg _ x))
    · exact h.low j _ (m i)
    · refine (congrArg (c₀ j) ?_).trans (map_zero _)
      rw [Sum.elim_inr, w803533, Finset.sum_eq_single i (fun j _ x => by rw [h.zero i j x.symm, zero_smul]) (by simp), h.one,
        one_smul, sub_self]
    · exact h.zero i j fun x => e (congrArg _ x)
  low := Sum.forall.2 ⟨fun j v w573381 => (congrArg (c₀ j) (h.v062926 (le w573381))).trans (h₀.low j v w573381), fun j v w573381 => h.low j v (le w573381)⟩
  rem v w573381 := by
    have := h₀.rem _ (h.rem v w573381)
    rw [Fintype.sum_sum_type, add_comm, ← sub_sub]
    simpa only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, w803533] using this
theorem v565515 {z : w295602 n ℤ} {x : w295602 n ℝ} {φ : w295602 n ℝ →ₗ[ℝ] ℝ} (h : ∀ w ∈ W, φ w = 0) (z0 : φ (w283547 z) ≠ 0) (x0 : φ x ≠ 0)
    (m : w283547 z ∈ W') (le : W' ≤ W ⊔ Submodule.span ℝ {x}) : w053045 W W' (fun _ : Unit => z) fun _ => (φ (w283547 z))⁻¹ • φ where
  one _ := inv_mul_cancel₀ z0
  zero _ _ e := absurd rfl e
  low _ v w573381 := mul_eq_zero_of_right _ (h v w573381)
  rem v w573381 := v407508 h x0 (le (sub_mem w573381 (sum_mem fun _ _ => W'.smul_mem _ m))) (by
    rw [Fintype.sum_unique, map_sub, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ z0, one_mul, sub_self])
end

theorem v791119 (V' : w508236 n) (V : w508236 n) : V ≤ V' → ∀ S ∈ w398963 V', S ∉ w398963 V → ∀ O ∈ 𝓝 S, ∃ (ι : Type) (_ : Fintype ι)
    (N : ι → w295602 n ℤ) (c : _), w053045 (w398963 V) (w398963 V') N c ∧ ∀ j, w684624 (N j) ∈ V' ∧ (∃ s : ℝ, 0 < s ∧ s • w283547 (N j) ∈ O) ∧ 0 < c j S := by
  induction V using WellFoundedGT.induction with | ind V ih => ?_
  intro le S s1 s2 O o
  have sg : ∀ (φ : w295602 n ℝ →ₗ[ℝ] ℝ) {s : ℝ} {y}, 0 < s → 0 < φ (s • y) → 0 < φ y := fun φ s y a b =>
    (mul_pos_iff_of_pos_left a).1 (b.trans_eq (map_smul φ s y))
  by_cases h : w398963 V' ≤ w398963 V ⊔ Submodule.span ℝ {S}
  · obtain ⟨φ, a, b⟩ := w284116 s2
    obtain ⟨z, w617143, s, s0, w020316, w209388⟩ := v279909 s1 (inter_mem o (w471834 φ (a ▸ one_pos)))
    have := sg φ s0 w209388
    exact ⟨Unit, _, _, _, v565515 b this.ne' (a ▸ one_ne_zero) (w990276 w617143) h, fun _ =>
      ⟨w617143, ⟨s, s0, w020316⟩, mul_pos (inv_pos.2 this) (a ▸ one_pos)⟩⟩
  obtain ⟨x, x1, w838305⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨φ, a, b⟩ := w284116 w838305
  have w747348 : ∀ w ∈ w398963 V, φ w = 0 := fun w hw => b w (Submodule.mem_sup_left hw)
  have w583709 : φ S = 0 := b S (Submodule.mem_sup_right (Submodule.mem_span_singleton_self S))
  obtain ⟨t, t0, w163234⟩ := w305471 S x o
  obtain ⟨z, w617143, s, s0, w020316, w209388⟩ := v279909 (add_mem s1 (Submodule.smul_mem _ t x1)) (inter_mem w163234 (w471834 φ (by
    rwa [map_add, w583709, map_smul, a, zero_add, smul_eq_mul, mul_one])))
  have p := sg φ s0 w209388
  obtain ⟨ε, ε0, w671662⟩ := w305471 S (-w283547 z) o
  have m0 : w684624 z ∈ V ⊔ Submodule.span ℚ {w684624 z} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have m : w283547 z ∈ w398963 (V ⊔ Submodule.span ℚ {w684624 z}) := w990276 m0
  have up : w398963 (V ⊔ Submodule.span ℚ {w684624 z}) ≤ w398963 V ⊔ Submodule.span ℝ {w283547 z} := Submodule.span_le.2 (by
    rintro _ ⟨_, hy, rfl⟩
    obtain ⟨w, hw, _, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [w969224, w210580]
    exact Submodule.add_mem_sup (w990276 hw) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have w624511 : S ∉ w398963 (V ⊔ Submodule.span ℚ {w684624 z}) := fun y => s2 (v407508 w747348 p.ne' (up y) w583709)
  obtain ⟨ι, _, N, c, B, hN⟩ := ih _ (lt_of_le_of_ne le_sup_left fun e => p.ne' (w747348 _ (w990276 (e.ge m0))))
    (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).2 w617143)) (S + ε • -w283547 z)
    (add_mem s1 (Submodule.smul_mem _ ε (neg_mem (w990276 w617143))))
    (fun y => w624511 ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ε (neg_mem m))).1 y)) _ (inter_mem w671662 (w471834 (-φ) (by
      rw [map_add, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, w583709, neg_zero, zero_add, neg_neg]
      exact mul_pos ε0 p)))
  have cS : ∀ j, 0 < c j S := fun j => by
    have := (hN j).2.2
    rwa [map_add, B.low j _ (Submodule.smul_mem _ ε (neg_mem m)), add_zero] at this
  refine ⟨_, _, _, _, (v565515 w747348 p.ne' p.ne' m up).v769418 B (w934931 le_sup_left) fun _ => m, Sum.forall.2
    ⟨fun _ => ⟨w617143, ⟨s, s0, w020316⟩, mul_pos (inv_pos.2 p) ?_⟩, fun j => ⟨(hN j).1, (hN j).2.1.imp fun _ y => ⟨y.1, y.2.1⟩, cS j⟩⟩⟩
  rw [w803533, map_sub, w583709, zero_sub, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos (fun j _ => ?_) (Finset.nonempty_iff_ne_empty.2 fun e => w624511 ?_)
  · obtain ⟨s, s0, -, y⟩ := (hN j).2.1
    rw [map_smul, ← smul_neg]
    exact mul_pos (cS j) (sg (-φ) s0 y)
  · simpa [e] using B.rem S s1

theorem v439092 : w731612 := by
  intro n r V S O w097175 v0 h
  suffices H : ∃ (ι : Type) (_ : Fintype ι) (N : ι → w295602 n ℤ) (k : ι → ℕ) (c : _), w053045 ⊥ (w398963 (V r)) N c ∧
      ∀ j, k j < r ∧ w684624 (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • w283547 (N j) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
        ∀ v ∈ w398963 (V (k j)), c j v = 0 by
    obtain ⟨ι, _, N, k, c, B, H⟩ := H
    have e := (Fintype.equivFin ι).symm
    refine ⟨_, N ∘ e, k ∘ e, c ∘ e, (Fintype.linearIndependent_iff.2 fun a z j => ?_).comp _ e.injective, fun j => H (e j),
      fun v w573381 => (sub_eq_zero.1 (B.rem v w573381)).trans (e.sum_comp fun j => c j v • w283547 (N j)).symm⟩
    have : ∑ i, (a i : ℝ) • w283547 (N i) = 0 := funext fun l => by
      have := congrFun z l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w283547, w729349, w684624, Rat.cast_intCast] at this ⊢
      exact_mod_cast this
    have := congrArg (c j) this
    rw [map_sum, Finset.sum_eq_single j (fun i _ x => by rw [map_smul, B.zero i j x, smul_zero]) (by simp), map_smul, B.one,
      map_zero, smul_eq_mul, mul_one] at this
    exact_mod_cast this
  induction r with
  | zero =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, ⟨(·.elim), (·.elim), (·.elim), fun v w573381 => ?_⟩, (·.elim)⟩
    rw [Fintype.sum_empty, sub_zero]
    refine Submodule.span_le.2 ?_ w573381
    rintro _ ⟨x, hx, rfl⟩
    rw [v0] at hx
    obtain rfl : x = 0 := hx
    exact funext fun _ => Rat.cast_zero
  | succ r ih =>
    obtain ⟨ι, _, N, k, c, B, H⟩ := ih fun i hi => h i (by omega)
    obtain ⟨a1, a2, a3⟩ := h r r.lt_succ_self
    obtain ⟨ι', _, N', c', B', H'⟩ := v791119 _ _ (w097175 r.le_succ) _ a1 a2 _ a3
    refine ⟨_, _, _, Sum.elim k fun _ => r, _, B.v769418 B' bot_le fun j => w990276 (w097175 (H j).1 (H j).2.1), Sum.forall.2
      ⟨fun j => ?_, fun j => ⟨r.lt_succ_self, (H' j).1, (H' j).2.1, (H' j).2.2, B'.low j⟩⟩⟩
    obtain ⟨w747348, w583709, w462446, w810668, w623347⟩ := H j
    exact ⟨w747348.trans r.lt_succ_self, w583709, w462446, w810668.trans_eq (congrArg (c j) (B'.v062926 (w934931 (w097175 w747348) (h _ (by omega)).1))).symm,
      fun v w573381 => (congrArg (c j) (B'.v062926 (w934931 (w097175 w747348.le) w573381))).trans (w623347 v w573381)⟩

end w581521.N.w109881
