import P.M85999
import P.M83233
import P.M74882
import P.M50359
import P.M06671

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L w581521.E w581521.E.w590302 MeasureTheory
open W (w997872 w093127 w056596)
variable {D : w063846} {r : ℕ} [hr : Fact r.Prime] [gp : Fact v508713] {y : w295602 D.n ℝ}

variable (D) in
def w828627 (M : ℕ) : Subgroup (w744754 D) where
  carrier := {g | ∃ γ ∈ D.w499190 M, g.1 = w656176 ℝ γ}
  one_mem' := ⟨1, one_mem _, w533388.symm⟩
  mul_mem' := fun ⟨γ, a, e⟩ ⟨δ, b, f⟩ => ⟨γ * δ, mul_mem a b, (congrArg₂ (· * ·) e f).trans (w283727 γ δ).symm⟩
  inv_mem' := fun ⟨γ, a, e⟩ => ⟨γ⁻¹, inv_mem a, inv_eq_right_inv (e ▸ (w619373 γ).1)⟩
variable (D r) in
def w811365 : Subgroup (w744754 D) where
  carrier := {g | ∃ α ∈ w265173 D r 3, g.1 = w343542 α}
  one_mem' := ⟨_, w573008 hr.1.pos (one_mem _), ((w541783.w877267 1).trans w533388).symm⟩
  mul_mem' := fun ⟨α, a, e⟩ ⟨β, b, f⟩ => ⟨α * β, w492209 a b, (congrArg₂ (· * ·) e f).trans (w932100 α β).symm⟩
  inv_mem' := fun ⟨α, a, e⟩ => (w203602 a).imp fun β h => ⟨h.1, inv_eq_right_inv (by rw [e, ← w932100, h.2, w261683])⟩
theorem v905798 (g : w744754 D) : w964983.w379299 D g.1 := ((gp.out D).2.2.1 g.1 g.2).1
theorem w610732 (g : w744754 D) (y v : w295602 D.n ℝ) : w770535 D (g.1 *ᵥ y) (g.1 *ᵥ v) = w770535 D y v := by
  rw [w770535, w399875.w497977.w366369 (v905798 g).1, (w399875.w497977.v392018 (v905798 g).1 v).1, w770535]
theorem w268179 (g : w744754 D) (y x : w295602 D.n ℝ) : v974390 D (g.1 *ᵥ y) (g.1 *ᵥ x) = v974390 D y x := by rw [v974390, ← mulVec_sub, w610732, v974390]
theorem w206802 (hu : ∀ α ∈ w265173 D r 3, w093127 α ∈ w997872 D) : ∃ a : w811365 D r →* w427199 D.n ℚ, (∀ δ, w343542 (a δ) = δ.1.1) ∧
    (∀ α, α ∈ w265173 D r 3 ↔ ∃ δ, a δ = α) ∧ ∀ M δ, δ.1 ∈ w828627 D M ↔ ∃ γ ∈ D.w499190 M, w277309 γ = a δ := by
  have i : Function.Injective (w343542 : w427199 D.n ℚ → _) := Matrix.map_injective Rat.cast_injective
  choose a a1 a2 using fun δ : w811365 D r => δ.2
  exact ⟨⟨⟨a, i ((a2 1).symm.trans w261683.symm)⟩, fun δ δ' => i (by rw [w932100, ← a2, ← a2, ← a2]; rfl)⟩, fun δ => (a2 δ).symm,
    fun α => ⟨fun m => ⟨⟨⟨_, hu α m⟩, α, m, rfl⟩, i (a2 _).symm⟩, fun ⟨δ, e⟩ => e ▸ a1 δ⟩, fun M δ => exists_congr fun γ =>
      and_congr_right' ⟨fun e => i ((w541783.w877267 γ).trans (e.symm.trans (a2 δ))), fun e =>
        (a2 δ).trans ((congrArg w343542 e).symm.trans (w541783.w877267 γ))⟩⟩
theorem w502688 {M : ℕ} (h : 3 ∣ M) : w828627 D M ≤ w811365 D r := fun _ ⟨γ, a, e⟩ =>
  ⟨_, w573008 hr.1.pos (w912113 h a), e.trans (w541783.w877267 γ).symm⟩
theorem w332386 (hu : ∀ α ∈ w265173 D r 3, w093127 α ∈ w997872 D) {γ} (m : γ ∈ D.w499190 3) : w656176 ℝ γ ∈ w997872 D :=
  w541783.w877267 (K := ℝ) γ ▸ hu _ (w573008 hr.1.pos m)
theorem w882680 (w080042 : 3 < r) (hu : ∀ α ∈ w265173 D r 3, w093127 α ∈ w997872 D) (j : ℕ) : (w828627 D (3 * r ^ j)).relIndex (w828627 D 3) ≠ 0 ∧
    ∀ α ∈ w811365 D r, ∃ i, ∀ γ ∈ w828627 D (3 * r ^ i), α⁻¹ * γ * α ∈ w828627 D (3 * r ^ j) := by
  refine ⟨?_, fun α m => ?_⟩
  · let ψ : D.w499190 3 →* w744754 D := ⟨⟨fun γ => ⟨_, w332386 hu γ.2⟩, Subtype.ext w533388⟩, fun _ _ => Subtype.ext (w283727 _ _)⟩
    have : NeZero (3 * r ^ j) := ⟨(mul_pos three_pos (pow_pos hr.1.pos j)).ne'⟩
    rw [show w828627 D 3 = Subgroup.map ψ ⊤ from Subgroup.ext fun g => ⟨fun ⟨γ, a, e⟩ => ⟨⟨γ, a⟩, trivial, Subtype.ext e.symm⟩,
      fun ⟨γ, _, e⟩ => ⟨γ, γ.2, (congrArg Subtype.val e).symm⟩⟩, ← Subgroup.relIndex_comap, Subgroup.relIndex_top_right]
    refine (Subgroup.finiteIndex_of_le (H := ((Units.map (v930430 (ZMod (3 * r ^ j))).toMonoidHom).comp (D.w499190 3).subtype).ker)
      (K := (w828627 D (3 * r ^ j)).comap ψ) fun γ e => ⟨γ, ((w229411 D _).1 _).2 ⟨(((w229411 D 3).1 _).1 γ.2).1, fun p q => ?_⟩, rfl⟩).index_ne_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ ((map_sub (v930430 (ZMod (3 * r ^ j))) γ.1.1 1).trans
      (sub_eq_zero.2 ((congrArg Units.val e).trans (map_one _).symm))) p q)
  obtain ⟨a, -, a2, a3⟩ := w206802 hu
  obtain ⟨δ, rfl⟩ : ∃ δ : w811365 D r, δ.1 = α := ⟨⟨α, m⟩, rfl⟩
  refine (v952861 (l := r) (‖v083616 ℚ_[r] (a δ⁻¹)‖ * ‖v083616 ℚ_[r] (a δ)‖) (pow_pos (w575353 (l := r)) j)).exists.imp fun i l γ g => ?_
  obtain ⟨ε, rfl⟩ : ∃ ε : w811365 D r, ε.1 = γ := ⟨⟨γ, w502688 (dvd_mul_right _ _) g⟩, rfl⟩
  obtain ⟨γ', b, e⟩ := (a3 _ ε).1 g
  refine (a3 _ (δ⁻¹ * ε * δ)).2 (w639864 w080042 ((a2 _).2 ⟨_, rfl⟩) (lt_of_le_of_lt (show ‖v083616 ℚ_[r] _ - 1‖ ≤ _ from ?_) l))
  have k : v083616 ℚ_[r] (a δ⁻¹) * v083616 ℚ_[r] (a δ) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  replace b : ‖v083616 ℚ_[r] (a ε) - 1‖ ≤ _ := e ▸ w789942 b
  rw [map_mul, map_mul, map_mul, map_mul, mul_left_comm, ← mul_assoc]
  generalize v083616 ℚ_[r] (a δ⁻¹) = X, v083616 ℚ_[r] (a ε) = Y, v083616 ℚ_[r] (a δ) = W at k b ⊢
  rw [show X * Y * W - 1 = X * (Y - 1) * W by rw [mul_sub, sub_mul, mul_one, k]]
  exact norm_mul_le_of_le (norm_mul_le_of_le le_rfl b) le_rfl

instance : SecondCountableTopology (w744754 D) :=
  have : SecondCountableTopology (w427199 D.n ℝ) := inferInstanceAs (SecondCountableTopology (Fin D.n → Fin D.n → ℝ))
  inferInstance
variable [MeasurableSpace (w744754 D)] [BorelSpace (w744754 D)] (ν : Measure (w744754 D)) [ν.IsHaarMeasure]
omit hr in
theorem v205952 {N} (h : w536022 (D.w569409 y) N) {B U : Set (w744754 D)} {M R : ℕ} (M0 : 0 < M) (b : ∀ g ∈ B, v522024 (D.w569409 y) R g.1 ∧ v522024 (D.w569409 y) R g⁻¹.1)
    (u : ∀ g, N (g.1 - 1) ≤ D.n ^ 2 * R * (D.n ^ 2 * (M : ℝ)⁻¹) → g ∈ U) : ν B ≤ (((2 * (M * R) + 1) ^ D.n) ^ D.n : ℕ) * ν U := by
  obtain ⟨s, f, c, f1, f2⟩ := h.cell M R M0
  rw [← c, ← nsmul_eq_mul]
  refine (measure_mono (t := ⋃ a ∈ s, {g ∈ B | f g.1 = a}) fun g m => Set.mem_iUnion₂.2 ⟨_, (f1 _ (b g m).1).1, m, rfl⟩).trans
    ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_))
  obtain e | ⟨g, m, rfl⟩ := Set.eq_empty_or_nonempty {g ∈ B | f g.1 = a}
  · simp [e]
  refine (measure_mono (t := (g⁻¹ * ·) ⁻¹' U) fun k w => u (g⁻¹ * k) ?_).trans_eq (measure_preimage_mul ν g⁻¹ U)
  rw [show (g⁻¹ * k).1 - 1 = g⁻¹.1 * (k.1 - g.1) from (congrArg _ (congrArg Subtype.val (inv_mul_cancel g)).symm).trans (mul_sub _ _ _).symm]
  exact (h.mul _ _).trans (mul_le_mul (f1 _ (b g m).2).2 (f2 _ _ w.2) (h.nn _) (by positivity))
theorem w115434 (hu : ∀ α ∈ w265173 D r 3, w093127 α ∈ w997872 D) (hy : y ∈ D.X) [DiscreteTopology (w828627 D 3)] {c V : ℕ} {p : ℕ → w295602 D.n ℝ} {m : ℕ → ℕ}
    (v1 : ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ i, 0 < m i ∧ w056596 D 1 (v089970 γ y) (p i))
    (v2 : ∀ i, p i ∈ D.X ∧ ∀ y, w056596 D 1 y (p i) → m i ≤ {γ ∈ D.w499190 3 | w056596 D c (v089970 γ y) (p i)}.encard)
    (v3 : ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ V) :
    ∃ F, IsFundamentalDomain (w828627 D 3) F ν ∧ ν F ≤ ν {g | v974390 D y (g.1 *ᵥ y) ≤ c ^ 2} * V := by
  have cd : ∀ x, Continuous fun g : w744754 D => v974390 D x (g.1 *ᵥ y) := fun x =>
    have := ((continuous_subtype_val (p := (· ∈ w997872 D))).matrix_mulVec (continuous_const (y := y))).sub (continuous_const (y := x))
    this.dotProduct (continuous_const.matrix_mulVec this)
  refine (w262909 _ ν _).imp fun F h => ⟨h.1, (h.2 (fun i => {g | w056596 D 1 (g.1 *ᵥ y) (p i)}) (fun i => {g | 0 < m i ∧ v974390 D (p i) (g.1 *ᵥ y) ≤ c ^ 2})
    m (fun i => (MeasurableSet.const _).inter (isClosed_le (cd _) continuous_const).measurableSet) (fun g => ?_) fun i g b => ?_).trans ?_⟩
  · obtain ⟨γ, a, i, b, d⟩ := v1 _ ((v905798 g).2 y hy)
    exact ⟨⟨_, w332386 hu a⟩, ⟨γ, a, rfl⟩, i, b, show w056596 D 1 ((w656176 ℝ γ * g.1) *ᵥ y) _ from mulVec_mulVec y _ g.1 ▸ d⟩
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    exact ((v2 i).2 _ b).trans (Function.Embedding.encard_le ⟨fun γ => ⟨⟨_, w332386 hu γ.2.1⟩, ⟨γ, γ.2.1, rfl⟩, e,
      show v974390 D (p i) ((w656176 ℝ γ.1 * g.1) *ᵥ y) ≤ c ^ 2 by rw [← mulVec_mulVec]; exact γ.2.2.2⟩, fun a b e =>
        Subtype.ext (Units.ext (Matrix.map_injective (Int.cast_injective (α := ℝ)) (congrArg (·.1.1) e)))⟩)
  refine (ENNReal.tsum_le_tsum (g := fun i => ν {g | v974390 D y (g.1 *ᵥ y) ≤ c ^ 2} * ENNReal.ofReal (m i : ℝ)⁻¹) fun i => ?_).trans ?_
  · obtain e | e := Nat.eq_zero_or_pos (m i)
    · simp [e]
    obtain ⟨v, -, k, -⟩ := ((gp.out D).2.2.2.2 y hy).2.2.1 _ (v2 i).1
    obtain ⟨g, k⟩ : ∃ g : w744754 D, p i = g.1 *ᵥ y := ⟨⟨_, (gp.out D).2.1 v⟩, k⟩
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 e), ENNReal.ofReal_natCast, ← div_eq_mul_inv, ← measure_preimage_mul ν g]
    exact ENNReal.div_le_div_right (measure_mono fun a b => by
      have : v974390 D (p i) ((g.1 * a.1) *ᵥ y) ≤ c ^ 2 := b.2
      rwa [k, ← mulVec_mulVec, w268179] at this) _
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_sum]
  exact mul_le_mul_right (iSup_le fun s => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (v3 s)) _

end w581521.w926680.M
