import P.M63090
set_option autoImplicit false
noncomputable section
namespace w341306.w776185.w367924
variable {ι V : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem lift {S κ : Type} [AddCommGroup S] [Module ℂ S] (co : S →ₗ[ℂ] κ → V) (inj : Function.Injective co) (L : κ → V → V) (hL : ∀ α, IsLinearMap ℂ (L α)) (s : κ → κ)
    (h : ∀ u, ∃ v, co v = fun α => L α (co u (s α))) : ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = L α (co u (s α)) := by
  choose X hX using h
  exact ⟨⟨⟨X, fun u v => inj (funext fun α => by simp [hX, (hL α).map_add])⟩, fun c u => inj (funext fun α => by simp [hX, (hL α).map_smul])⟩, fun u => congrFun (hX u)⟩

def wt (α : ι → ℕ) : ℝ := 1 + ∑ i, (α i : ℝ)
def w731513 (f : (ι → ℕ) → V) : Prop := ∀ j : ℕ, Summable fun α => wt α ^ j * ‖f α‖ ^ 2

theorem w725154 (α : ι → ℕ) (i : ι) : (α i : ℝ) + 1 ≤ wt α ∧ wt (α + Pi.single i 1) = wt α + 1 := by
  refine ⟨(add_comm _ _).trans_le (add_le_add le_rfl (Finset.single_le_sum (f := fun i => (α i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))), ?_⟩
  simp only [wt, Pi.add_apply, ← Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true]
  push_cast
  ring

omit [DecidableEq ι] in
theorem w369883 (α : ι → ℕ) : 0 ≤ wt α := by unfold wt; positivity

theorem v728589 (t : ℝ) (ht : 0 ≤ t) (v : V) : ‖((Real.sqrt t : ℝ) : ℂ) • v‖ ^ 2 = t * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg t), Real.sq_sqrt ht]

omit [DecidableEq ι] [InnerProductSpace ℂ V] in
theorem v832321 {f g : (ι → ℕ) → V} (C : ℝ) (hf : w731513 f) (h : ∀ α, ‖g α‖ ≤ C * ‖f α‖) : w731513 g := fun j =>
  ((hf j).mul_left (C ^ 2)).of_nonneg_of_le (fun α => mul_nonneg (pow_nonneg (w369883 α) j) (sq_nonneg _)) fun α => by
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h α) 2) (pow_nonneg (w369883 α) j)

theorem v105279 {f : (ι → ℕ) → V} (hf : w731513 f) (i : ι) : w731513 fun α => ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • f (α + Pi.single i 1) := fun j =>
  ((hf (j + 1)).comp_injective (add_left_injective (Pi.single i 1))).of_nonneg_of_le (fun α => mul_nonneg (pow_nonneg (w369883 α) j) (sq_nonneg _)) fun α => by
    obtain ⟨h1, h2⟩ := w725154 α i
    have := w369883 α
    rw [Function.comp_apply, v728589 _ (by positivity), h2, pow_succ _ j, mul_assoc]
    gcongr <;> linarith

theorem up {f : (ι → ℕ) → V} (hf : w731513 f) (i : ι) : w731513 fun α => ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • f (α - Pi.single i 1) := fun j => by
  refine ((add_left_injective (Pi.single i 1)).summable_iff fun α h => ?_).1 (((hf (j + 1)).mul_left (2 ^ j)).of_nonneg_of_le
    (fun α => mul_nonneg (pow_nonneg (w369883 _) j) (sq_nonneg _)) fun α => ?_)
  · have : α i = 0 := by_contra fun n => h ⟨α - Pi.single i 1, tsub_add_cancel_of_le fun l => by
      rcases eq_or_ne l i with rfl | e
      · rw [Pi.single_eq_same]
        exact Nat.pos_of_ne_zero n
      · simp [e]⟩
    simp [this]
  · obtain ⟨h1, h2⟩ := w725154 α i
    have := w369883 α
    have h3 : (0 : ℝ) ≤ α i := Nat.cast_nonneg _
    rw [Function.comp_apply, v728589 _ (Nat.cast_nonneg _), h2, add_tsub_cancel_right, Pi.add_apply, Pi.single_eq_same, Nat.cast_succ, pow_succ _ j, mul_assoc, ← mul_assoc (2 ^ j), ← mul_pow]
    gcongr
    linarith

theorem v044035 {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ V] (co : S →ₗ[ℂ] (ι → ℕ) → V) (inj : Function.Injective co) (w510753 : ∀ f, (∃ u, co u = f) ↔ w731513 f) :
    (∀ i, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)) ∧
    (∀ i, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)) ∧
    (∀ k : ℕ, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = if ∑ i, α i < k then co u α else 0) ∧ ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α) := by
  have w460362 (u) : w731513 (co u) := (w510753 _).1 ⟨u, rfl⟩
  refine ⟨fun i => lift co inj (fun α v => ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • v) (fun _ => IsLinearMap.isLinearMap_smul _) (· + Pi.single i 1) fun u => (w510753 _).2 (v105279 (w460362 u) i),
    fun i => lift co inj (fun α v => ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • v) (fun _ => IsLinearMap.isLinearMap_smul _) (· - Pi.single i 1) fun u => (w510753 _).2 (up (w460362 u) i),
    fun k => lift co inj (fun α v => if ∑ i, α i < k then v else 0) (fun α => ⟨fun _ _ => by split_ifs <;> simp, fun _ _ => by split_ifs <;> simp⟩) (fun α => α) fun u =>
      (w510753 _).2 (v832321 1 (w460362 u) fun α => by split_ifs <;> simp),
    fun T => lift co inj (fun _ => T) (fun _ => T.isLinear) (fun α => α) fun u => (w510753 _).2 (v832321 _ (w460362 u) fun α => (LinearMap.toContinuousLinearMap T).le_opNorm _)⟩
end w341306.w776185.w367924

namespace w341306.w776185

theorem w787079 : w942211 := by
  intro ι V S _ _ _ _ _ _ _ co h
  have inj : Function.Injective co := (injective_iff_map_eq_zero co).2 fun u e => by
    have := h.inner u u
    simp only [e, Pi.zero_apply, inner_zero_left] at this
    exact inner_self_eq_zero.1 (this.unique hasSum_zero)
  obtain ⟨h1, h2, h3, h4⟩ := w367924.v044035 co inj h.range
  choose c hc using h1
  choose c' hc' using h2
  choose π hπ using h3
  exact ⟨inj, ⟨c, c', π, hc, hc', hπ⟩, h4⟩
end w341306.w776185
