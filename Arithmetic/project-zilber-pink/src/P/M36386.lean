module
public import P.M18546

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580

namespace w531319

theorem w092828 {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end w531319

namespace v298554
variable {g : w566519} {L : ℕ} (t : v298554 g L)

theorem w020987 {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.w721853 i ≤ t.w721853 j := by
  unfold w721853
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem w810189 (i : ℕ) : t.w721853 i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem w134721 (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.w721853 i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.w721853 i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.w020987 hai hi)

end v298554

theorem v298554.w486241 {g : w566519} {L : ℕ} (t : v298554 g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.w274817 L ∧
      t.w114037 L = ∑ d ∈ Finset.range n', v108763 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a w073567 ha using t.w134721
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with w099048
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.w890138.le)) g.w751549.le
  have w429317 : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (w073567 d).trans (not_lt.mp h)
  have w912980 : a n' = L := by
    refine le_antisymm (w073567 n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.w810189 (a n')
    omega
  have w527694 : Monotone fun d => x (a d) := hx.comp w429317
  have w730263 : ∀ i, g.w158275 i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [w566519.w158275, x]
  refine ⟨fun d => x (a d), w527694, fun d => ?_, fun d => ⟨a d, w073567 d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [w912980]
    rfl
  · funext m μ
    have hL' : t.w114037 L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [v298554.w114037]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.w721853 i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [w730263]
      exact w531319.w092828 hx (w073567 m) μ
    rw [hL']
    simp only [Finset.sum_apply, v108763, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [w531319.w092828 w527694 hmn μ, w912980]
    · have ham : a m = L := le_antisymm (w073567 m) (w912980 ▸ w429317 (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end w883580
