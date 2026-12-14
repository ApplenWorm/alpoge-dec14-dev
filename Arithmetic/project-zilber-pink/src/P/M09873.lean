module
public import P.M52190
public import P.M72478
public import P.M38826

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace w883580
namespace w015655

def w068939 (g : w566519) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ

theorem w706957 (g : w566519) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.w890138.le)) g.w751549.le
    simp only [w566519.w158275, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.w890138.le)) g.w751549.le
    simp only [w566519.w158275, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem w609135 (g : w566519) (i j : ℕ) (μ : ℝ) :
    (g.w158275 i).indicator (1 : ℝ → ℝ) μ * (g.w158275 j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.w158275 i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.w158275 i <;> simp [h1]
  · have hd := w706957 g h
    by_cases h1 : μ ∈ g.w158275 i
    · have h2 : μ ∉ g.w158275 j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem w066573 (g : w566519) (u v : ℕ → ℝ) (μ : ℝ) :
    w068939 g u μ * w068939 g v μ = w068939 g (fun i => u i * v i) μ := by
  unfold w068939
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.w158275 j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := w609135 g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ * (v i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.w158275 i).indicator (1 : ℝ → ℝ) μ * (g.w158275 i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.w158275 i).indicator (1 : ℝ → ℝ) μ * (v j * (g.w158275 j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.w158275 i).indicator (1 : ℝ → ℝ) μ * (g.w158275 j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem w732691 (g : w566519) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.w751549 (Real.exp_pos _)

theorem w899067 (g : w566519) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.w890138])) g.w751549.le

theorem w169646 (g : w566519) (i : ℕ) :
    (fun μ : ℝ => (g.w158275 i).indicator (1 : ℝ → ℝ) μ / μ) = (g.w158275 i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.w158275 i <;> simp [h]

theorem w740198 (g : w566519) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.w158275 i) := by
  have hlo := w732691 g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [w566519.w158275, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem w504552 (g : w566519) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.w158275 i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [w169646]
  exact ((w740198 g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem w874096 (g : w566519) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.w158275 i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := w732691 g i
  have hle := w899067 g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.w158275 i = g.w158275 i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [w566519.w158275, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.w158275 i) := by unfold w566519.w158275; exact measurableSet_Ioc
  rw [w169646, setIntegral_indicator hm, hsub]
  have ht : g.w158275 i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [w566519.w158275]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.w751549.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem w799998 (g : w566519) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), w068939 g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => w068939 g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.w158275 i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [w068939, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, w874096]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (w504552 g i).const_mul _


theorem w093750 (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem w102677 {g : w566519} (S : v088177 g) (m : ℕ) (μ : ℝ) :
    ((S.w321324 m μ : ℝ≥0) : ℝ) = w068939 g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold v088177.w321324 w068939
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem w023534 (g : w566519) (S : v088177 g) (hi s : ℝ) (P : ℕ) (w056814 : ℝ) (k m : ℕ) (μ : ℝ) :
    ((w775606 g S hi s P w056814 k m μ : ℝ≥0) : ℝ) =
      w068939 g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold w775606 w068939
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem w156719 {g : w566519} (S S' : v088177 g) (hi s : ℝ) (P : ℕ) (w056814 : ℝ) (k n : ℕ) :
    w081091 n S.w321324 (w775606 g S' hi s P w056814 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * w726018 g S' hi s P i / w056814).toNNReal : ℝ≥0) : ℝ) := by
  unfold w081091
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [w102677, w023534, w066573]
  exact w799998 g _

theorem w948958 (g : w566519) (S' : v088177 g) (hi s : ℝ) (P : ℕ) (w056814 : ℝ) (k n : ℕ) :
    w604244 n (w775606 g S' hi s P w056814 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * w726018 g S' hi s P i / w056814).toNNReal : ℝ≥0) : ℝ) := by
  unfold w604244
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [w023534]
  exact w799998 g _

theorem w383875 (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem w705114 {g : w566519} (S : v088177 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ w726018 g S hi s P i := by
  unfold w726018
  split_ifs
  · exact le_min (w732691 g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem w353671 {g : w566519} (S : v088177 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (w726018 g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold w726018
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have w617967 : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ w617967.le, mul_div_cancel₀ _ w617967.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem w706765 {g : w566519} (S : v088177 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {w056814 : ℝ} (w106705 : 0 < w056814) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.w464261 hi s P = w056814 * (w081091 n S.w321324 (w775606 g S hi s P w056814 0) -
      w604244 n (w775606 g S hi s P w056814 1)) := by
  rw [w156719, w948958]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814 := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (w705114 S hi hs P i))
      w106705.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold v088177.w464261
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← w353671 S hi hs P i, ← w383875 (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end w015655
end w883580
