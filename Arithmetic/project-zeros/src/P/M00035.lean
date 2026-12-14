module
public import P.M09698
public import P.M52190
public import P.M09873
public import P.M63914

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w243186

open w883580 w883580.w015655

abbrev w566981 (g : w566519) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  w883580.Cone.w398937 n fun μ => ∑ i ∈ Finset.range g.K, (g.w158275 i).indicator 1 μ

theorem w489652 (g : w566519) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = w068939 g (fun _ => 1) μ := by
  unfold w068939
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w093750, one_mul]

theorem w510209 (g : w566519) (μ : ℝ) :
    w068939 g (fun _ => 1) μ * w068939 g (fun _ => 1) μ = w068939 g (fun _ => 1) μ := by
  unfold w068939
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.w158275 j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.w158275 i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.w158275 i := Set.disjoint_left.1 (w706957 g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.w158275 i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem w341441 (g : w566519) (n : ℕ) :
    w081091 n (w566981 g n) (w566981 g n) = n * (g.K * g.η) := by
  unfold w081091
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((w566981 g n m μ : ℝ≥0) : ℝ) * w566981 g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((w566981 g n m μ : ℝ≥0) : ℝ) * w566981 g n m μ / μ) =
        fun μ => w068939 g (fun _ => 1) μ / μ := by
      funext μ
      simp only [w566981, w883580.Cone.w398937, if_pos hm']
      rw [w489652, w510209]
    rw [e, w799998]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem w643833 (g : w566519) (n : ℕ) : w604244 n (w566981 g n) = n * (g.K * g.η) := by
  unfold w604244
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((w566981 g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((w566981 g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => w068939 g (fun _ => 1) μ / μ := by
      funext μ
      simp only [w566981, w883580.Cone.w398937, if_pos hm']
      rw [w489652]
    rw [e, w799998]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def w309839 (g : w566519) (n : ℕ) : v298554 g g.K where
  w785716 := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem w007884 (g : w566519) (n : ℕ) : (w309839 g n).n ≤ n := by
  unfold v298554.n w309839
  try dsimp only
  split_ifs <;> omega

theorem w831821 (g : w566519) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((w309839 g n).trunc (w309839 g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem w108370 (g : w566519) (n : ℕ) :
    ((w309839 g n).trunc (w309839 g n).n).w321324 = w566981 g n := by
  funext m μ
  rw [show ((w309839 g n).trunc (w309839 g n).n).w321324 m μ = ∑ i ∈ Finset.range g.K,
      if m < ((w309839 g n).trunc (w309839 g n).n).f i then 1 * (g.w158275 i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [w566981, w883580.Cone.w398937, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [w831821 g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [w566981, w883580.Cone.w398937, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [w831821 g n (Finset.mem_range.1 hi), if_neg hmn]

end w920300.Filter.w243186
