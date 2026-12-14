module

public import P.M26065
public import P.M64957
public import P.M50049
public import P.M01645
public import P.M04793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w664613
open w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

namespace w201450

theorem w172477 (g : w566519) {m n : ℕ} (hmn : m ≤ n) (i₀ kl w202795 : ℕ) (α : w536022 1 m) :
    w883580.w849085 n (v193216.w715442 g (κ := 1) i₀ kl w202795 α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold v193216.w715442
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold v193216.w715442
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.w158275 i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold v193216.w715442
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold v193216.w715442
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem w968214 (g : w566519) {m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 1 m) (j : ℕ) (μ : ℝ) :
    v193216.w715442 g (κ := 1) i₀ kl w202795 α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795), μ ∈ g.w158275 i
  · obtain ⟨i, hi, w494011⟩ := hμ
    unfold v193216.w715442
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem w494011, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.w158275 b := fun h => Set.disjoint_left.mp (g.w706957 hb) h w494011
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : v193216.w715442 g (κ := 1) i₀ kl w202795 α j μ = 0 := by
      unfold v193216.w715442
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.w158275 i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end w201450

theorem w773652 {w : w883580.w178017} {sc : w816080} (w890153 : w648824.w841544 sc) (g : w566519) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl w202795 : ℕ) {N₁ : ℕ} [NeZero N₁]
    (w667423 : ∀ α : Unit × Fin (m + 1), w.w514595 sc N₁ (v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (w160814 : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    v922859 sc (sc.τ / sc.T) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (w667423 α).tow223076.tow889322))
      (fun P E => if h : 7 ≤ (P : ℕ) then w883580.Cone.v896483 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (w648824.v670591 sc 6) ∧
    v477383.v542217 (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (w667423 α).tow223076.tow889322)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), w883580.w849085 sc.n (v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), α.2)) :=
    fun α => w201450.w172477 g hmn i₀ kl w202795 _
  obtain ⟨w800729, w775088⟩ := v173046.w658928.w045134 (w := w) (Φ := Unit) (r := m) w890153 N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), α.2)) hst
    (fun α j μ => w201450.w968214 g i₀ kl w202795 _ j μ) w667423 hnm hN (fun _ => w160814)
  refine ⟨?_, w775088⟩
  intro X hX
  refine v052466.w953472.mono sc.ω (w800729 X hX) le_rfl fun P _ h E hE w939143 => ?_
  have key : (if h : 7 ≤ (P : ℕ) then w883580.Cone.v896483 (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • v173046.w720366 P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold v173046.w720366
    split_ifs with h7
    · rw [Finset.univ_unique, w068635]
      have w904687 : w369767 fun o (l : Fin (m + 1)) => E o ((), l) :=
        w369767.v182645 (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : w497057 (w.sys P h7) sc.n (fun l => v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          w883580.Cone.v896483 (w.sys P h7) sc.n (fun l => v193216.w715442 g (κ := 1) i₀ kl w202795 ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [w497057, w085783, w786356, Int.cast_zero, w582252, Matrix.one_mulVec]
      rw [e0]
      exact w883580.Cone.w273869 (w.sys P h7) (fun i => hst ((), i)) _ w904687
    · rw [w903466.v171606]
  beta_reduce
  rw [key]
  exact h E hE w939143

end w920300.v359527.w664613
