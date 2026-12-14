module
public import P.M52190

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580

private theorem w503556 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) :
    v108763 j I m μ = if m < j then I.indicator 1 μ else 0 := by
  unfold v108763
  split_ifs <;> rfl

private theorem w566519.w365579 (g : w566519) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.w158275 i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) g.w751549
  nlinarith [g.w890138]

private theorem w566519.w116708 (g : w566519) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.w158275 i) (h' : μ ∈ g.w158275 i') :
    i = i' := by
  have key : ∀ {k l : ℕ}, k < l → μ ∈ g.w158275 k → μ ∈ g.w158275 l → False := by
    intro k l w794563 hk hl
    have w171090 : ((k : ℝ) + 1) ≤ l := by exact_mod_cast w794563
    have : g.β * Real.exp ((k + 1) * g.η) ≤ g.β * Real.exp (l * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right w171090 g.w890138.le))
        g.w751549.le
    exact absurd (hk.2.trans this) (not_le.mpr hl.1)
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact (key hlt h h').elim
  · exact heq
  · exact (key hgt h' h).elim

private theorem w560364 {b : ℕ → ℝ≥0} (hb : ∀ k, b (k + 1) ≤ b k) (m k : ℕ) :
    ∑ j ∈ Finset.range k, (b j - b (j + 1)) * (if m < j + 1 then (1 : ℝ≥0) else 0) =
      b m - b (max m k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases lt_or_ge k m with h | h
    · have h1 : ¬ m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_left h.le, max_eq_left (by omega : k + 1 ≤ m)]
      simp
    · have h1 : m < k + 1 := by omega
      simp only [h1, ↓reduceIte]
      rw [max_eq_right h, max_eq_right (by omega : m ≤ k + 1), mul_one]
      exact tsub_add_tsub_cancel (antitone_nat_of_succ_le hb h) (hb k)

theorem w566519.w616240.w528481 {g : w566519} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (hg : g.w616240 a)
    (m : ℕ) (μ : ℝ) :
    a m μ = ∑ p ∈ Finset.range g.K ×ˢ Finset.range n,
      (a p.2 (g.β * Real.exp ((p.1 + 1) * g.η)) - a (p.2 + 1) (g.β * Real.exp ((p.1 + 1) * g.η))) *
        v108763 (p.2 + 1) (g.w158275 p.1) m μ := by
  rw [Finset.sum_product]
  by_cases hex : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · set R := g.β * Real.exp ((i₀ + 1) * g.η)
      have hR : R ∈ g.w158275 i₀ := g.w365579 i₀
      have w107972 : ∀ j ∈ Finset.range n, (a j R - a (j + 1) R) * v108763 (j + 1) (g.w158275 i₀) m μ =
          (a j R - a (j + 1) R) * (if m < j + 1 then (1 : ℝ≥0) else 0) := by
        intro j _
        rw [w503556, Set.indicator_of_mem hμ, Pi.one_apply]
      rw [Finset.sum_congr rfl w107972, w560364 (b := fun k => a k R)
        (fun k => ha.2.2.1 k R), hg.1 m i₀ hi₀ μ hμ R hR]
      have hz : a (max m n) R = 0 := by rw [ha.2.2.2 (max m n) (le_max_right m n)]; rfl
      simp only [hz, tsub_zero]
    · intro i hi w713276
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : μ ∉ g.w158275 i := fun h => w713276 (g.w116708 h hμ)
      rw [w503556, Set.indicator_of_notMem hnot]
      simp
    · intro h
      exact absurd (Finset.mem_range.mpr hi₀) h
  · push Not at hex
    rw [hg.2 m μ hex]
    refine (Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_).symm
    rw [w503556, Set.indicator_of_notMem (hex i (Finset.mem_range.mp hi))]
    simp

end w883580
