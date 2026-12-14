import P.M44677
import P.M70465

noncomputable section

namespace w439130.w902588.w379812

open w439130.w902588
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {v : Valuation Ω ℝ≥0} {μ : V → ℝ≥0}
  {W : Submodule Ω V}

structure w635776 (v : Valuation Ω ℝ≥0) (μ : V → ℝ≥0) (W : Submodule Ω V) : Prop where
  add_le : ∀ x ∈ W, ∀ y ∈ W, μ (x + y) ≤ max (μ x) (μ y)
  smul : ∀ (c : Ω), ∀ x ∈ W, μ (c • x) = v c * μ x
  eq_zero : ∀ x ∈ W, μ x = 0 → x = 0

theorem w635776.w704049 (h : v885827 v μ W) : w635776 v μ W := by
  obtain ⟨r, f, rfl, hf⟩ := h
  refine ⟨fun x hx y hy => hf.v707039 hx hy, fun c x hx => hf.smul c hx, fun x hx h0 => ?_⟩
  obtain ⟨a, rfl⟩ := w430315.v361618 x hx
  rw [hf] at h0
  have ha : ∀ i, a i = 0 := by
    intro i
    have hle := Finset.le_sup (f := fun j => v (a j)) (Finset.mem_univ i)
    rw [h0] at hle
    exact (Valuation.zero_iff v).mp (le_antisymm hle (by positivity))
  simp [ha]

theorem w635776.v558892 (h : w635776 v μ W) : μ 0 = 0 := by
  simpa using h.smul 0 0 W.zero_mem

theorem w635776.v480196 (h : w635776 v μ W) {x : V} (hx : x ∈ W) : μ (-x) = μ x := by
  simpa using h.smul (-1) x hx

theorem w635776.v812981 (h : w635776 v μ W) {ι : Type} (s : Finset ι) (z : ι → V) (hz : ∀ i, z i ∈ W) :
    μ (∑ i ∈ s, z i) ≤ s.sup fun i => μ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.v558892]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (h.add_le _ (hz a) _ (Submodule.sum_mem _ fun i _ => hz i)).trans (max_le_max le_rfl ih)

theorem w635776.v647366 (h : w635776 v μ W) {U : Submodule Ω V} (hU : U ≤ W) {x : V} (hx : x ∈ W)
    (hd : ∀ u ∈ U, μ x ≤ μ (x + u)) {u : V} (hu : u ∈ U) : μ (x + u) = max (μ x) (μ u) := by
  refine le_antisymm (h.add_le x hx u (hU hu)) (max_le (hd u hu) ?_)
  have h1 := h.add_le (x + u) (W.add_mem hx (hU hu)) (-x) (W.neg_mem hx)
  have hs : x + u + -x = u := by abel
  rw [hs, h.v480196 hx, max_eq_left (hd u hu)] at h1
  exact h1

theorem w686564 (hS : w241710 Ω V V v) (hW : v885827 v μ W) {U : Submodule Ω V} (hU : U ≤ W) {y : V}
    (hy : y ∈ W) : ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u') := by
  obtain ⟨r, s, e, e', w494636, w179694, w041700⟩ := hS.sub μ W U hW hU
  rw [← w179694] at hy
  obtain ⟨a, rfl⟩ := w430315.v361618 y hy
  have key : ∀ d : Fin r → Ω, ∑ l, a l • Fin.append e e' l - ∑ i, d i • e i =
      ∑ l, (Fin.append (fun i => a (Fin.castAdd s i) - d i) fun i => a (Fin.natAdd r i)) l •
        Fin.append e e' l := by
    intro d
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, sub_smul, Finset.sum_sub_distrib]
    abel
  refine ⟨∑ i, a (Fin.castAdd s i) • e i, ?_, fun u' hu' => ?_⟩
  · rw [← w494636]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← w494636] at hu'
  obtain ⟨c, rfl⟩ := w430315.v361618 u' hu'
  have w456038 := key fun i => a (Fin.castAdd s i)
  beta_reduce at w456038
  rw [w456038, key c, w041700, w041700]
  apply Finset.sup_le
  intro l _
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · simp
  · refine le_trans (le_of_eq ?_) (Finset.le_sup (Finset.mem_univ (Fin.natAdd r i)))
    simp

end w439130.w902588.w379812
