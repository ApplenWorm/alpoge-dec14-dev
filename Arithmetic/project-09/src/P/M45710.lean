module

public import P.M31343
public import P.M52896
import P.M89919

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w142571
variable {I I' : Finset v642603} {x x' : w142571 v642603} (k : ℕ)
set_option linter.unusedVariables false in
theorem w820327 (hx : x.v887503) (h : x.w892331 I) : (x.pull k).v887503 ∧ (x.pull k).w892331 (v642603.v923614 k I) :=
  w226869.w820327 k h
theorem w305849 (h : Disjoint I I') (k' : ℕ) : Disjoint (v642603.v923614 k I) (v642603.v923614 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := w226869.w394767.1 hb
  obtain ⟨n', hn', j', -, e⟩ := w226869.w394767.1 hb'
  exact Finset.disjoint_left.1 h hn ((w226869.w724469 e).1 ▸ hn')
theorem w264352 (x x' : w142571 v642603) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
set_option linter.unusedVariables false in
theorem w817803 (hx : x.v887503) (hx' : x'.v887503) (h : w882850 I x x') :
    w882850 (v642603.v923614 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := w226869.w820327 k h.1
  obtain ⟨c', w937026⟩ := w226869.w820327 k h.2.1
  refine ⟨on, w937026, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [w226869.w922731 c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [w226869.w922731 c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [w226869.w845438 h.1 hs, w226869.w845438 h.2.1 ht] at this
  rw [w226869.w845438 on hs, w226869.w845438 w937026 ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => w226869.v698166 _ le) fun le => w226869.v698166 _ le
theorem w053655 (hx : x.v887503) (hx' : x'.v887503) (h : w882850 I x x') :
    Tendsto (fun k => w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (w401833 I x x')) :=
  w226869.w053655 hx hx' h.1 h.2.1
end w142571

theorem w915910.w470586 (m : w915910 w656522) {x : w142571 v642603} (hx : x.v887503) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := w226869.w669690 m h (half_pos hε)
  have lim : Tendsto (fun k : ℕ => (∑ n ∈ I, w855532.size n : ℝ) / 2 ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := w226869.w633829 le (subset_refl I)
  rw [dist_comm]
  exact (close (v642603.v923614 k' I) _ _ (w226869.w148986 sub) (w226869.w148986 subset_rfl)
    ((w226869.w247093 le sub).trans hk.le)).trans_lt (half_lt_self hε)
theorem w915910.w831673 (m : w915910 w656522) {I : Finset v642603} {g : Equiv.Perm (v257026 v642603)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (v257026 w656522), (∀ k, w663204 (h k)) ∧
      ∀ x : w142571 v642603, x.v887503 → x.w892331 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, w876644, lim⟩ := w226869.w595061 hg
  refine ⟨h, fun k => ⟨_, w876644 k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := w226869.w669690 m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := w226869.w148986 (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, w226869.w020657 k x, w226869.w941946]
  exact (close (v642603.v923614 k I) (g.symm ∘ v642603.approx k) _ (fun _ _ e => hg.v308409.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((w876644 k).v308409.2 a b e)) hk.le).trans_lt (half_lt_self hε)

end w357961
