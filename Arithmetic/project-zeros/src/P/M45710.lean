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
  obtain ⟨rfl, -⟩ := w226869.w724469 e
  exact Finset.disjoint_left.1 h hn hn'
theorem w264352 (x x' : w142571 v642603) : (x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp [w142571.pull, w142571.add, ht]
  rfl

private theorem w319390 {x : w142571 v642603} {t : ℝ} (ht : 0 < t) :
    x.pull k t = Setoid.comap (v642603.approx k) (x t) := by
  simp only [w142571.pull, not_le.2 ht, ↓reduceIte]

private theorem w706995 {J : Finset w656522} {y z : w142571 w656522} (hy : y.v887503) {s : ℝ}
    (hs : s ≤ 0) (hz : z.v887503) (hzJ : z.w892331 J) (t : ℝ) : y.v377247 J s ≤ z.v377247 J t := by
  rw [w226869.w922731 hy hs]
  rcases le_or_gt t 0 with ht | ht
  · rw [w226869.w922731 hz ht]
  · exact (w226869.w845438 hzJ ht).symm ▸ hzJ.pos t ht

set_option linter.unusedVariables false in
theorem w817803 (hx : x.v887503) (hx' : x'.v887503) (h : w882850 I x x') :
    w882850 (v642603.v923614 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨hI, hI', hc⟩ := h
  obtain ⟨c, w513829⟩ := w226869.w820327 k hI
  obtain ⟨c', hJ'⟩ := w226869.w820327 k hI'
  refine ⟨w513829, hJ', fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · exact Or.inl (w706995 c hs c' hJ' t)
  rcases le_or_gt t 0 with ht | ht
  · exact Or.inr (w706995 c' ht c w513829 s)
  rw [w226869.w845438 w513829 hs, w226869.w845438 hJ' ht, w319390 k hs, w319390 k ht]
  have e := hc s t
  rw [w226869.w845438 hI hs, w226869.w845438 hI' ht] at e
  exact e.imp (fun e => w226869.v698166 _ e) (fun e => w226869.v698166 _ e)
theorem w053655 (hx : x.v887503) (hx' : x'.v887503) (h : w882850 I x x') :
    Tendsto (fun k => w401833 (v642603.v923614 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (w401833 I x x')) :=
  w226869.w053655 hx hx' h.1 h.2.1
end w142571

theorem w915910.w470586 (m : w915910 w656522) {x : w142571 v642603} (hx : x.v887503) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, hI⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hF⟩ := w226869.w669690 m hI (half_pos hε)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ n ∈ I, w855532.size n : ℝ) / δ) one_lt_two
  refine ⟨k, fun n hn => ?_⟩
  have w513829 : v642603.v923614 k I ⊆ v642603.v923614 n I := w226869.w633829 hn subset_rfl
  rw [div_lt_iff₀ hδ] at hk
  rw [w226869.w020657, w226869.w020657, dist_comm]
  refine lt_of_le_of_lt (hF (v642603.v923614 n I) (v642603.approx k) (v642603.approx n)
    (w226869.w148986 w513829) (w226869.w148986 subset_rfl)
    ((w226869.w247093 hn w513829).trans ?_)) (half_lt_self hε)
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem w915910.w831673 (m : w915910 w656522) {I : Finset v642603} {g : Equiv.Perm (v257026 v642603)}
    (hg : Renaming g I) : ∃ h : ℕ → Equiv.Perm (v257026 w656522), (∀ k, w663204 (h k)) ∧
      ∀ x : w142571 v642603, x.v887503 → x.w892331 I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, hh, hlim⟩ := w226869.w595061 hg
  refine ⟨h, fun k => ⟨_, hh k⟩, fun x _ hx => Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hF⟩ := w226869.w669690 m hx (half_pos hε)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have e₁ : (x.move g).pull k = w226869.w056483 (g.symm ∘ v642603.approx k) x := rfl
  rw [e₁, w226869.w020657, w226869.w941946, Real.dist_0_eq_abs,
    abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt (hF (v642603.v923614 k I) _ _ (fun ω ω' hω => ?_) (fun ω ω' hω => ?_) ?_)
    (half_lt_self hε)
  · exact (Renaming.v308409 hg).2 _ _ (w226869.w148986 subset_rfl hω)
  · exact w226869.w148986 subset_rfl ((Renaming.v308409 (hh k)).2 _ _ hω)
  · exact (le_abs_self _).trans (by simpa using (hK k hk).le)

end w357961
