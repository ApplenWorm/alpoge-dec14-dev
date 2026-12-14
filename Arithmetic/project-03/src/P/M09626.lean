module

public import P.M64137

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w305454
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)

theorem w694808 : Continuous (w082968 v) := by
  unfold w082968
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun w : Matrix ρ κ ℝ => w j i := (continuous_apply i).comp (continuous_apply j)
  exact (h.mul continuous_const).add (Real.continuous_negMulLog.comp h)

def w311708 (sh : κ → ℝ) : Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧ ∀ i, ∑ j, w j i ≤ sh i}

theorem w851446 (sh : κ → ℝ) : IsClosed (w311708 v sh) := by
  have h : ∀ j i, Continuous fun w : Matrix ρ κ ℝ => w j i := fun j i =>
    (continuous_apply i).comp (continuous_apply j)
  simp only [w311708, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun j => isClosed_iInter fun i => isClosed_le continuous_const (h j i)).inter
    ((isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (h j i) continuous_const).inter
    ((isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ => h j i) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (continuous_finsetSum _ fun j _ => h j i) continuous_const)))

theorem w078948 (sh : κ → ℝ) : IsCompact (w311708 v sh) := by
  have hc : IsCompact (Set.Icc (fun _ _ => 0) (fun _ _ => 1) : Set (ρ → κ → ℝ)) := isCompact_Icc
  refine hc.of_isClosed_subset (w851446 v sh) fun w hw => ⟨fun j i => hw.1 j i, fun j i => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hw.1 j i) (Finset.mem_univ i)).trans (hw.2.2.1 j).le

variable {v}

theorem w884668 {sh w029510 : κ → ℝ} {w : Matrix ρ κ ℝ} (h : w492976 v sh w) (le : ∀ i, sh i ≤ w029510 i) :
    w ∈ w311708 v w029510 := ⟨h.nonneg, h.supp, h.row, fun i => (h.col i).trans_le (le i)⟩

theorem w513903 {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ) {w : Matrix ρ κ ℝ}
    (h : w ∈ w311708 v sh) : w492976 v sh w := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i => ?_⟩
  have e : ∑ i, ∑ j, w j i = Fintype.card ρ := by
    rw [Finset.sum_comm]
    simp [h.2.2.1]
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => h.2.2.2 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h.2.2.2 i) (hs.trans e.ge)) i (Finset.mem_univ i)

theorem w631373 {A : Type*} [Nonempty A] {sh : κ → ℝ} (hs : ∑ i, sh i ≤ Fintype.card ρ) (d : A → ℝ≥0∞)
    (h : ∀ a, ∀ ε > 0, ∃ w ∈ w311708 v fun i => sh i + ε,
      d a ≤ ENNReal.ofReal (w082968 v w) + ENNReal.ofReal ε) :
    ∃ w, w492976 v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (w082968 v w) := by
  have one : ∀ a, ∃ w ∈ w311708 v sh, d a ≤ ENNReal.ofReal (w082968 v w) := fun a => by
    choose w hw hd using fun k : ℕ => h a (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have hw₁ : ∀ k, w k ∈ w311708 v fun i => sh i + 1 := fun k =>
      ⟨(hw k).1, (hw k).2.1, (hw k).2.2.1, fun i => ((hw k).2.2.2 i).trans <| by
        have : 1 / ((k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith⟩
    have : FirstCountableTopology (Matrix ρ κ ℝ) := inferInstanceAs (FirstCountableTopology (ρ → κ → ℝ))
    obtain ⟨w₀, h₀, φ, hφ, lim⟩ := (w078948 v _).tendsto_subseq hw₁
    have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ⟨w₀, ⟨h₀.1, h₀.2.1, h₀.2.2.1, fun i => ?_⟩, ?_⟩
    · have hc : Continuous fun w : Matrix ρ κ ℝ => ∑ j, w j i :=
        continuous_finsetSum _ fun j _ => (continuous_apply i).comp (continuous_apply j)
      refine le_of_tendsto_of_tendsto' ((hc.tendsto w₀).comp lim) ?_ fun k => (hw (φ k)).2.2.2 i
      simpa using hε.const_add (sh i)
    · refine ge_of_tendsto' (x := atTop) ?_ fun k => hd (φ k)
      simpa using (ENNReal.tendsto_ofReal (((w694808 v).tendsto w₀).comp lim)).add
        (ENNReal.tendsto_ofReal hε)
  obtain ⟨w₁, h₁, -⟩ := one (Classical.arbitrary A)
  obtain ⟨w, hw, max⟩ := (w078948 v sh).exists_isMaxOn ⟨w₁, h₁⟩ (w694808 v).continuousOn
  refine ⟨w, w513903 hs hw, fun a => ?_⟩
  obtain ⟨w', h', le⟩ := one a
  exact le.trans (ENNReal.ofReal_le_ofReal (max h'))

end w305454
end w357961
