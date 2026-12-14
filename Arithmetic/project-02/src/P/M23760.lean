import P.M26430

namespace w439130.w902588

open scoped NNReal

namespace w175226

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r s : ℕ}

theorem w193902 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : w430315 b ν (Fin.append e e')) (c : Fin r → Ω) (d : Fin s → Ω) :
    ν (∑ i, c i • e i + ∑ j, d j • e' j) =
      (Finset.univ.sup fun i => b (c i)) ⊔ Finset.univ.sup fun j => b (d j) := by
  have hsum : ∑ i, Fin.append c d i • Fin.append e e' i = ∑ i, c i • e i + ∑ j, d j • e' j := by
    simp [Fin.sum_univ_add]
  rw [← hsum, h (Fin.append c d)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i =>
      simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i))
    | right j =>
      simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (d j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.castAdd s i))
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.natAdd r j))

end w175226

open w175226 in
theorem w346113 : w847089 := by
  intro hS Ω V V' _ _ _ _ _ b ν f W hW
  obtain ⟨r, s, e, e', w671154, w217322, w041700⟩ := hS Ω V b ν W (W ⊓ LinearMap.ker f) hW inf_le_left
  have w185869 : ∀ i, e i ∈ W ⊓ LinearMap.ker f := fun i => w671154 ▸ Submodule.subset_span ⟨i, rfl⟩
  have w939756 : ∀ j, e' j ∈ W := fun j => w217322 ▸ Submodule.subset_span ⟨Fin.natAdd r j, by simp⟩
  have w477261 : Submodule.span Ω (Set.range fun j => f (e' j)) = W.map f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e' j, w939756 j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, ← w217322, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        have h0 : f (e i) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (w185869 i)).2
        simp [h0]
      | right j =>
        simpa using Submodule.subset_span (R := Ω) (s := Set.range fun j => f (e' j)) ⟨j, rfl⟩
  have w036682 : ∀ a : Fin s → Ω, ∑ j, a j • e' j ∈ W ∧ f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) ∧
      ν (∑ j, a j • e' j) = v687809 ν f W (∑ j, a j • f (e' j)) ∧
      ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
    intro a
    have w480611 : ∑ j, a j • e' j ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w939756 j)
    have w124974 : f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) := by simp
    have hnorm : ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
      simpa using w193902 w041700 (fun _ => 0) a
    refine ⟨w480611, w124974, ?_, hnorm⟩
    symm
    refine IsLeast.csInf_eq ⟨⟨_, w480611, w124974, rfl⟩, ?_⟩
    rintro _ ⟨v, w002246, hfv, rfl⟩
    have hmem : v - ∑ j, a j • e' j ∈ W ⊓ LinearMap.ker f :=
      ⟨Submodule.sub_mem _ w002246 w480611, by simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hfv, w124974, sub_self]⟩
    rw [← w671154] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have w573381 : v = ∑ i, c i • e i + ∑ j, a j • e' j := by rw [hc, sub_add_cancel]
    rw [w573381, w193902 w041700, hnorm]
    exact le_sup_right
  refine ⟨⟨s, fun j => f (e' j), w477261, fun a => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := w036682 a
    rw [← h1, h2]
  · rw [← w477261] at hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
    obtain ⟨hW', hf, h1, -⟩ := w036682 a
    exact ⟨_, hW', hf, h1⟩

end w439130.w902588
