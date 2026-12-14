import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : w753444 L} {V : w815563 F S} {r : ℕ} {e : Fin r → F}

omit [Algebra L Ω] in
theorem w392095 (he : w430315 b (w223440 V.v) e) {c : Fin r → Ω} (hc : ∀ j, b (c j) ≤ 1) (i : S.ι) :
    V.v i (∑ j, c j • e j) ≤ 1 := by
  have h1 : V.v i (∑ j, c j • e j) ≤ w223440 V.v (∑ j, c j • e j) :=
    Finset.le_sup (f := fun k => V.v k (∑ j, c j • e j)) (Finset.mem_univ i)
  rw [he c] at h1
  exact h1.trans (Finset.sup_le fun j _ => hc j)

theorem w680733 (hk : V.w032377 b) (hb : w338792 L b) (he : w430315 b (w223440 V.v) e) (l : Fin r → L)
    (i : S.ι) : V.red i (∑ j, algebraMap L Ω (l j) • e j) = ∑ j, l j • V.red i (e j) := by
  have he1 : ∀ j, V.v i (e j) ≤ 1 := fun j =>
    (Finset.le_sup (f := fun k => V.v k (e j)) (Finset.mem_univ i)).trans (he.apply j).le
  rw [hk.sum i (Fin r) Finset.univ _ fun j _ => by
    rw [hk.smul]; exact (mul_le_mul' (hb.v159485 _) (he1 j)).trans_eq (one_mul 1)]
  exact Finset.sum_congr rfl fun j _ => hk.w048352 i _ (l j) _ (by simp) (he1 j)

theorem w210909 : w000878 := by
  intro hK L Ω F _ _ _ _ _ _ b S V hb hV W U hW hU hint
  have hk : V.w032377 b := hK L Ω F b S V hb hV
  obtain ⟨r, e, hs, he⟩ := hW
  have hfin : finrank Ω W = r := v885827.v596929 he hs
  have w000881 : ∀ i j, V.v i (e j) ≤ 1 := fun i j =>
    (Finset.le_sup (f := fun k => V.v k (e j)) (Finset.mem_univ i)).trans (he.apply j).le
  let y : Fin r → ∀ i, S.K i := fun j i => V.red i (e j)
  have hyU : ∀ j, y j ∈ U := fun j =>
    hint (e j) (hs ▸ Submodule.subset_span ⟨j, rfl⟩) fun i => w000881 i j
  have hli : LinearIndependent L y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg w271445
    by_contra hj
    have w418967 : ∀ i, V.red i (∑ j, algebraMap L Ω (g j) • e j) = 0 := by
      intro i
      rw [w680733 hk hb he g i]
      have := congrFun hg i
      simpa [y, Finset.sum_apply] using this
    have hlt : ∀ i, V.v i (∑ j, algebraMap L Ω (g j) • e j) < 1 := fun i =>
      (hV.w156057 i _ (w392095 he (fun j => hb.v159485 _) i)).1 (w418967 i)
    have hsup : w223440 V.v (∑ j, algebraMap L Ω (g j) • e j) < 1 :=
      (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hlt i
    have w313712 : 1 ≤ Finset.univ.sup fun j => b (algebraMap L Ω (g j)) := by
      have h1 := Finset.le_sup (f := fun j => b (algebraMap L Ω (g j))) (Finset.mem_univ w271445)
      rwa [hb.const (g w271445) hj] at h1
    rw [he] at hsup
    exact absurd hsup (not_lt.2 w313712)
  let y' : Fin r → U := fun j => ⟨y j, hyU j⟩
  have w382661 : LinearIndependent L y' := LinearIndependent.of_comp U.subtype hli
  have hle : r ≤ finrank L U := by simpa using w382661.fintype_card_le_finrank
  refine ⟨hfin ▸ hle, fun hdim z hz => ?_⟩
  have htop : Submodule.span L (Set.range y') = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card w382661, Fintype.card_fin]; omega)
  have hmem : (⟨z, hz⟩ : U) ∈ Submodule.span L (Set.range y') := htop ▸ Submodule.mem_top
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hmem
  refine ⟨∑ j, algebraMap L Ω (l j) • e j, ?_, fun i => ⟨w392095 he (fun j => hb.v159485 _) i, ?_⟩⟩
  · rw [← hs]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [w680733 hk hb he l i]
    have := congrArg (fun q : U => (q : ∀ i, S.K i) i) hl
    simpa [y', y, Finset.sum_apply] using this

end w439130.w902588.w984841
