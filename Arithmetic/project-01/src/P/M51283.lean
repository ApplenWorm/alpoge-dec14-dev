module
public import P.M43297

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 w439130.w364882.Order

theorem w243047 : w094432 := by
  intro hTR G G' hL hS hK E g z D O hz hD hD0 hO hint
  classical
  have hG : w767388 G := hL.1
  have w571516 := hS.1.1
  have hR := hS.1.2.1
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · obtain ⟨a, -, h1⟩ := (w702140 hO).mp O.one_mem
      simp at h1
    · exact h
  have w333658 := hz.2.2 ⟨0, hg⟩
  have w986095 : ∀ i, w854558 (G g) E.y (E.y i) := (w571516 E g _ _ w333658 w333658).2.2.2.2.1
  have hle : ∀ i k, i ≤ k → G^[i] g ≤ G^[k] g := fun i k hik => hG.w324033 hik le_rfl
  obtain ⟨j, hjs, w513829⟩ := w471005 E hTR hG hS hK hz hD hD0 hO hint
  have w579870 : aeval E.y D ≠ 0 := by
    intro h
    apply hD0
    have h' : aeval E.y (map (algebraMap ℤ ℚ) D) = 0 := by
      rw [aeval_map_algebraMap (R := ℤ) (A := ℚ)]; exact h
    have h0 := (algebraicIndependent_iff.mp E.indep) _ h'
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
  have w924089 : aeval E.y D ∈ O := by simpa using hint 1 (one_mem _) isIntegral_one
  have hds : w854558 (G^[13] g) E.y (aeval E.y D) :=
    w968506 (w722959 hR E w986095 (w586498 hD (hle 0 1 (by norm_num)))) (hle 2 13 (by norm_num))
  obtain ⟨w, hws, w901049⟩ := w671404 E hG hS hK (s := G^[13] g) hO w579870
    (J := {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}) w513829 ⟨w924089, 1, 1, O.one_mem, by simp⟩
    (fun x hx => hx.1) (hg.trans_le (hle 0 13 (by norm_num))) (hz.1.trans (hle 0 13 (by norm_num)))
    (hle 0 13 (by norm_num)) (hle 9 13 (by norm_num))
    (fun k => w968506 (hz.2.2 k) (hle 0 13 (by norm_num))) hjs hds
  have hn : G (G^[3] (G^[13] g)) ≤ G' g := hL.le (i := 17) (le_of_eq rfl) (by norm_num)
  have h0 : w854558 (G' g) E.y (0 : E.K) := by
    have h := (w571516 E g _ _ w333658 w333658).2.2.2.2.2 0 (by simp)
    simpa using w968506 h (hL.le (i := 1) le_rfl (by norm_num))
  refine ⟨fun r => if h : (r : ℕ) < G (G^[3] (G^[13] g)) then w ⟨r, h⟩ else 0, ⟨?_, by simp, ?_⟩, ?_⟩
  · exact hz.1.trans (hL.le (i := 0) le_rfl (by norm_num))
  · intro r
    dsimp only
    split_ifs with h
    · exact w968506 (hws _) (hL.le (i := 23) (le_of_eq rfl) (by norm_num))
    · exact h0
  · rw [← w901049]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      split_ifs with h
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine Submodule.subset_span ⟨⟨r, r.2.trans_le hn⟩, ?_⟩
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd r.2 h

end w439130.w364882
