import P.M68327
import P.M19469

noncomputable section
namespace w439130.v861911
open w313156 w351061 NumberField Height MvPolynomial Module V V.v878938 V.v878938.v249888

theorem w655288 : w332274 := by
  intro 𝒟 err w737560 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := w737560 M.P
    {k : S.Frame // (∀ i, v812463 M k i ≠ 0) ∧ M.P.w965591 (v812463 M k) ≠ 0} (fun k => v812463 M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.w107538 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (v812463 M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ w418463 x v z hx _ hG hq hX a b ha hb
  have w221785 : ∀ l, w271602 z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have w701051 : ∀ j l, M.P.w107538 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.w107538 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (v812463 M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (v812463 M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have w197245 : ∀ j l, w271602 z (M.P.w107538 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, w701051 j l⟩) = v (M.free j).1 := by
      refine w103525 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, w701051 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, w701051 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have w573381 := w271602.v078602 Finset.univ fun l =>
          (w271602.aeval w221785 (pderiv l (S.ρ i))).mul (w271602.v850030 (z := z) ⟨_, w701051 j l⟩)
        rw [← w936188, M.zero i, map_zero] at w573381
        rw [← w573381.v500185]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨w701051 j l, congrFun hw l⟩
  have hU : ∀ k i, w271602 z (v812463 M k i) (S.w794167 lead x k (M.free i)) := by
    intro k i
    simp only [v812463, System.w794167, div_eq_mul_inv]
    exact ((w221785 _).mul ((w221785 _).v308409 (hinv _))).add (w271602.natCast _)
  have w513829 : ∀ k, w271602 z (M.P.w965591 (v812463 M k)) (S.w105166 lead x v k) := by
    intro k
    have h := w271602.det (z := z) (M := Matrix.of fun i j => M.P.w107538 j (v812463 M k i) / v812463 M k i)
      fun i j => w228253 (M.P.w107538 j) (k.2.2 (M.free i) : ℕ) (w221785 _) (w221785 _) (hinv _) (w197245 j _)
        (w197245 j _) (hUinv k i)
    refine h.v498551 ?_
    rw [System.w105166, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have w847363 : ∀ k, (S.w105166 lead x v k ≠ 0 ∧ ∀ t, S.w794167 lead x k t ≠ 0) →
      (∀ i, v812463 M k i ≠ 0) ∧ M.P.w965591 (v812463 M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.v500185
    · have h := w513829 k
      rw [h0] at h
      exact h.v500185
  have key := hC F w418463 z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, w847363 _ (ha w)⟩) (fun w => ⟨b w, w847363 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold w449595
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(w513829 (a w)).v994837]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.w794167 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (v812463 M (b w) i)) ≠ 1 := by
      have w573381 : ∀ i, z.val (v812463 M (b w) i) = S.w794167 lead x (b w) (M.free i) := fun i => (hU (b w) i).v994837
      simp only [w573381]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(w513829 (b w)).v994837]
    by_cases h : ∃ t, w (S.w794167 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end w439130.v861911
