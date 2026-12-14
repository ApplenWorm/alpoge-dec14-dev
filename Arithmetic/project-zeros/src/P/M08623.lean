module

public import P.M77540

@[expose] public section

open Filter Topology Set
namespace w357961.v767560.w372068
variable {X : Type*} [MetricSpace X]

section
variable [v767560 X]

theorem w287078 {K : Set X} (h : w258758 K) : w258758 (closure K) := by
  intro x hx y hy t ht
  obtain ⟨u, hu, w960908⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨v, w573381, hvy⟩ := mem_closure_iff_seq_limit.1 hy
  exact mem_closure_of_tendsto (w056797 w960908 hvy tendsto_const_nhds (fun _ => ht) ht)
    (Eventually.of_forall fun n => h _ (hu n) _ (w573381 n) t ht)

theorem w633440 {Y : Type*} [MetricSpace Y] [v767560 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : w248633 (range f) where
  closed := hf.isClosedEmbedding.isClosed_range
  convex := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t ht
    exact ⟨w281695 a b t, w649846 hf.lipschitzWith (hf.dist_eq a b) ht⟩
  ne := range_nonempty f

theorem w716778 {K : Set X} (h : w248633 K) : v767560 K :=
  haveI := h.closed.completeSpace_coe
  { w323410 := fun x y => ⟨⟨mid x.1 y.1, h.convex _ x.2 _ y.2 _ w325004⟩,
      fun z => w283495 x.1 y.1 z.1⟩ }

end

theorem w222485 {x y m : ℕ → X} {a b : X} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) (hm : ∀ n, w037192 (x n) (y n) (1 / 2) (m n)) : CauchySeq m := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  have key : ∀ n k, dist (m n) (m k) ^ 2 ≤ ((dist (x n) (y n) / 2 + dist (x n) (x k)) ^ 2
      + (dist (x n) (y n) / 2 + dist (y n) (y k)) ^ 2) / 2 - dist (x k) (y k) ^ 2 / 4 := by
    intro n k
    have w370229 := dist_triangle (m n) (x n) (x k)
    have ty := dist_triangle (m n) (y n) (y k)
    rw [dist_comm (m n) (x n), (hm n).left w325004] at w370229
    rw [(hm n).right w325004] at ty
    linarith [hm k (m n), pow_le_pow_left₀ dist_nonneg w370229 2, pow_le_pow_left₀ dist_nonneg ty 2]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun p => (le_abs_self _).trans (Real.abs_le_sqrt (key p.1 p.2))) ?_
  have x1 := hx.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have w223984 := hy.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have w838305 := hx.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  have y2 := hy.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  convert (((((x1.dist w223984).div_const 2).add (x1.dist w838305)).pow 2).add
    ((((x1.dist w223984).div_const 2).add (w223984.dist y2)).pow 2) |>.div_const 2
    |>.sub (((w838305.dist y2).pow 2).div_const 4)).sqrt using 2
  · rfl
  · rw [dist_self, dist_self]; ring_nf; simp

theorem w878157 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m,
    ∀ z ∈ D, dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) :
    v767560 X := by
  refine { w323410 := fun x y => ?_ }
  obtain ⟨u, hu, w960908⟩ := mem_closure_iff_seq_limit.1 (hD x)
  obtain ⟨v, w573381, hvy⟩ := mem_closure_iff_seq_limit.1 (hD y)
  choose m hm using fun n => h _ (hu n) _ (w573381 n)
  have w264725 : ∀ n z, dist z (m n) ^ 2 ≤
      (dist z (u n) ^ 2 + dist z (v n) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4 := fun n =>
    hD.induction (hm n) (isClosed_le (by fun_prop) (by fun_prop))
  have w167635 : ∀ n, w037192 (u n) (v n) (1 / 2) (m n) := fun n z => by linarith [w264725 n z]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (w222485 w960908 hvy w167635)
  exact ⟨c, fun z => le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hc).pow 2)
    ((((tendsto_const_nhds.dist w960908).pow 2).add ((tendsto_const_nhds.dist hvy).pow 2)).div_const 2
      |>.sub (((w960908.dist hvy).pow 2).div_const 4)) (w264725 · z)⟩

theorem w473689 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : v767560 E where
  w323410 x y := ⟨(1 / 2 : ℝ) • (x + y), fun z => by
    have := parallelogram_law_with_norm ℝ (z - x) (z - y)
    rw [dist_comm x y]; simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_left x y z,
      show z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • ((z - x) + (z - y)) by module, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith⟩

end w357961.v767560.w372068
