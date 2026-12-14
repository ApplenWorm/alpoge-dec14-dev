import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w147839.w414841 (cl : w325526) {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (P : w877358 k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.v010477 P.v901826 N f := by
  obtain ⟨φ, hφ, -⟩ := cl.w695463 k F P P.v901826 (P.w768506 cl.w477299)
  have e : ∀ f, (φ f).coeff N = P.v010477 P.v901826 N f := fun f => by
    have h : (Function.support fun i => P.v010477 P.v901826 i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.v121985 f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, w877358.v891008, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem w687634 : w289284 := by
  intro cl hm hH hR w513829 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.w931005) (N : ℤ) => w147839.w414841 cl β.2 N
  have : Finite {p : S.w931005 × ℕ // p.1 ∈ S.w076362 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.w076362 ×ˢ Finset.range (S.w076362.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, w713276⟩ := hH L (∀ i, S.K i) {p : S.w931005 × ℕ // p.1 ∈ S.w076362 ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.w785338 X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := w513829 L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.w069986 L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((w927731 on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (w843165 on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => w713276 p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact w713276 p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end w439130.w902588.v878938
