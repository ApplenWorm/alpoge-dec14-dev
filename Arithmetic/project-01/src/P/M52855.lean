import P.M20782
import P.M55792

set_option autoImplicit false
namespace w675311
open MvPolynomial

theorem w169941 : w566127 → w341306.w752521 → w238359 → w962545 → Base := by
  intro w537204 w107538 w302158 sl s N c d k K _ _ _ _ F hF
  have w582664 := w537204.w547636
  obtain ⟨g, I, hg⟩ := w302158 s N c d k (AlgebraicClosure K) ⊤ (map (algebraMap K _) F) (fun _ => ValuationSubring.mem_top _) hF
  clear hF
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (map (algebraMap K (AlgebraicClosure K)) F) =
        map (algebraMap K (AlgebraicClosure K)) F := fun σ => by
    rw [map_map]
    congr 2
    ext x
    exact σ.commutes x
  generalize map (algebraMap K (AlgebraicClosure K)) F = F' at hg hfix ⊢
  have w734129 : ∀ (D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K)) α,
      (w814801 D (w547636 g.val F')).coeff α = D ((w547636 g.val F').coeff α) :=
    fun D => ((w582664 s N _ (w547636 g.val F')).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨p, τ, h1, h2⟩ := w341306.w553107.w265185 (k := k) (K := K) (L := AlgebraicClosure K)
    (fun D y hy => ((w107538 k _).1 _ y).1 hy D fun _ hs => hs) (w547636 g.val F').support
    (fun α => (w547636 g.val F').coeff α) (fun D hD α _ σ => by
      have e : w547636 (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g).val
          (w547636 g.val F') = map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (w547636 g.val F') := by
        rw [(w582664 s N _ F').2.1, ← Units.val_mul, mul_inv_cancel_left, ((w582664 s N _ F').2.2.2.2.2.1 _ _).1, hfix]
        rfl
      have w721173 : v107955 k ⊤ (w547636 g.val F')
          (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g) I := by
        refine ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, fun q => ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hg.2.1 q
          refine ⟨a, ?_⟩
          rw [e, coeff_map, ← ha, IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
          exact (σ.commutes _).symm
        · rw [e, ((w582664 s N _ (w547636 g.val F')).2.2.2.2.2.1 _ _).2.2.1]
          apply w341306.w553107.w135425
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]
          intro h0
          have h3 := hg.2.2
          rw [h0, map_zero] at h3
          exact zero_ne_one h3
      obtain ⟨c, -, hc⟩ := (sl s N k _ ⊤ _ _ I w721173 fun _ => ValuationSubring.mem_top _).1 α
      have h4 := hc D
      rw [e, coeff_map] at h4
      refine Eq.trans h4 (Finset.sum_eq_zero fun β hβ => ?_)
      rw [hD β hβ, mul_zero])
  have z : ∀ α, (0 : w572068 s N (AlgebraicClosure K)).coeff α = 0 := fun _ => by simp
  refine ⟨p, τ, g, I, h1, hg, fun D => (h2 D).trans ⟨fun h => ?_, fun h α _ => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun α => (w734129 D α).trans (Eq.trans ?_ (z α).symm)
    by_cases hα : α ∈ (w547636 g.val F').support
    · exact h α hα
    · rw [notMem_support_iff.1 hα, map_zero]
  · rw [← w734129, h, z]

end w675311
