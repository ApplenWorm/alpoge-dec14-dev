module
public import P.M88671

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial IntermediateField w387988.w897473

private theorem w215420 {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    [Algebra k E] [Algebra K E] [IsScalarTower k K E] (φ : k[X][X]) (t y : K) :
    algebraMap K E (w492717 φ t y) = w492717 φ (algebraMap K E t) (algebraMap K E y) := by
  unfold w492717
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => (aeval_algebraMap_apply E t p).symm

private theorem w181313 {k E : Type} [Field k] [Field E] [Algebra k E] {t b c : E}
    {s : Set E} (hc : c ∈ k⟮t⟯) (hc0 : c ≠ 0) (hb : c * b ∈ Submodule.span k⟮t⟯ s) :
    b ∈ Submodule.span k⟮t⟯ s := by
  have := Submodule.smul_mem _ ((⟨c, hc⟩ : k⟮t⟯)⁻¹) hb
  rwa [Algebra.smul_def, map_inv₀, IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ hc0]
    at this

theorem w323740 : w394011 := by
  intro w477261 hint hgen n k K E _ _ _ _ _ _ _ _ G φ t y r hG w875819 w487160 hr w367731
  obtain ⟨w592256, w217862⟩ := w477261 k K E G t y _ r n hG w875819.1 hr w367731
  set t' := algebraMap K E t
  set y' := algebraMap K E y
  set ℓ := aeval t' G.leadingCoeff
  have w736210 : G ≠ 0 := ne_zero_of_natDegree_gt hG.natDegree_pos
  have hℓ : ℓ ≠ 0 := fun h => w592256 ⟨_, leadingCoeff_ne_zero.2 w736210, h⟩
  have ht : t' ≠ 0 := fun h => w592256 (by rw [h]; exact isAlgebraic_zero)
  have w884784 : ℓ ∈ k⟮t'⟯ := by
    have : ℓ = algebraMap k⟮t'⟯ E (aeval (AdjoinSimple.gen k t') G.leadingCoeff) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [this]
    exact Subtype.mem _
  have w432456 : w492717 G t' y' = 0 := by
    rw [← w215420, show w492717 G t y = 0 from hG.root, map_zero]
  rw [w215420] at w367731
  have h := hgen k E t' (Fin n × Fin 2)
    (fun p => (ℓ * y') ^ (p.1 : ℕ) * (ℓ ^ n * r) ^ (p.2 : ℕ)) (2 * n ^ 2) w592256
    (eq_top_iff.2 <| w217862 ▸ Submodule.span_le.2 ?_)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht w736210 w875819 w487160 w432456 w367731 p.1.2 p.2.2).1)
    (fun p => (hint k E G φ t' y' r n p.1 p.2 ht w736210 w875819 w487160 w432456 w367731 p.1.2 p.2.2).2)
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans_eq (by ring)
  · rintro _ ⟨p, rfl⟩
    refine w181313 (pow_mem w884784 ((p.1 : ℕ) + n * p.2))
      (pow_ne_zero _ hℓ) (Submodule.subset_span ⟨p, ?_⟩)
    simp only [mul_pow, pow_add, pow_mul]
    ring

end w387988.w623502
