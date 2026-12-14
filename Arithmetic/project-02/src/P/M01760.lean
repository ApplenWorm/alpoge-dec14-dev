import P.M55303

noncomputable section
namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry IntermediateField v861911

theorem w394505 : w323611 := fun b v f s Φ n K L _ _ _ _ q W p h _ m k N z G a ⟨hz, t, hW⟩ hG ha α
    ⟨g, hg⟩ => by
  by_contra hα
  obtain ⟨σ, ψ, inj, hψ⟩ := s K L k α N z G hα hz t hG
  have P := (b.w885677 K L ⟨z 0, t, (((b.w220881 K L N z G).2 0 t).2 hz).1⟩).1
  have fin := (Set.Finite.pi' fun j => (P (z 0)).union (P (z 0 - algebraMap K L (a j))⁻¹)).biUnion
    (t := fun V => {x : Spec (.of K) ⟶ Φ.X | ∃ q p, w616494 Φ q V p ∧ p 0 = x}) fun V _ =>
      by_contra fun c => let ⟨_, q, p, h, _⟩ := Set.Infinite.nonempty c; c (f Φ n K L q V p h m)
  refine Set.infinite_of_injective_forall_mem (f := fun i => spec (σ i : K →+* K) ≫ p 0) (fun i l e => inj ?_)
    (fun i => ?_) fin
  · have w (i) := (((b.w253152 Φ.X K (p 0)).2.2 K (σ i)).2 g _).2 ⟨α, hg, rfl⟩
    obtain ⟨φ, hφ, -⟩ := (b.w253152 Φ.X K (spec (σ l : K →+* K) ≫ p 0)).1
    exact ((hφ _ _).1 ((congrArg (v230335 · g _) e).mp (w i))).2.symm.trans ((hφ _ _).1 (w l)).2
  obtain ⟨h1, h2, h3⟩ := hψ i
  have e (j y) : ψ i y ∈ (W j).comap ((ψ i).symm : L →+* L) ↔ y ∈ W j := by simp
  have o (j) : Over K ((W j).comap ((ψ i).symm : L →+* L)) := fun c => by
    rw [← (σ i).apply_symm_apply c, ← h3, e]
    exact (h.w312409 j).1 _
  refine Set.mem_biUnion (fun j => (hW j).imp (fun c => ⟨o j, by rwa [← h2, e]⟩) fun c => ⟨o j, ?_⟩)
    ⟨_, _, v Φ n K L q W p h K L (σ i) (ψ i) _ (RingHom.ext h3) (by simp [(ψ i).surjective.range_eq]) h.w630204.2.2.1
      fun j => ⟨o j, ValuationSubring.ext _ _ (e j)⟩, rfl⟩
  rw [← h1 _ (ha j), ← h3, ← h2, ← map_sub, ← map_inv₀, e]
  exact ((W j).mem_nonunits_iff_or.1 ((W j).mem_nonunits_iff.2 c)).resolve_left fun c =>
    t (sub_eq_zero.1 c ▸ isAlgebraic_algebraMap _)

end w439130.w285463.v296206
