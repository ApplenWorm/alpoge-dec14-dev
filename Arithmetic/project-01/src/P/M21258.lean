module

public import P.M13695

@[expose] public section

namespace w439130.w611278.v160468

private lemma w742246 {A M : Type} [Field A] [AddCommGroup M]
    [Module A M] {r : ℕ} (s : Set M) (hs : Module.rank A (Submodule.span A s) ≤ r)
    (v : Fin (r + 1) → M) (w573381 : ∀ j, v j ∈ s) : ¬LinearIndependent A v := fun h => by
  have hv' : LinearIndependent A fun j => (⟨v j, Submodule.subset_span (w573381 j)⟩ :
      Submodule.span A s) :=
    LinearIndependent.of_comp (Submodule.span A s).subtype h
  have := hv'.cardinal_le_rank.trans hs
  simp at this

theorem w967555 : w174110 := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  set M := Matrix.of fun i j => μ.form (γ i) (𝒟.v690442 (z j))
  refine IsReduced.eq_zero _ ?_
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
  intro (P : Ideal R) (hP : P.IsPrime)
  rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det]
  set y := algebraMap R P.ResidueField
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp <|
    w742246 _ (hrank P.ResidueField y)
      (fun j => μ.v157218 y (𝒟.v690442 (z j))) fun j => ⟨z j, rfl⟩
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => hk (congrFun h k), ?_⟩
  funext i
  simpa [M, Matrix.mulVec, dotProduct, w194980.w428298.v157218, mul_comm] using congrFun hc (γ i)

end w439130.w611278.v160468
