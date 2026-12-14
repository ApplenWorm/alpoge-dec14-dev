import P.M50963

noncomputable section

open MvPolynomial w675311.w785506

namespace w675311.G

namespace w809269

variable {N : ℕ} {K R R₂ : Type} [Field K] [Field R] [Algebra K R] [Field R₂] [Algebra K R₂]

theorem v481252 (φ : R ≃ₐ[K] R₂) {I : Ideal (MvPolynomial (Fin N) K)} {x : Fin N → R} (h : w199692 I x) :
    w199692 I fun i => φ (x i) := by
  refine ⟨fun f m q => (h.1 f m q).trans ?_, eq_top_iff.2 fun a _ => ?_⟩
  · have e : aeval (fun i => φ (x i)) f = φ (aeval x f) :=
      (DFunLike.congr_fun (comp_aeval x φ.toAlgHom) f).symm
    rw [e, map_eq_zero φ]
  · have m : a ∈ (IntermediateField.adjoin K {w | ∃ i j, w = x i / x j}).map φ.toAlgHom :=
      ⟨φ.symm a, h.2.ge trivial, φ.apply_symm_apply a⟩
    rw [IntermediateField.adjoin_map] at m
    refine IntermediateField.adjoin.mono K _ _ ?_ m
    rintro _ ⟨_, ⟨i, j, rfl⟩, rfl⟩
    exact ⟨i, j, map_div₀ φ _ _⟩

theorem w319400 (I : Ideal (MvPolynomial (Fin N) K)) : I.map (MvPolynomial.map (algebraMap K K)) = I := by
  rw [show MvPolynomial.map (algebraMap K K) = RingHom.id (MvPolynomial (Fin N) K) from
    RingHom.ext fun f => MvPolynomial.map_id f, Ideal.map_id]

end w809269

end w675311.G
