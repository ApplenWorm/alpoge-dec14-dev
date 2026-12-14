import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w798591

theorem w193802 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : v440608 F m (a • ω) = a ^ m • v440608 F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, v440608] using h

theorem w494266 {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    v440608 F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

end w798591

theorem w798591 : w295287 := by
  intro _ F K _ _ _ _ _ v m M N τ s H _ hW W w573381
  obtain ⟨⟨u, d, g⟩, hc, hf⟩ := hW W w573381
  obtain ⟨hD, hd, -, -, -⟩ := hc
  simp only at hD hd hf
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.2.1, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, w798591.w494266]
  · rw [hD, smul_smul, w798591.w193802, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

end w439130.w285463.v861911
