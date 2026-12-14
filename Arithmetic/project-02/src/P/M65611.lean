import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w822737

open Polynomial

variable {O : Type} [CommRing O]

theorem w244172 {g : O[X]} (hg : g.Monic) :
    IsUnit g.discr ↔ IsCoprime g (derivative g) := by
  by_cases h0 : g.natDegree = 0
  · obtain rfl := eq_one_of_monic_natDegree_zero hg h0
    have h1 : (1 : O[X]).discr = 1 := by simpa using discr_C (1 : O)
    simp [h1, isCoprime_one_left]
  rw [← isUnit_resultant_iff_isCoprime hg]
  have h1 : resultant g (derivative g) g.natDegree (g.natDegree - 1) =
      resultant g (derivative g) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le g)
    rw [hk, resultant_add_right_deg (f := g) (g := derivative g) (m := g.natDegree)
      (n := (derivative g).natDegree) k le_rfl, hg.coeff_natDegree, one_pow, one_mul]
  have hu : IsUnit ((-1 : O) ^ (g.natDegree * (g.natDegree - 1) / 2)) := isUnit_neg_one.pow _
  rw [← h1, resultant_deriv (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)),
    hg.leadingCoeff, mul_one, IsUnit.mul_iff]
  simp [hu]

theorem v816074 (g : O[X]) :
    IsCoprime g (derivative g) ↔ IsUnit (AdjoinRoot.mk g (derivative g)) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk g b) ?_
    have := congrArg (AdjoinRoot.mk g) h
    simpa [map_add, map_mul, AdjoinRoot.mk_self, mul_comm] using this
  · rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot g)
    have : AdjoinRoot.mk g (b * derivative g - 1) = 0 := by
      rw [map_sub, map_mul, hb, ← hu, map_one, Units.inv_mul, sub_self]
    obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.mp this
    exact ⟨-c, b, by linear_combination hc⟩

theorem w222731 (g : O[X]) (h : IsUnit (AdjoinRoot.mk g (derivative g))) :
    Algebra.FormallyUnramified O (AdjoinRoot g) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro C _ _ I hI f₁ f₂ e
  apply AdjoinRoot.algHom_ext
  have hd : f₂ (AdjoinRoot.root g) - f₁ (AdjoinRoot.root g) ∈ I := by
    have := congrArg (fun φ => φ (AdjoinRoot.root g)) e
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    exact Ideal.Quotient.eq.mp this.symm
  have w469865 : (f₂ (AdjoinRoot.root g) - f₁ (AdjoinRoot.root g)) ^ 2 = 0 := by
    have := Ideal.pow_mem_pow hd 2
    rw [hI] at this
    exact Ideal.mem_bot.mp this
  have hga : aeval (f₁ (AdjoinRoot.root g)) g = 0 := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hu : IsUnit (aeval (f₁ (AdjoinRoot.root g)) (derivative g)) := by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
    exact h.map f₁
  have key : aeval (f₁ (AdjoinRoot.root g) +
      (f₂ (AdjoinRoot.root g) - f₁ (AdjoinRoot.root g))) g = 0 := by
    rw [add_sub_cancel, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  rw [aeval_add_of_sq_eq_zero _ _ _ w469865, hga, zero_add] at key
  exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp key)).symm

theorem w026309 (g : O[X]) (H : Algebra.FormallyUnramified O (AdjoinRoot g)) :
    IsUnit (AdjoinRoot.mk g (derivative g)) := by
  let J : Ideal (AdjoinRoot g) := Ideal.span {AdjoinRoot.mk g (derivative g)}
  let w698452 : AdjoinRoot g ⧸ J := Ideal.Quotient.mk J (AdjoinRoot.root g)
  have w000881 : ∀ p : O[X], aeval w698452 p = Ideal.Quotient.mk J (AdjoinRoot.mk g p) := by
    intro p
    rw [show w698452 = Ideal.Quotient.mkₐ O J (AdjoinRoot.root g) from rfl, aeval_algHom_apply,
      AdjoinRoot.aeval_eq]
    rfl
  have hε : (DualNumber.eps : DualNumber (AdjoinRoot g ⧸ J)) ^ 2 = 0 := by
    rw [pow_two, DualNumber.eps_mul_eps]
  have hg0 : aeval w698452 g = 0 := by rw [w000881, AdjoinRoot.mk_self, map_zero]
  have hg1 : aeval w698452 (derivative g) = 0 := by
    rw [w000881]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have h1 : aeval (algebraMap _ (DualNumber (AdjoinRoot g ⧸ J)) w698452) g = 0 := by
    rw [aeval_algebraMap_apply, hg0, map_zero]
  have h2 : aeval (algebraMap _ (DualNumber (AdjoinRoot g ⧸ J)) w698452 + DualNumber.eps) g = 0 := by
    rw [aeval_add_of_sq_eq_zero _ _ _ hε, h1, aeval_algebraMap_apply, hg1, map_zero,
      zero_mul, add_zero]
  let I : Ideal (DualNumber (AdjoinRoot g ⧸ J)) := Ideal.span {DualNumber.eps}
  have hI : I ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, hε, Ideal.span_singleton_eq_bot]
  have w860464 : eval₂ (Algebra.ofId O (DualNumber (AdjoinRoot g ⧸ J)) : O →+* _)
      (algebraMap _ (DualNumber (AdjoinRoot g ⧸ J)) w698452) g = 0 := by
    rw [Algebra.toRingHom_ofId, ← aeval_def]
    exact h1
  have h2' : eval₂ (Algebra.ofId O (DualNumber (AdjoinRoot g ⧸ J)) : O →+* _)
      (algebraMap _ (DualNumber (AdjoinRoot g ⧸ J)) w698452 + DualNumber.eps) g = 0 := by
    rw [Algebra.toRingHom_ofId, ← aeval_def]
    exact h2
  have heq : AdjoinRoot.liftAlgHom g (Algebra.ofId O _) _ w860464 =
      AdjoinRoot.liftAlgHom g (Algebra.ofId O _) _ h2' := by
    apply Algebra.FormallyUnramified.comp_injective I hI
    apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq, sub_add_cancel_left]
    exact I.neg_mem (Ideal.mem_span_singleton_self _)
  have hε0 : (DualNumber.eps : DualNumber (AdjoinRoot g ⧸ J)) = 0 := by
    have := congrArg (fun φ => φ (AdjoinRoot.root g)) heq
    simpa [AdjoinRoot.liftAlgHom_root] using this
  have w754179 : (1 : AdjoinRoot g ⧸ J) = 0 := by
    have := congrArg TrivSqZeroExt.snd hε0
    rwa [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
  have w513829 : (1 : AdjoinRoot g) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_one]
    exact w754179
  exact Ideal.span_singleton_eq_top.mp (J.eq_top_of_isUnit_mem w513829 isUnit_one)

end w822737

theorem w822737 : w461628 := by
  intro _ O _ _ g hg
  rw [w822737.w244172 hg, w822737.v816074]
  exact ⟨w822737.w026309 g, w822737.w222731 g⟩

end w439130.w285463
