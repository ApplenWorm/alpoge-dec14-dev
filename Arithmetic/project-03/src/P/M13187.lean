module
public import P.M96245

@[expose] public section

noncomputable section

namespace w439130.w611278.w451509

open MvPolynomial Matrix w439130.V.w618655 w439130.w364882
open scoped Nat

private theorem w900793 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem w461549 {c ι B : Type} [CommRing B] (w : ι → B)
    (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ w)) (w110843 B P) = w809924 c w P := by
  rw [aeval_def, eval₂_map, w809924, coe_eval₂Hom]
  congr 1

private theorem w473414 {c ι B : Type} [CommRing B] (w : ι → B)
    (w441061 : w718710) {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    w809924 c w (rename Sum.inr F) = 0 := by
  rw [← RingHom.mem_ker, w441061 c ι B w]
  exact Ideal.mem_map_of_mem _ hF

private theorem w618021 {c ι κ B : Type} [CommRing B] {n : ℕ} {w : ι → B}
    {h : κ → MvPolynomial ι ℤ} (hn : IsUnit (n : B))
    (hrel : ∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h))
    {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    w110843 B (rename (Sum.inr (α := c)) F) ∈ w021699 B fun j ↦ rename Sum.inr (h j) := by
  obtain ⟨e, he⟩ := hrel F hF
  have hmem := Ideal.mem_map_of_mem (w110843 B)
    (Ideal.mem_map_of_mem (rename (Sum.inr (α := c))) he)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp, map_nsmul, map_nsmul,
    nsmul_eq_mul] at hmem
  have hu : IsUnit ((n : MvPolynomial (c ⊕ ι) B) ^ e) := by
    simpa only [map_natCast] using (hn.map (C : B →+* MvPolynomial (c ⊕ ι) B)).pow e
  rw [Nat.cast_pow] at hmem
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hmem

theorem w571001 : w910375 := by
  intro w798851 w441061 G hG c ι κ B _ _ _ _ N n g a b w h A hgen hN hn hunit hκ hh hrel hA
  obtain ⟨m, A', hA', w188998, hlift⟩ := hG g (c ⊕ ι) (Fin a) (Fin b) κ A
    (fun j ↦ rename Sum.inr (h j)) hA hκ fun j ↦
      w900793 Sum.inr_injective (hh j).2
  refine ⟨m, A', hA', fun v ↦ ⟨fun w573381 ↦ ?_, ?_⟩⟩
  · choose k P hP using fun l ↦ w798851 c ι B N w hgen (v l)
    set K := ∑ l, k l
    set x : Fin b → MvPolynomial (c ⊕ ι) ℤ := fun l ↦ (N : MvPolynomial (c ⊕ ι) ℤ) ^ (K - k l) * P l
    have hx : w809924 c w ∘ x = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      simp only [x, Function.comp_apply, map_mul, map_pow, map_natCast, ← hP, ← mul_assoc,
        ← pow_add, Pi.smul_apply, smul_eq_mul]
      rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]
    have hAx : ∀ i, w110843 B ((A *ᵥ x) i) ∈ w021699 B fun j ↦ rename Sum.inr (h j) := by
      intro i
      have hi : (A *ᵥ x) i ∈ RingHom.ker (w809924 c w) := by
        rw [RingHom.mem_ker, RingHom.map_mulVec, hx, mulVec_smul, w573381, smul_zero, Pi.zero_apply]
      rw [w441061 c ι B w] at hi
      have hle : (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
          (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ) ≤
          (w021699 B fun j ↦ rename Sum.inr (h j)).comap (w110843 B) :=
        Ideal.map_le_iff_le_comap.2 fun F hF ↦ w618021 hn hrel hF
      exact hle hi
    obtain ⟨z, hz⟩ := hlift B hunit (w110843 B ∘ x) fun i ↦ by
      rw [← RingHom.map_mulVec]
      exact hAx i
    set ψ : MvPolynomial (c ⊕ ι) B →+* MvPolynomial c B :=
      (aeval (Sum.elim X (C ∘ w)) : MvPolynomial (c ⊕ ι) B →ₐ[B] MvPolynomial c B).toRingHom
    have hψ : A'.map (w809924 c w) *ᵥ (ψ ∘ z) = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      have w428092 : (A'.map (w110843 B)).map ψ = A'.map (w809924 c w) := by
        rw [Matrix.map_map]
        exact congrArg A'.map (funext fun P ↦ w461549 w P)
      rw [← w428092, ← RingHom.map_mulVec, hz, ← hx]
      exact w461549 w (x l)
    obtain ⟨u, hu⟩ := ((hN.map (C : B →+* MvPolynomial c B)).pow K)
    refine ⟨(↑u⁻¹ : MvPolynomial c B) • (ψ ∘ z), ?_⟩
    rw [mulVec_smul, hψ, smul_smul, ← map_natCast (C : B →+* MvPolynomial c B) N, ← hu,
      Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    have w579418 : (A * A').map (w809924 c w) = 0 := by
      have hle : Ideal.span (Set.range fun j ↦ rename Sum.inr (h j)) ≤
          RingHom.ker (w809924 c w) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact w473414 w w441061 (hh l).1
      exact Matrix.ext fun i j ↦ RingHom.mem_ker.1 (hle (w188998 i j))
    rw [mulVec_mulVec, ← Matrix.map_mul, w579418, zero_mulVec]

end w439130.w611278.w451509
