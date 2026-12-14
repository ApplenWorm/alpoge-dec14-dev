import P.M98757

noncomputable section

namespace w439130.w893729.v287062

open w285463 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

theorem w038333 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  unfold Polynomial.reverse
  rw [natDegree_map_eq_of_injective hf, reflect_map]

theorem w617834 {O : Type} [CommRing O] (b : O[X])
    (h : IsCoprime b (derivative b)) :
    Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {b, derivative b}) := by
  have htop : Ideal.span {b, derivative b} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    obtain ⟨u, v, huv⟩ := h
    rw [← huv]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have : Subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) :=
    Ideal.Quotient.subsingleton_iff.mpr htop
  exact ⟨Module.subsingleton (O[X] ⧸ Ideal.span {b, derivative b}) _⟩

theorem w897117 (hb : w625153) (C : w285463 ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (e : C.field ≃ₐ[ℚ] K) (hK : w199692 ℚ K) (ω : Fin 3 → Ω[K⁄ℚ])
    (hli : LinearIndependent ℚ ω) (hω : ∀ i, ω i ∈ w097822 ℚ K) : 3 ≤ C.w236986 := by
  have hfg := hb.w290286
  have : FiniteDimensional ℚ (w097822 ℚ K) := ((hfg ℚ K).2 hK).1
  have h3 : 3 ≤ Module.finrank ℚ (w097822 ℚ K) := by
    have hl : LinearIndependent ℚ (fun i => (⟨ω i, hω i⟩ : w097822 ℚ K)) :=
      LinearIndependent.of_comp (w097822 ℚ K).subtype hli
    simpa using hl.fintype_card_le_finrank
  have hK' := ((hfg ℚ K).1 (Module.finrank ℚ (w097822 ℚ K))).2 ⟨hK, rfl⟩
  have hC := (hb.w548634 ℚ C.field K e _).1 hK'
  have w376090 := ((hfg ℚ C.field).1 _).1 hC
  have hw := (hb.words' ℚ C).2.1
  unfold w285463.w236986
  rw [hw, w376090.2]
  exact h3

theorem w299469 : w652136 := by
  intro hb w003287 w291879 w579507 w492148
  obtain ⟨O, w257657, a, hO, h2, w295639, w795580, w649509, hsq, w283891, hunr, hcop, w432456, hc0, hc1⟩ := w579507
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  obtain ⟨K, _, _, x, y, hd, hdr, hK, hli, hreg⟩ :=
    w291879 (a.map O.subtype) w649509 (by rw [w295639.natDegree_map, w795580])
  have hn1 : w627415 O x a := w003287 ℚ K O x y a h2 hd hsq
    ⟨a.natDegree, by rw [w295639.coeff_natDegree]; exact isUnit_one⟩ hunr
  have hn2 : w627415 O x⁻¹ a.reverse := w003287 ℚ K O x⁻¹ (y / x ^ 4) a.reverse h2
    (by rw [← w038333 hinj]; exact hdr) w283891
    ⟨0, by rw [coeff_zero_reverse, w295639.leadingCoeff]; exact isUnit_one⟩
    (w617834 _ hcop)
  obtain ⟨C, 𝒳, w283097, t, i, ⟨e⟩, hiff⟩ := w492148 ℚ K O x a a.reverse hK hd.1 hn1 hn2 hcop
  refine ⟨C, O, 𝒳, w283097, t, i, hO, w897117 hb C K e hK _ hli hreg, ?_, ?_⟩
  · rw [hiff]
    intro k _ _
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro c d ⟨w780043, w730691⟩ ⟨w850461, w973044⟩
    rw [w432456 k c w780043 w730691, w432456 k d w850461 w973044]
  · rw [hiff]
    intro h
    have h0 : (0 : IsLocalRing.ResidueField O) ∈
        {c : IsLocalRing.ResidueField O | aeval c a = 0 ∧ aeval c (derivative a) = 0} := by
      constructor
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff]
        exact hc0
      · rw [← coeff_zero_eq_aeval_zero', IsLocalRing.ResidueField.algebraMap_eq,
          IsLocalRing.residue_eq_zero_iff, coeff_derivative]
        exact Ideal.mul_mem_right _ _ (by simpa using hc1)
    have hle := h (IsLocalRing.ResidueField O)
    have hempty := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 (by simpa using hle))
    rw [hempty] at h0
    exact h0

end w439130.w893729.v287062
