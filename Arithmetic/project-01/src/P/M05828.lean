import P.M76620

namespace w823596.w732419

open Polynomial IntermediateField

section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem w372673 {θ : Ω} {D : ℕ} {g : F[X]} (hg : g.degree < D)
    (h : aeval θ g = θ ^ D) : (minpoly F θ).natDegree ≤ D := by
  have hm : (X ^ D - g).Monic := monic_X_pow_sub hg
  have hd : (X ^ D - g).degree = (D : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  exact natDegree_le_iff_degree_le.2 ((minpoly.min F θ hm (by simp [h])).trans hd.le)

theorem w941050 [CharZero F] [Normal F Ω] {ι : Type} (L : List ι) (x y : ι → Ω) (D : ℕ) :
    (Module.finrank F (adjoin F {z | ∃ i ∈ L, z = x i}) ≤ D ∧
      ∃ γ ∈ v050344 (Set.range (algebraMap F Ω)), ∀ i ∈ L, γ (x i) = y i) ↔
    ∃ θ θ' : Ω, (∃ g : F[X], g.degree < D ∧ aeval θ g = θ ^ D) ∧
      (¬ ∃ g : F[X], g.degree < (D + 1 : ℕ) ∧ aeval θ g = 0 ∧ aeval θ' g ≠ 0) ∧
      ∀ i ∈ L, ∃ g : F[X], g.degree < D ∧ aeval θ g = x i ∧ aeval θ' g = y i := by
  have hint : ∀ z : Ω, IsIntegral F z := fun z => Normal.isIntegral inferInstance z
  constructor
  · rintro ⟨hD, γ, hγ, h⟩
    set K := adjoin F {z | ∃ i ∈ L, z = x i}
    have hfin : {z | ∃ i ∈ L, z = x i}.Finite :=
      ((L.finite_toSet).image x).subset fun z ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩
    have := hfin.to_subtype
    have : FiniteDimensional F K := finiteDimensional_adjoin fun z _ => hint z
    let pb := Field.powerBasisOfFiniteOfSeparable F K
    let γ' : Ω ≃ₐ[F] Ω := AlgEquiv.ofRingEquiv (f := γ) fun a => hγ _ ⟨a, rfl⟩
    have e : ∀ g : F[X], aeval (γ (pb.gen : Ω)) g = γ (aeval (pb.gen : Ω) g) := fun g =>
      aeval_algHom_apply γ' _ g
    have key : ∀ z : K, ∃ g : F[X], g.degree < D ∧ aeval (pb.gen : Ω) g = z := fun z => by
      obtain ⟨g, hg, rfl⟩ := pb.exists_eq_aeval z
      refine ⟨g, degree_le_natDegree.trans_lt ?_, aeval_algHom_apply K.val _ g⟩
      exact_mod_cast hg.trans_le (pb.finrank ▸ hD)
    refine ⟨pb.gen, γ pb.gen, key (pb.gen ^ D), ?_, fun i hi => ?_⟩
    · rintro ⟨g, -, h0, h1⟩
      exact h1 (by rw [e, h0, map_zero])
    · obtain ⟨g, hg, h1⟩ := key ⟨x i, subset_adjoin _ _ ⟨i, hi, rfl⟩⟩
      exact ⟨g, hg, h1, by rw [e, h1, ← h i hi]⟩
  · rintro ⟨θ, θ', ⟨g, hg, h1⟩, h2, h3⟩
    have hd := w372673 hg h1
    have : FiniteDimensional F F⟮θ⟯ := adjoin.finiteDimensional (hint θ)
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (hint θ).isAlgebraic (x := θ') (by
      by_contra w713276
      exact h2 ⟨_, degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd),
        minpoly.aeval F θ, w713276⟩)
    refine ⟨?_, σ.toRingEquiv, ?_, fun i hi => ?_⟩
    · refine (finrank_le_of_le_right (E := F⟮θ⟯) (adjoin_le_iff.2 ?_)).trans
        ((adjoin.finrank (hint θ)).trans_le hd)
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨g, -, e, -⟩ := h3 i hi
      rw [← e]
      exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F θ)
    · rintro _ ⟨a, rfl⟩
      exact σ.commutes a
    · obtain ⟨g, -, e, e'⟩ := h3 i hi
      rw [← e, ← e', ← hσ]
      exact (aeval_algHom_apply σ θ g).symm

end

variable {p : ℕ} [Fact p.Prime]

theorem w528721 (x : PadicAlgCl p) (D : ℕ) {r : ℝ} (hr : 0 < r) :
    ((minpoly ℚ_[p] x).natDegree ≤ D ∧ ‖x‖ < r) ↔ ∃ d < D + 1, ∃ g : ℚ_[p][X], g.degree < d ∧
      (∀ i < d, ‖g.coeff i‖ < r ^ (d - i)) ∧ aeval x g = x ^ d := by
  constructor
  · rintro ⟨hD, h⟩
    have hm : (minpoly ℚ_[p] x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    refine ⟨_, Nat.lt_succ_of_le hD, X ^ (minpoly ℚ_[p] x).natDegree - minpoly ℚ_[p] x, ?_,
      fun i hi => ?_, by simp⟩
    · refine (degree_sub_lt_left ?_ (pow_ne_zero _ X_ne_zero) ?_).trans_eq (degree_X_pow _)
      · rw [degree_X_pow, degree_eq_natDegree hm.ne_zero]
      · rw [leadingCoeff_X_pow, hm.leadingCoeff]
    · have h1 : spectralValueTerms (minpoly ℚ_[p] x) i < r :=
        (le_ciSup (spectralValueTerms_bddAbove _) i).trans_lt h
      rw [spectralValueTerms_of_lt_natDegree _ hi, ← Nat.cast_sub hi.le, one_div] at h1
      rw [coeff_sub, coeff_X_pow, if_neg hi.ne, zero_sub, norm_neg]
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (Nat.sub_ne_zero_of_lt hi)
      rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) (Nat.sub_ne_zero_of_lt hi)] at h2
  · rintro ⟨d, hd, g, hg, hc, h⟩
    refine ⟨(w372673 hg h).trans (Nat.le_of_lt_succ hd), lt_of_not_ge fun hx => ?_⟩
    have x0 : 0 < ‖x‖ := hr.trans_le hx
    have w586492 : g ≠ 0 := by
      rintro rfl
      exact pow_ne_zero d (norm_pos_iff.1 x0) (by simpa using h.symm)
    have hn := (natDegree_lt_iff_degree_lt w586492).2 hg
    rw [aeval_eq_sum_range' hn] at h
    obtain ⟨i, hi, h1⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range d) ⟨0, by simp; omega⟩ fun i => g.coeff i • x ^ i
    rw [h, norm_smul, norm_pow, norm_pow] at h1
    have hi' := Finset.mem_range.1 hi
    have h2 : ‖g.coeff i‖ < ‖x‖ ^ (d - i) := (hc i hi').trans_le (pow_le_pow_left₀ hr.le hx _)
    have h3 := mul_lt_mul_of_pos_right h2 (pow_pos x0 i)
    rw [← pow_add, Nat.sub_add_cancel hi'.le] at h3
    exact absurd h1 h3.not_ge

theorem w032618 (c : ℚ_[p]) (m : ℕ) :
    (algebraMap ℚ_[p] (PadicAlgCl p) c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ m / algebraMap ℚ_[p] (PadicAlgCl p) c) ↔ ‖c‖ < ‖(2 : PadicAlgCl p)‖ ^ m := by
  have h2 : (2 : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) 2 := (map_ofNat _ 2).symm
  have h0 : (0 : ℝ) < ‖(2 : ℚ_[p])‖ ^ m := pow_pos (norm_pos_iff.2 two_ne_zero) m
  rw [h2, norm_algebraMap', ← map_pow, ← map_div₀, map_eq_zero]
  simp only [(algebraMap ℚ_[p] (PadicAlgCl p)).injective.eq_iff]
  by_cases hc : c = 0
  · simp [hc]
  have e : (∃ z : ℤ_[p], (z : ℚ_[p]) = 2 ^ m / c) ↔ ‖(2 : ℚ_[p]) ^ m / c‖ ≤ 1 :=
    ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  rw [e, norm_div, norm_pow, div_le_one (norm_pos_iff.2 hc), not_le, or_iff_right hc]

end w823596.w732419
