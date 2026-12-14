import P.M06805

noncomputable section

open Polynomial

namespace w439130.w705092.Field

theorem w932538 {k L A B : Type} [Field k] [PerfectField k] [Field L] [CommRing A]
    [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [Algebra L B] (ρ : k →+* L) (ι : A →+* B)
    (hι : ∀ a, ι (algebraMap k A a) = algebraMap L B (ρ a)) (hB : Algebra.adjoin L (Set.range ι) = ⊤)
    (χ : B →ₐ[L] L) (h : ∃ u ≠ 0, χ (ι u) = 0) :
    ∃ y ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2 := by
  obtain ⟨u, hu, hu0⟩ := h
  set φ : A →+* L := (χ : B →+* L).comp ι with hφ
  have hb : RingHom.ker φ ≠ ⊥ := fun e => hu (by simpa [e] using (show u ∈ RingHom.ker φ from hu0))
  have hp := RingHom.ker_isPrime φ
  have hm := hp.isMaximal hb
  obtain ⟨y, hy, hy2⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ hb hp.ne_top 1
  have hle : RingHom.ker φ ^ 2 ⊔ Ideal.span {y} = RingHom.ker φ ^ 1 :=
    Ideal.eq_prime_pow_of_succ_lt_of_le hb
      (lt_of_le_of_ne le_sup_left fun e => hy2 (e ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
      (sup_le (Ideal.pow_le_pow_right (by norm_num)) ((Ideal.span_singleton_le_iff_mem _).2 hy))
  rw [pow_one] at hy hle
  refine ⟨ι y, hy, ?_⟩
  set J := Ideal.span {ι y} ⊔ RingHom.ker χ ^ 2
  have w513829 : ∀ a ∈ RingHom.ker φ, ι a ∈ J := fun a ha => by
    have : Ideal.map ι (RingHom.ker φ) ≤ J := by
      have h : Ideal.map ι (RingHom.ker φ) ≤ RingHom.ker χ := Ideal.map_le_iff_le_comap.2 fun _ h => h
      rw [← hle, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
      exact sup_le ((Ideal.pow_right_mono h 2).trans le_sup_right) le_sup_left
    exact this (Ideal.mem_map_of_mem _ ha)
  have hn : ∀ x, x - algebraMap L B (χ x) ∈ RingHom.ker χ := fun x => by simp [RingHom.mem_ker]
  have h2 : ∀ x z, (x - algebraMap L B (χ x)) * (z - algebraMap L B (χ z)) ∈ J := fun x z =>
    Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul (hn x) (hn z))
  have key : ∀ x ∈ Algebra.adjoin L (Set.range ι), x - algebraMap L B (χ x) ∈ J := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | algebraMap r => simp
    | add x z _ _ hx hz => convert J.add_mem hx hz using 1; simp only [map_add]; ring
    | mul x z _ _ hx hz =>
      convert J.add_mem (J.mul_mem_left x hz) (J.mul_mem_left (algebraMap L B (χ z)) hx) using 1
      simp only [map_mul]; ring
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      let := Ideal.Quotient.field (RingHom.ker φ)
      have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ RingHom.ker φ)
      have hi : IsIntegral k (Ideal.Quotient.mk (RingHom.ker φ) z) := Algebra.IsIntegral.isIntegral _
      set P := minpoly k (Ideal.Quotient.mk (RingHom.ker φ) z)
      have hs : (P.map ρ).Separable := (PerfectField.separable_of_irreducible (minpoly.irreducible hi)).map
      have hz : aeval z P ∈ RingHom.ker φ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, ← aeval_algHom_apply]
        exact minpoly.aeval k _
      have he : aeval (ι z) (P.map ρ) = ι (aeval z P) := by
        rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
        congr 1
        exact RingHom.ext fun a => (hι a).symm
      have hc : ∀ R : L[X], χ (aeval (ι z) R) = R.eval (χ (ι z)) := fun R => by
        rw [← aeval_algHom_apply, coe_aeval_eq_eval]
      obtain ⟨R, hR⟩ : X - C (χ (ι z)) ∣ P.map ρ := dvd_iff_isRoot.2 (by rw [IsRoot, ← hc, he]; exact hz)
      have h0 : R.eval (χ (ι z)) ≠ 0 := fun e => not_isUnit_X_sub_C _
        (hs.squarefree _ (hR ▸ mul_dvd_mul_left _ (dvd_iff_isRoot.2 e)))
      have h1 := w513829 _ hz
      rw [← he, hR, map_mul, map_sub, aeval_X, aeval_C] at h1
      have h3 := J.mul_mem_left (algebraMap L B (R.eval (χ (ι z)))⁻¹) (J.sub_mem h1 (h2 (ι z) (aeval (ι z) R)))
      rwa [hc, ← mul_sub, sub_sub_cancel, mul_left_comm, ← map_mul, inv_mul_cancel₀ h0, map_one, mul_one] at h3
  intro x hx
  simpa [(RingHom.mem_ker.1 hx)] using key x (hB ▸ Algebra.mem_top)

end w439130.w705092.Field
