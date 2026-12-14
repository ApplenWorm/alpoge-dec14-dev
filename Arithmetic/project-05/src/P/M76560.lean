module
public import P.M95185

@[expose] public section

namespace w387988.w514921

open NumberField IsDedekindDomain Polynomial

section Valuation

variable {F : Type*} [Field F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation F Γ)

private lemma w034843 {x : F} (hx : w x ≤ 1) (p : ℤ[X]) :
    w (aeval x p) ≤ 1 := by
  have h : aeval x p = ((aeval (⟨x, hx⟩ : w.integer) p : w.integer) : F) :=
    aeval_algHom_apply w.integer.subtype.toIntAlgHom (⟨x, hx⟩ : w.integer) p
  rw [h]
  exact (aeval (⟨x, hx⟩ : w.integer) p).2

private lemma w600494 {g : ℤ[X]} {x : F} (hx1 : w x ≤ 1)
    (hx : aeval x g = 0) (hd : w ((g.leadingCoeff * g.discr : ℤ) : F) = 1) :
    w (aeval x (derivative g)) = 1 := by
  have hn : g.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, aeval_C, eq_intCast] at hx
    rw [leadingCoeff, h, Int.cast_mul, hx, zero_mul, map_zero] at hd
    exact zero_ne_one hd
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant g (derivative g) le_rfl
    (natDegree_derivative_le g) (Or.inl hn)
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hn))] at hpq
  have h := congr_arg (aeval x) hpq
  rw [map_add, map_mul, map_mul, hx, zero_mul, zero_add, aeval_C, eq_intCast] at h
  have h1 : w (aeval x (derivative g) * aeval x q) = 1 := by
    rw [h]
    push_cast at hd ⊢
    rw [mul_assoc, map_mul, hd, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  refine le_antisymm (w034843 w hx1 _) ?_
  rw [← h1, map_mul]
  exact mul_le_of_le_one_right' (w034843 w hx1 q)

private lemma w441194 {g : ℤ[X]} {x : F} (hx1 : w x ≤ 1) (hx : aeval x g = 0)
    (hd : w (aeval x (derivative g)) = 1) {i : ℤ} (hlt : w ((i : F) - x) < 1) :
    w ((g.eval i : ℤ) : F) = w ((i : F) - x) := by
  let y : w.integer := ⟨x, hx1⟩
  have hcoe : ∀ p : ℤ[X], ((aeval y p : w.integer) : F) = aeval x p := fun p =>
    (aeval_algHom_apply w.integer.subtype.toIntAlgHom y p).symm
  have hy : aeval y g = 0 := Subtype.ext (by rw [hcoe, hx]; rfl)
  obtain ⟨k, hk⟩ := binomExpansion (g.map (Int.castRingHom w.integer)) y ((i : w.integer) - y)
  rw [add_sub_cancel, eval_intCast_map, Int.cast_id, derivative_map, eval_map, eval_map,
    ← algebraMap_int_eq, ← aeval_def, ← aeval_def, hy, zero_add, eq_intCast] at hk
  have hF := congr_arg (fun r : w.integer => w (r : F)) hk
  have hyx : (y : F) = x := rfl
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, AddSubgroupClass.coe_sub,
    SubringClass.coe_intCast, hcoe, hyx] at hF
  rcases eq_or_ne ((i : F) - x) 0 with h0 | hi
  · rw [hF, h0]
    simp
  have hpos : 0 < w ((i : F) - x) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hi)
  have w740289 :
      w ((k : F) * ((i : F) - x) ^ 2) < w (aeval x (derivative g) * ((i : F) - x)) := by
    rw [map_mul, map_mul, hd, one_mul, map_pow, sq]
    calc _ ≤ w ((i : F) - x) * w ((i : F) - x) := mul_le_of_le_one_left' k.2
      _ < w ((i : F) - x) := mul_lt_of_lt_one_left hpos hlt
  rw [hF, Valuation.map_add_eq_of_lt_left _ w740289, map_mul, hd, one_mul]

end Valuation

theorem w569860 : w776571 := by
  intro F _ _ g x i D v hx hD hi w462571 hlt w573381
  have hint : ∀ n : ℤ, v.valuation F (n : F) ≤ 1 := fun n => by
    simpa using v.valuation_le_one (K := F) (n : 𝓞 F)
  obtain ⟨e, he⟩ := hD
  have w760782 : v.valuation F ((g.leadingCoeff * g.discr : ℤ) : F) = 1 := by
    refine le_antisymm (hint _) ?_
    rw [← w573381, he, Int.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (hint e)
  have hlc : v.valuation F (g.leadingCoeff : F) = 1 := by
    refine le_antisymm (hint _) ?_
    rw [← w760782, Int.cast_mul, map_mul]
    exact mul_le_of_le_one_right' (hint _)
  have hx1 : v.valuation F x ≤ 1 := by
    have h := v.valuation_le_one (K := F) ⟨_, isIntegral_leadingCoeff_smul g x hx⟩
    change v.valuation F (g.leadingCoeff • x) ≤ 1 at h
    rwa [zsmul_eq_mul, map_mul, hlc, one_mul] at h
  have w107972 := w441194 _ hx1 hx (w600494 _ hx1 hx w760782)
    (by rwa [Valuation.map_sub_swap] at hlt)
  rw [Valuation.map_sub_swap, ← w107972] at hlt ⊢
  rw [← map_intCast (algebraMap (𝓞 F) F), HeightOneSpectrum.valuation_of_algebraMap] at hlt w573381 ⊢
  have hmem : ((g.eval i : ℤ) : 𝓞 F) ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem _).1 hlt
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 F ⧸ v.asIdeal)
  have hdvd : ∀ n : ℤ, (p : ℤ) ∣ n ↔ (n : 𝓞 F) ∈ v.asIdeal := fun n => by
    rw [← CharP.intCast_eq_zero_iff (𝓞 F ⧸ v.asIdeal) p, ← Ideal.Quotient.eq_zero_iff_mem,
      map_intCast]
  rcases CharP.char_is_prime_or_zero (𝓞 F ⧸ v.asIdeal) p with hprime | rfl
  · have hnd : ¬ (p : ℤ) ∣ D := fun h => by
      have := (v.intValuation_lt_one_iff_mem _).2 ((hdvd _).1 h)
      rw [w573381] at this
      exact lt_irrefl _ this
    obtain ⟨m, hm⟩ := w462571 p hprime ((hdvd _).2 hmem) hnd
    have w179330 : (p : 𝓞 F) ∈ v.asIdeal := by exact_mod_cast (hdvd p).1 dvd_rfl
    have := (v.intValuation_le_pow_iff_mem ((g.eval i : ℤ) : 𝓞 F) 2).2 <| by
      rw [hm]
      push_cast
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow w179330 2)
    simpa using this
  · exact absurd (zero_dvd_iff.1 ((hdvd _).2 hmem)) hi

end w387988.w514921
