import P.M09847

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

private theorem v709014 {y y' t : ℝ≥0} (h0 : 0 < y) (h : y < y') (t0 : 0 < t) (t1 : t < 1) :
    ∃ (k : ℕ) (a : ℤ), y ^ k * t ^ a ≤ 1 ∧ 1 < y' ^ k * t ^ a := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one t0 ((div_lt_one (h0.trans h)).mpr h)
  obtain ⟨a, a1, a2⟩ := exists_mem_Ioc_zpow (pow_pos h0 k) ((one_lt_inv₀ t0).mpr t1)
  rw [div_pow, div_lt_iff₀ (pow_pos (h0.trans h) k)] at hk
  rw [inv_zpow, inv_eq_one_div] at a1 a2
  refine ⟨k, a + 1, (le_div_iff₀ (zpow_pos t0 _)).mp a2, ?_⟩
  rw [zpow_add_one₀ t0.ne']
  exact lt_of_lt_of_eq ((div_lt_iff₀ (zpow_pos t0 _)).mp (a1.trans hk)) (by ring)

theorem w092876 : w299423 := by
  intro T h1 F K _ _ _ _ _ _ n C' X s N b β p U i hP p0 p1
  have cs : ∀ {c ρ μ}, 0 < ρ → v930162 β X.x c ρ μ → ∀ a, μ (algebraMap w687479 K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly w687479 β c ρ hρ).const] at this
    exact_mod_cast this
  have hd : ∀ {ρ μ}, 0 < ρ → v930162 β X.x (b i) ρ μ → (μ (v809484 X b) : ℝ) = ∏ j, max ρ (β (b i - b j)) :=
    fun {ρ μ} hρ hμ => by
    rw [v809484, map_prod, NNReal.coe_prod]
    exact Finset.prod_congr rfl fun j _ => by
      have := hμ (Polynomial.X - C (b j))
      rwa [(T.poly w687479 β _ ρ hρ).lin, map_sub, aeval_X, aeval_C] at this
  have key : ∀ ρ ρ' μ μ', 0 < ρ → ρ < ρ' → v930162 β X.x (b i) ρ μ → v930162 β X.x (b i) ρ' μ' →
      {φ ∈ μ.valuationSubring | C'.v542217 F φ} ≠ {φ ∈ μ'.valuationSubring | C'.v542217 F φ} := fun ρ ρ' μ μ' h0 h m m' e => by
    obtain ⟨k, a, a1, a2⟩ := v709014 (y := μ (v809484 X b)) (y' := μ' (v809484 X b))
      (NNReal.coe_pos.mp (hd h0 m ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left h0)) (NNReal.coe_lt_coe.mp (by
        rw [hd h0 m, hd (h0.trans h) m']
        exact Finset.prod_lt_prod₀ (fun j _ => lt_max_of_lt_left h0) (fun j _ => max_le_max_right _ h.le)
          ⟨i, Finset.mem_univ _, by simpa [h0.le, (h0.trans h).le] using h⟩))
      (pos_iff_ne_zero.mpr ((map_ne_zero β).mpr (Nat.cast_ne_zero.mpr p0))) p1
    have := ((Set.ext_iff.mp e (v809484 X b ^ k * algebraMap w687479 K p ^ a)).mp ⟨by
      rwa [Valuation.mem_valuationSubring_iff, map_mul, map_pow, map_zpow₀, cs h0 m], fun γ hγ => by
      rw [map_mul, map_pow, map_zpow₀, (h1 F K n C' X s N b hP).1 γ hγ, map_natCast, map_natCast]⟩).1
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_pow, map_zpow₀, cs (h0.trans h) m'] at this
    exact a2.not_ge this
  refine (U.finite_toSet.biUnion (t := fun A => {ρ | 0 < ρ ∧ ∃ μ, v930162 β X.x (b i) ρ μ ∧
    {φ ∈ μ.valuationSubring | C'.v542217 F φ} = A}) fun A _ => Set.Subsingleton.finite ?_).subset
    fun ρ ⟨h, μ, m, hU⟩ => Set.mem_biUnion hU ⟨h, μ, m, rfl⟩
  rintro ρ ⟨h, μ, m, e⟩ ρ' ⟨h', μ', m', e'⟩
  exact le_antisymm (not_lt.mp fun k => key _ _ _ _ h' k m' m (e'.trans e.symm))
    (not_lt.mp fun k => key _ _ _ _ h k m m' (e.trans e'.symm))

end w439130.w893729.v010040
