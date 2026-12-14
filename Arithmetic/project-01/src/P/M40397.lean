module
public import P.M36517

noncomputable section
namespace w439130.w611278.Dual.w366615

variable {F : Type} [Field F] [Algebra w687479 F] {g : ℕ}

theorem w568667 (hB : w135282) {T : Fin g → F} (h : AlgebraicIndependent w687479 T) :
    LinearIndependent F fun i => KaehlerDifferential.D w687479 F (T i) := by
  by_contra hn
  apply ((hB w687479 F g T).2.1.1 h)
  simp only [v489398, one_smul]
  exact (exteriorPower.ιMulti F g).map_linearDependent _ hn

public theorem w520712 : w233637 := by
  intro F _ _ s v g T hB w573381 hT
  obtain ⟨-, -, D, hD⟩ := (hB w687479 F g T).2.2 hT.basis
  have hli := w568667 hB hT.basis.1
  have coeff : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D w687479 F f = ∑ j, a j • KaehlerDifferential.D w687479 F (T j) → ∀ j, D j f = a j := by
    intro f a ha j
    have := Fintype.linearIndependent_iff.1 hli (fun j => D j f - a j) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← ha, sub_self])
    exact sub_eq_zero.1 (this j)
  have hint : ∀ j f, v f ≤ 1 → v (D j f) ≤ 1 := by
    intro j f hf
    obtain ⟨a, ha, hda⟩ := hT.span f hf
    rw [coeff f a hda j]
    exact ha j
  refine ⟨D, fun i j =>
    coeff (T i) (fun j => if i = j then 1 else 0) (by simp [ite_smul, Finset.sum_ite_eq]) j, hint, fun j f hf => ?_⟩
  by_cases w029106 : f = 0
  · simp [w029106]
  obtain ⟨K, π, hSK, -, w452736, w237831, w107972⟩ := w573381.level {f}
  obtain ⟨n, hn⟩ := w107972 f (hSK (by simp)) w029106
  have w190203 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 w452736)
  have hn1 : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ w190203 w237831).1 (hn ▸ hf)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn1.le
  rw [zpow_natCast] at hn
  have hm : m ≠ 0 := by omega
  have hc : π ^ m ≠ 0 := pow_ne_zero _ w452736
  have hvc : v (algebraMap w687479 F (π ^ m)) = s.v π ^ m := by rw [w573381.const, map_pow]
  obtain ⟨u, hu⟩ : ∃ u, u = (algebraMap w687479 F (π ^ m))⁻¹ * f := ⟨_, rfl⟩
  have hfu : f = π ^ m • u := by
    rw [Algebra.smul_def, hu, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc), one_mul]
  have hu1 : v u ≤ 1 := by
    rw [hu, map_mul, map_inv₀, hvc, hn, inv_mul_cancel₀ (pow_ne_zero _ w190203.ne')]
  rw [hfu, (D j).map_smul, Algebra.smul_def, map_mul, hvc]
  calc s.v π ^ m * v (D j u) ≤ s.v π ^ m * 1 := mul_le_mul_of_nonneg_left (hint j u hu1) zero_le
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ w190203.le w237831 hm

end w439130.w611278.Dual.w366615
