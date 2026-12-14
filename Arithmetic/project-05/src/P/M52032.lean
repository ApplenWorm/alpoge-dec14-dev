module
public import P.M69911

@[expose] public section

noncomputable section
namespace w387988.w430892.w642734

theorem w453894 {M : Type} [AddCommGroup M] (f : Module.End ℤ M) (H : AddSubgroup M)
    (hH : ∀ b, b ∈ H ↔ f b ∈ H) {Φ : Polynomial ℤ} (hΦ : Φ ≠ 0) {g : ℕ} (hs : w849874 g Φ) :
    ∃ Ψ : Polynomial ℤ, 1 ≤ Ψ.natDegree ∧ Ψ.coeff 0 ≠ 0 ∧ w849874 g Ψ ∧
      ∀ t, Polynomial.aeval f Φ t ∈ H → Polynomial.aeval f Ψ t ∈ H := by
  obtain ⟨k, hk⟩ : ∃ k, k = Φ.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨Φ₀, w946323⟩ : Polynomial.X ^ k ∣ Φ :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have hcoeff : ∀ i, Φ₀.coeff i = Φ.coeff (i + k) := fun i => by
    rw [w946323, Polynomial.coeff_X_pow_mul]
  have h0 : Φ₀.coeff 0 ≠ 0 := by
    rw [hcoeff, zero_add, hk]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hΦ
  have w795580 : Φ₀.natDegree ≤ Φ.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [hcoeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have w462571 : ∀ n (b : M), (f ^ n) b ∈ H → b ∈ H := by
    intro n
    induction n with
    | zero => intro b hb; simpa using hb
    | succ n ih =>
      intro b hb
      rw [pow_succ', Module.End.mul_apply] at hb
      exact ih _ ((hH _).2 hb)
  have w424931 : ∀ t, Polynomial.aeval f Φ t ∈ H → Polynomial.aeval f Φ₀ t ∈ H := by
    intro t ht
    rw [w946323, map_mul, map_pow, Polynomial.aeval_X, Module.End.mul_apply] at ht
    exact w462571 _ _ ht
  have hc : (Φ₀.coeff 0).natAbs ≤ g := hcoeff 0 ▸ hs.2 _
  by_cases h1 : 1 ≤ Φ₀.natDegree
  · exact ⟨Φ₀, h1, h0, ⟨w795580.trans hs.1, fun i => hcoeff i ▸ hs.2 _⟩, w424931⟩
  set c := Φ₀.coeff 0
  have hC : Φ₀ = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hg : 1 ≤ g := le_trans (Int.natAbs_pos.2 h0) hc
  refine ⟨Polynomial.C c * Polynomial.X - Polynomial.C c, ?_, ?_, ⟨?_, fun i => ?_⟩, fun t ht => ?_⟩
  · rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ h0]
  · simpa using h0
  · rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ h0]
    exact hg
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    split_ifs <;> simp [hc]
  · have hct : c • t ∈ H := by simpa [hC] using w424931 t ht
    have w174877 : f (c • t) ∈ H := (hH _).1 hct
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, LinearMap.sub_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply] at w174877 ⊢
    exact H.sub_mem (by simpa [map_zsmul] using w174877) hct

end w387988.w430892.w642734
