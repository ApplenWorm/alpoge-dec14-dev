module
public import P.M11172

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w615998
open MvPolynomial w439130.V.w618655

theorem w153739 {γ : Type} (q : MvPolynomial γ ℚ) :
    ∃ (N : ℤ) (q' : MvPolynomial γ ℤ), N ≠ 0 ∧ map (algebraMap ℤ ℚ) q' = C (N : ℚ) * q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m a =>
    refine ⟨a.den, monomial m a.num, by exact_mod_cast a.den_nz, ?_⟩
    rw [map_monomial, C_mul_monomial, eq_intCast (algebraMap ℤ ℚ), mul_comm]
    congr 1
    exact_mod_cast (Rat.mul_den_eq_num a).symm
  | add p q hp hq =>
    obtain ⟨N₁, p', hN₁, hp'⟩ := hp
    obtain ⟨N₂, q', hN₂, hq'⟩ := hq
    refine ⟨N₁ * N₂, C N₂ * p' + C N₁ * q', mul_ne_zero hN₁ hN₂, ?_⟩
    rw [map_add, map_mul, map_mul, hp', hq', map_C, map_C]
    simp only [eq_intCast (algebraMap ℤ ℚ), Int.cast_mul, C_mul]
    ring

private theorem w006819 {γ k σ : Type} [CommRing k] (c : γ → k) (e : MvPolynomial γ ℤ) :
    aeval (fun j => (C (c j) : MvPolynomial σ k)) e = C (aeval c e) := by
  induction e using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w374898 {γ k σ : Type} [Field k] [CharZero k] {c : γ → k} (hc : gen c = ⊤) (p : MvPolynomial σ k) :
    ∃ (e : MvPolynomial γ ℤ) (Q : MvPolynomial (γ ⊕ σ) ℤ), aeval c e ≠ 0 ∧
      C (aeval c e) * p = aeval (Sum.elim (fun j => C (c j)) X) Q := by
  have w994600 : ∀ e : MvPolynomial γ ℤ,
      aeval (Sum.elim (fun j => (C (c j) : MvPolynomial σ k)) X) (rename Sum.inl e) = C (aeval c e) := by
    intro e
    rw [aeval_rename]
    exact w006819 c e
  have w107972 : ∀ q : MvPolynomial γ ℚ, ∃ (N : ℤ) (q' : MvPolynomial γ ℤ), N ≠ 0 ∧ aeval c q' = N * aeval c q := by
    intro q
    obtain ⟨N, q', hN, hq'⟩ := w153739 q
    refine ⟨N, q', hN, ?_⟩
    have := congrArg (aeval c) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast] at this
  induction p using MvPolynomial.induction_on with
  | C a =>
    by_cases ha : a = 0
    · exact ⟨1, 0, by simp, by simp [ha]⟩
    have hmem : a ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨f, rfl⟩ := hr
    obtain ⟨g, rfl⟩ := hs
    have hg : aeval c g ≠ 0 := fun h => ha (by simp [h])
    obtain ⟨M, f', hM, hf'⟩ := w107972 f
    obtain ⟨N, g', hN, hg'⟩ := w107972 g
    refine ⟨C M * g', C N * rename Sum.inl f', ?_, ?_⟩
    · rw [map_mul, aeval_C, hg', eq_intCast (algebraMap ℤ k)]
      exact mul_ne_zero (by exact_mod_cast hM) (mul_ne_zero (by exact_mod_cast hN) hg)
    · have hR : aeval (Sum.elim (fun j => (C (c j) : MvPolynomial σ k)) X) (C N * rename Sum.inl f') =
          C ((N : k) * aeval c f') := by
        rw [map_mul, w994600, aeval_C, eq_intCast (algebraMap ℤ (MvPolynomial σ k)), C_mul, map_intCast]
      rw [hR, ← C_mul]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C, eq_intCast (algebraMap ℤ k), hf', hg']
      field_simp
  | add p q hp hq =>
    obtain ⟨e₁, Q₁, he₁, hQ₁⟩ := hp
    obtain ⟨e₂, Q₂, he₂, hQ₂⟩ := hq
    refine ⟨e₁ * e₂, rename Sum.inl e₂ * Q₁ + rename Sum.inl e₁ * Q₂, by simpa using mul_ne_zero he₁ he₂, ?_⟩
    simp only [map_add, map_mul, w994600, ← hQ₁, ← hQ₂]
    ring
  | mul_X p i hp =>
    obtain ⟨e, Q, he, hQ⟩ := hp
    refine ⟨e, Q * X (Sum.inr i), he, ?_⟩
    rw [map_mul, ← hQ, aeval_X, Sum.elim_inr, mul_assoc]

end w615998
end w387988.w430892
