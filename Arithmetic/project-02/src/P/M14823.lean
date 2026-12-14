import P.M38215
import P.M91153

namespace w630365

namespace w743285

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem w465852 {L : Type} [Field L] [Algebra k L] {p : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hp : p.IsHomogeneous m) (u : L) (y : Fin (r + 1) → L) : aeval (u • y) p = u ^ m * aeval y p := by
  rw [aeval_def, aeval_def]
  exact w675249.w709611 (algebraMap k L) hp u y

theorem v915932.smul (hρ : w387988.w430892.v178736 ρ) {y : Fin (r + 1) → E} (hy : v915932 ρ y) {u : E}
    (hu : u ≠ 0) : v915932 ρ (u • y) := by
  refine ⟨smul_ne_zero hu hy.1, fun i => ?_⟩
  obtain ⟨m, hm⟩ := hρ i
  rw [w465852 hm, hy.2 i, mul_zero]

theorem v254144 (hρ : w387988.w430892.v178736 ρ) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K} {b : Fin (r + 1)}
    (hξ : ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, v915932 ρ y → y b = 1 → aeval y a = 0))
    {s : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hs : s.IsHomogeneous e)
    (w418967 : ∀ (f : MvPolynomial (Fin (r + 1)) k) (m : ℕ), f.IsHomogeneous m →
      (∀ y : Fin (r + 1) → E, v915932 ρ y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) k,
        ∀ y : Fin (r + 1) → E, v915932 ρ y → y j = 1 → aeval y f = aeval y (s * t)) :
    (RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical := by
  intro g ⟨N, hN⟩
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hN
  obtain ⟨t₀, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have ha' := (hξ a).1 (by simpa using ha)
  have h1 : ∀ y : Fin (r + 1) → E, v915932 ρ y → y b = 1 → aeval y s = 0 → aeval y g = 0 := by
    intro y hy hyb hsy
    have := congrArg (aeval y) hac
    rw [map_add, ha' y hy hyb, map_mul, hsy, mul_zero, add_zero, map_pow] at this
    exact pow_eq_zero_iff'.1 this.symm |>.1
  obtain ⟨p, hp, hpg⟩ := w387988.w430892.w810767 g b g.totalDegree le_rfl
  have hf : (X b * p).IsHomogeneous (1 + g.totalDegree) := (isHomogeneous_X k b).mul hp
  have h2 : ∀ y : Fin (r + 1) → E, v915932 ρ y → aeval y s = 0 → aeval y (X b * p) = 0 := by
    intro y hy hsy
    rw [map_mul, aeval_X]
    by_cases hyb : y b = 0
    · rw [hyb, zero_mul]
    · have hy' := hy.smul hρ (inv_ne_zero hyb)
      have w342608 : ((y b)⁻¹ • y) b = 1 := by simp [hyb]
      have hs' : aeval ((y b)⁻¹ • y) s = 0 := by rw [w465852 hs, hsy, mul_zero]
      have hg' := h1 _ hy' w342608 hs'
      rw [← hpg E _ w342608, w465852 hp] at hg'
      rcases mul_eq_zero.1 hg' with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 (inv_ne_zero hyb)
      · rw [h, mul_zero]
  obtain ⟨t, ht⟩ := w418967 _ _ hf h2 b
  have h3 : g - s * t ∈ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := by
    rw [RingHom.mem_ker]
    refine (hξ _).2 fun y hy hyb => ?_
    have := ht y hy hyb
    rw [map_mul, aeval_X, hyb, one_mul, hpg E _ hyb] at this
    rw [map_sub, this, sub_self]
  have : g = (g - s * t) + t * s := by ring
  rw [this]
  exact Submodule.add_mem_sup h3 (Ideal.mem_span_singleton'.2 ⟨t, rfl⟩)

end w743285

end w630365
