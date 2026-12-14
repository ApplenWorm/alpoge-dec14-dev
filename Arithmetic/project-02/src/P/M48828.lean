module
public import P.M61430
public import P.M62051

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain w351061
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w187870 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : w707386 E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    w707386 E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  w885205 v c a := (h.w885205 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem w979426.w461314 {G : ℕ → ℕ} (hG : w767388 G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : w979426 F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (w446003 : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.w026892 E k n D) (hu : LinearIndependent F u) (w477261 : Submodule.span F (Set.range u) = E)
    (w592256 : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (w438057 F J).v185148.size
      ((S.frame c).w021049 (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      w707386 E (S.v922057 E k) (S.norm B k)
        ((w126701^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ w126701^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (w438057 F J).size (P a c) ≤ w126701^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (w126701^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with w842274
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.w126701
  set c := w126701 G b with w839225
  set q := w126701^[2] G b with w072005
  have w009678 : 2 ≤ c := by have := hH.w188650 b; omega
  have w405886 : G^[1 + 40] b ≤ c := hG.w033403 (by norm_num) le_rfl
  have w173639 : 11 * c ≤ q := by
    have h1 : c ≤ (w126701 G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (w126701 G)^[2] b := hH.v764192 (i := 0) (by norm_num)
    exact hG.w219179 (k := 1) (n := 3) (by norm_num) (hH.v904578 h2 h1)
  obtain ⟨M, hM, w221939⟩ := w979426.w146919 hG (i := 1) (hG.v558824 1 hΦ) (hG.v558824 1 hm)
    (hG.v558824 1 hn) (hG.v558824 1 hB) (hG.v558824 1 hd) w446003 hE hu w477261
    fun c γ hγ j => (w438057 F J).w940624 hG (i := 0) (w592256 c γ hγ) j
  obtain ⟨f, lam, hf⟩ := w221939.w417423 hG hd hm (fun v s t => w979426.v789241 s t)
    (fun v a s => w979426.v434243 a s)
  obtain ⟨P, -, hP, -, w627885, -⟩ := w221939.w018588 hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have w916902 : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have w119461 : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast w221939.pos
  have w260099 : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w405886) (zero_le_one.trans hL))
  have w043610 := Real.log_nonneg hM1
  have w017274 : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast w173639 : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have w679492 : c ≤ q := by omega
  refine ⟨f, lam, P, w187870 hf ?_ fun v x => w979426.v466085 x, hP,
    fun a i => w165395.mpr ((w627885 a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast w679492) (pow_le_pow_right₀ hD1 w679492) (by positivity) (by positivity)
  have hlo := w221939.w278393 hf a
  have hhi := w221939.v485862 hf a
  have w646646 : (0 : ℝ) < M := by exact_mod_cast w221939.pos
  have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  · have := Real.log_le_log hpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith

end w439130.w250134
