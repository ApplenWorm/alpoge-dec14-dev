import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w013965 {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ} (hI : w706670 L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    w081366 L Ω B (v500975 s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [v500975, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.w301740 _

theorem w918803 : w934357 := by
  intro k w265582 w733344 w302158 m768693 hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.w246212 ha0
  obtain ⟨w217862, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', w681963⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := w302158 L Ω K t x hb hK _ _ G e w217862
  obtain ⟨M', hM'⟩ := w302158 L Ω K t x hb hK _ _ G e' w217862
  obtain ⟨p1, p2, w042049, w182631⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z hI hn ε e M hε he hM
  obtain ⟨w087246, w105579, w358612, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h B z hI hn 1 e' M' (by simp) w681963 hM'
  have s1 := (hT L Ω t hb _ ν h.w246212 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.w246212 1 (by simp)).2.1
  set δ := w180682 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : w081366 L Ω B (v892529 K t) := w013965 hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have w169090 := hn.w169090
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have w190203 : (0 : ℝ) < q := hδ.trans_lt w094685
  have ev : ∀ N, B (w859874 + q • v892529 K t) N = B w859874 N + q * B (v892529 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (w859874 + q • v892529 K t) (w859874 + q • v892529 K t) = B w859874 w859874 + 2 * q * B (v892529 K t) w859874 := by
    rw [ev, hI.symm w859874, hI.symm (v892529 K t) (_ + _), ev, ev, hn.w511031, hI.symm w859874 (v892529 K t)]
    ring
  have Hc : B (w859874 + q • v892529 K t) (∑ i, (M i - D)) = B w859874 w859874 + (q + δ) * B (v892529 K t) w859874 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (w042049 i).1, (w042049 i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B w859874 w859874 + 2 * q * B (v892529 K t) w859874 := by positivity
  have key := m768693 L Ω K t x hb hK B hI _ _ G e e' M M' D (w859874 + q • v892529 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D w859874 w418122 h)
  · rw [HH, Hc] at key
    have w456038 : (B w859874 w859874 + (q + δ) * B (v892529 K t) w859874) ^ 2 ≤ (B w859874 w859874 + 2 * q * B (v892529 K t) w859874) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have w475049 := w182631 a hg ha
    have w303567 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B w859874 w859874 + 2 * q * B (v892529 K t) w859874 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have w824431 := mul_lt_mul_of_pos_right w423175 fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at w824431
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [w087246, w105579]
      positivity
    · rw [(w358612 i).1, (w358612 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.w396091 N hN') (mul_nonneg w190203.le (hf N hN'))

end w439130.w893729.v024315
