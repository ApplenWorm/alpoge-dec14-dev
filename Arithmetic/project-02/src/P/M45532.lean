import P.M53953
import P.M32956
import P.M31591
import P.M35996

noncomputable section

namespace w439130.v917244

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w564828.v879065
open Fintype (card)

open v917244 in
theorem w192189 : w656419 := by
  intro w239323 G G' hGG' hLP w188932 g ι F _ _ _ x hι hd hx
  have hG := hGG'.1
  have w579870 : 0 < finrank ℚ F := Module.finrank_pos
  have hg1 : 1 ≤ g := w579870.trans_le hd
  obtain ⟨s, hsG, u, hT, hSp, -, w898539⟩ := w188932 g ι F x hι hd hx
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, (∑ l, ht (x l)) / ((g : ℝ) + 1) = Λ := ⟨_, rfl⟩
  rw [hΛ] at w898539
  obtain ⟨n, hn, hV0⟩ := w038834 u g hι
  obtain ⟨V, hV⟩ : ∃ V : ι → F, ∀ l, V l = ∑ a : Fin s, (n : F) ^ (a : ℕ) * u a l := ⟨_, fun _ => rfl⟩
  refine ⟨V, fun p hp hp0 => ?_, fun l => ?_, fun aI w452174 => ?_⟩
  ·
    have h := fun a => hT a p hp hp0
    unfold v680926 at h ⊢
    simp only [hV, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [show ∑ l, (n : F) ^ (a : ℕ) * u a l * aeval x (pderiv l p) =
        (n : F) ^ (a : ℕ) * ∑ l, u a l * aeval x (pderiv l p) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, h a, mul_zero]
  ·
    by_cases hc : ∃ a, u a l ≠ 0
    · exact Or.inl (by rw [hV]; exact hV0 l hc)
    · right
      rcases hSp 1 hg1 (fun _ => l) with hE | w251804
      · have h1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
        have h2 := Lift.le hGG' (hG.v073861 h1) (by norm_num)
        exact ((hLP (G g) F (x l)).2 hE).trans (by exact_mod_cast h2)
      · exfalso
        obtain ⟨a, ha⟩ := Function.ne_iff.1 (w251804.ne_zero 0)
        exact hc ⟨a, by simpa using ha⟩
  obtain ⟨w558785, w851052, w230659, w786103⟩ := w239323 F
  have w713276 : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have w437587 : 0 ≤ Λ := by
    rw [← hΛ]
    refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
    unfold ht
    positivity
  have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  set B : ℝ := ((s : ℝ) + 1) * ((g : ℝ) * s + 1) ^ s with hB
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    (one_le_pow₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
  have hnB : ∀ a : Fin s, (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ s := fun a => by
    have hn' : (n : ℝ) ≤ (g : ℝ) * s + 1 := by exact_mod_cast (by omega : n ≤ g * s + 1)
    calc (n : ℝ) ^ (a : ℕ) ≤ ((g : ℝ) * s + 1) ^ (a : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hn' _
      _ ≤ ((g : ℝ) * s + 1) ^ s := pow_le_pow_right₀ (by nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s),
          (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) a.2.le
  have hinf : ∀ v : InfinitePlace F, Real.log (v (V (aI v) / x (aI v))) ≤ Real.log B + Λ := fun v => by
    refine w779186 (by positivity) hB1 w437587 ?_
    have e : V (aI v) / x (aI v) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)) := by
      rw [hV, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    calc v (∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v)))
        ≤ ∑ a : Fin s, v ((n : F) ^ (a : ℕ) * (u a (aI v) / x (aI v))) := v.1.sum_le _ _
      _ ≤ ∑ _a : Fin s, ((g : ℝ) * s + 1) ^ s * Real.exp Λ := Finset.sum_le_sum fun a _ => by
          rw [map_mul, map_pow, InfinitePlace.map_natCast]
          exact mul_le_mul (hnB a) (w898539.1 v a (aI v)) (by positivity) (by positivity)
      _ = s * (((g : ℝ) * s + 1) ^ s * Real.exp Λ) := by simp
      _ ≤ B * Real.exp Λ := by
          rw [hB, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  simp only [w449595]
  refine le_trans (add_le_add (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _))
    (w509563 hD w786103 fun w => ?_)) ?_
  ·
    obtain ⟨w143865, hwr, w854262, hlt⟩ := w230659 w
    haveI := Fact.mk (w558785 w).2
    have hwq : w (((w558785 w : ℕ) : ℚ) : F) < 1 := by
      rw [hwr, padicNorm.padicNorm_p_of_prime]
      push_cast
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (w558785 w).2.one_lt)) w143865.ne'
    rw [Rat.cast_natCast] at hwq
    obtain ⟨ρ, w192077, w013895⟩ := w898539.2 (w558785 w)
    obtain ⟨c, hc1, w009678, hc3⟩ := w013895 w hwq (w452174 w)
    have hN1 : (1 : ℝ) ≤ Ideal.absNorm w.maximalIdeal.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => w.maximalIdeal.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    have w068227 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ ((w558785 w : ℕ) : ℝ) ^ w851052 w := by exact_mod_cast w854262
    have w083233 : ∀ a : Fin s, w ((n : F) ^ (a : ℕ)) ≤ 1 := fun a => by
      rw [map_pow]
      refine pow_le_one₀ (by positivity) ?_
      have := v576873.w296730 hwr (x := (n : ℚ)) (by exact_mod_cast padicNorm.of_nat (p := (w558785 w : ℕ)) n)
      rwa [Rat.cast_natCast] at this
    have w694965 : ∀ a, w ((ρ a : ℚ) : F) ≤ ((w558785 w : ℕ) : ℝ) ^ w851052 w := fun a => by
      rw [hwr]
      exact pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast w192077 a) _
    have e : V (w452174 w) / x (w452174 w) = ∑ a : Fin s, (n : F) ^ (a : ℕ) * (u a (w452174 w) / x (w452174 w) - c * ρ a) +
        c * ∑ a : Fin s, (n : F) ^ (a : ℕ) * (ρ a : F) := by
      rw [hV, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hy : w (V (w452174 w) / x (w452174 w)) ≤ max 1 (w c * ((w558785 w : ℕ) : ℝ) ^ w851052 w) := by
      rw [e]
      refine (w.add_le _ _).trans (max_le_max ?_ ?_)
      · refine v576873.v812981 w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (w083233 a) (by positivity) (hc3 a)
      · rw [map_mul]
        refine mul_le_mul_of_nonneg_left (v576873.v812981 w _ _ (by positivity) fun a _ => ?_) (by positivity)
        rw [map_mul]
        calc w ((n : F) ^ (a : ℕ)) * w ((ρ a : ℚ) : F) ≤ 1 * ((w558785 w : ℕ) : ℝ) ^ w851052 w :=
              mul_le_mul (w083233 a) (w694965 a) (by positivity) zero_le_one
          _ = _ := one_mul _
    try beta_reduce
    rw [← Real.log_pow]
    exact w157998 _ (by positivity) hy (by positivity) hc1 hN1 w068227 fun hp =>
      hlt c (w009678 (by by_contra h'; exact hp ⟨(), h'⟩))
  ·
    have w369194 : g * ((s + 1) * (g * s + 1) ^ s) ≤ G' g := by
      have s1 : s ≤ G^[1] g := by rw [Function.iterate_one]; exact hsG
      have g1 : g ≤ G^[1] g := hG.w016201 1 g
      have w648733 : g * s ≤ G^[1 + 1] g := hG.v904578 g1 s1
      have w705567 : 1 ≤ G^[1 + 1] g := le_trans hg1 (hG.w016201 _ g)
      have w971333 : g * s + 1 ≤ G^[1 + 1 + 1] g := hG.v707039 w648733 w705567
      have s2 : s ≤ G^[1 + 1] g := hG.up s1 (by norm_num)
      have w067502 : s + 1 ≤ G^[1 + 1 + 1] g := hG.v707039 s2 w705567
      have w624511 : s ≤ G^[1 + 1 + 1] g := hG.up s1 (by norm_num)
      have w857491 : (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1] g := hG.v049081 w971333 w624511
      have w002291 : s + 1 ≤ G^[1 + 1 + 1 + 1] g := hG.up w067502 (by norm_num)
      have pr : (s + 1) * (g * s + 1) ^ s ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.v904578 w002291 w857491
      have w120277 : g ≤ G^[1 + 1 + 1 + 1 + 1] g := hG.w016201 _ g
      exact Lift.le hGG' (hG.v904578 w120277 pr) (by norm_num)
    have hbound : (g : ℝ) * B ≤ G' g := by rw [hB]; exact_mod_cast w369194
    have w387345 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log B + Λ) = finrank ℚ F * (Real.log B + Λ) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast InfinitePlace.sum_mult_eq
    have w495113 : (finrank ℚ F : ℝ) * Λ = (∑ l, logHeight₁ (x l)) / ((g : ℝ) + 1) := by
      rw [← hΛ, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
    have w837082 : Real.log B ≤ B := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have w375690 : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    have w600512 : (finrank ℚ F : ℝ) * Real.log B ≤ g * B :=
      mul_le_mul w375690 w837082 (Real.log_nonneg hB1) (Nat.cast_nonneg _)
    rw [w387345, mul_add, w495113]
    linarith

end w439130.v917244
