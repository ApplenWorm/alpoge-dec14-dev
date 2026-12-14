module
public import P.M64160
public import P.M51028
public import P.M41431

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset Real NumberField IsDedekindDomain Module w439130.V.w618655 Height

private lemma w691667 {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma w598539 {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : w536890 e t) : w536890 e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma w744154 {K : Type} [Field K] [NumberField K] (x : K) : v818239 (x - 1) ≤ v818239 x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold v818239
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem w903589 : w795867 := by
  intro w739387 G w011199 r k g ε w105152 w840286 w311964 K _ _ hK S s u T hT hs hu hS w941848 w070823 w647923
  obtain ⟨K', _, _, φ, v, w573381, hgen⟩ := w822899 K (k + 1) (Fin.cons s u)
  have w961853 : φ (v 0) = s := by simpa using w573381 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using w573381 j.succ
  obtain ⟨w173801, Q, w403273, w579418, hunit⟩ := v478784 K K' φ S
  have w237745 : finrank ℚ K' ≤ finrank ℚ K := w691667 φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← w961853, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have w702253 : ¬ w536890 (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply w647923
    convert w598539 φ _ _ h using 2 with o
    cases o <;> simp [w961853, hvs]
  have hQ : ∀ p ∉ Q, v121985 p (v 0) = 0 ∧ ∀ j : Fin k, v121985 p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [w961853]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := w011199 g k w105152 K' (w237745.trans (hK.trans w840286))
    (v 0) (fun j => v j.succ) hs' hu' w702253 Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with w170637
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [w170637]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * v818239 x := fun x => by
    unfold v818239; rw [← w170637]; field_simp
  have w382363 : ∀ j : Fin k, v818239 (v j.succ) = v818239 (u j) := fun j => by rw [← w173801, hvs]
  have hX : 0 ≤ ∑ j, v818239 (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, v818239 (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * v818239 (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← w382363]
          have := w744154 (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, v818239 (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := w311964
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have w463900 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have w067279 : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, v818239 (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← w173801, w961853]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, v818239 (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, v818239 (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk w463900) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine w739387 r K' (k + 1) v T (w237745.trans hK) hT hgen fun j => ?_
    rw [← w173801, w573381 j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using w941848
    · simpa using w070823 i
  have w964944 : (∑ q ∈ S, ∑ j, (max 0 (v121985 q (u j - 1)) : ℝ) * w370835 q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (v121985 p (v j.succ - 1)) : ℝ) * w370835 p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := w579418 (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, w370835 p ≤ (∑ q ∈ S, w370835 q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at w403273
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine w964944.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have w053627 : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, w067279, hdisc, w053627, hQ', hG]

end w387988.w898504.w363232
