import P.M71744

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F} (w721986 : w419459 (ω := ω) B) (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

omit w721986 in
theorem w366143 (he : w814285 e) [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 F)) (c : ℝ)
    (hc : ∀ k i, w168457 (g k i) ≤ c) :
    Real.log (v232916 (w544267 e g)) ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by
  have w713276 : Nonempty (Fin (finrank ℚ F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (w835620.w699116 _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ F)) ^ 2 := by positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × w209440 F) × (ι × w209440 F) => (w544267 e g p.1 p.2).natAbs)
  rw [v232916, hp]
  rcases Nat.eq_zero_or_pos (w544267 e g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (w338589 e he g p.1 p.2).trans ?_
  have h3 : house ((g p.1.1 p.2.1 : 𝓞 F) : F) ≤ Real.exp (w168457 (g p.1.1 p.2.1)) := by
    rw [w168457, Real.exp_log (by positivity)]
    exact le_max_right _ _
  rw [Real.exp_add, mul_comm (Real.exp c)]
  exact mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 (hc _ _))) (Real.exp_pos _).le

theorem w125611 (d : v622112 A) (he : w814285 e) (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ)
    (hS : B.v968609 S) (hg : Function.Injective g.mulVec) (hc : ∀ k i, w168457 (g k i) ≤ c) :
    d.deg (w842399 w721986 e S) / (2 * finrank ℚ F) -
        Fintype.card ι * (c + w848556 F + Real.log (1 + Fintype.card ι)) ≤
      d.deg (w842399 w721986 e (S.map (v341367 g) : B.M.Sub ι)) / (2 * finrank ℚ F) := by
  have hD := w835620.w042385 (𝔽 := F)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (v341367 g) : B.M.Sub ι) = S := v747052.Sub.w998530 fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set Y := w842399 w721986 e S
  set D : ℝ := (finrank ℚ F : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ F)) ^ 2
  have hY := w405565 w721986 e hS
  have h := d.w373349 (w544267 e g) Y hY (w984915 e hg)
  rw [← w590100 w721986 e g S] at h
  have w240723 := w773256.w827549 (w544267 e g) hY
  have hlg : w322504.w553964 Y ≤ m * (D + D) := by
    refine (w322504.w367611.monotone le_top).trans_eq ?_
    rw [w322504.w038050, A.mass, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hc0 : 0 ≤ c := (w835620.w699116 _).trans (hc (Classical.arbitrary ι) (Classical.arbitrary ι))
  have w823810 : 0 ≤ Real.log (v232916 (w544267 e g)) := Real.log_natCast_nonneg _
  have w463900 := w366143 e he g c hc
  have w575453 := w835620.w126189 (w544267 e g)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add] at w575453
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := F))
  have hsplit : Real.log (1 + m * (D + D)) ≤ Real.log (1 + m) + Real.log (2 * D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have w970660 : 0 ≤ Real.log D := Real.log_nonneg hD1
  have h2D : Real.log (2 * D) ≤ s := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    have := Real.log_two_lt_d9
    nlinarith [sq_nonneg (Real.log D)]
  have hs0 : 0 ≤ s := by positivity
  have w728137 : w322504.w553964 Y * Real.log (v232916 (w544267 e g)) ≤ m * (D + D) * (c + 8 * s) :=
    mul_le_mul hlg w463900 w823810 (by positivity)
  have w413249 : 0 ≤ m * (D + D) := by positivity
  have w809200 : w522081 (w544267 e g) ≤ m * (D + D) * (Real.log (1 + m) + s) :=
    w575453.trans (mul_le_mul_of_nonneg_left (hsplit.trans (by linarith)) w413249)
  have hr := w835620.w530929 F
  have hr' : 0 ≤ m * (D + D) * w836812 F := mul_nonneg w413249 hr
  have h2 : (0 : ℝ) < 2 * D := by positivity
  rw [div_sub' h2.ne', div_le_div_iff_of_pos_right h2]
  unfold w848556
  nlinarith

end w750358

end w439130.w906888
