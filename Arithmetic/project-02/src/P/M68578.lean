import P.M40050

namespace w439130.w902588.v581810

open IntermediateField
open scoped NNReal Classical

namespace w667325

theorem w065243 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [CharZero L] (b : w267866 L t) (q : ℚ)
    (h : b.1 (q : Ω) < 1) : q = 0 := by
  by_contra hq
  have := b.2.1 (q : L) (Rat.cast_ne_zero.mpr hq)
  rw [map_ratCast] at this
  rw [this] at h
  exact lt_irrefl _ h

theorem v441871 {Ω : Type} [Field Ω] (v : Valuation Ω ℝ≥0) {x y : Ω} (hx : v x < 1) (hy : v y < 1) :
    v (x - y) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem v584265 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : v696127 L t) (b : w267866 L t)
    (τ : Ω) (ρ ρ' : ℚ) (h : w673117 b τ ρ) (h' : w673117 b τ ρ') : ρ = ρ' := by
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have key : ∀ x : Ω, b.1 (x - ρ) < 1 → b.1 (x - ρ') < 1 → ρ = ρ' := fun x h1 h2 => by
    have := v441871 b.1 h2 h1
    rw [show x - (ρ' : Ω) - (x - ρ) = ((ρ - ρ' : ℚ) : Ω) by push_cast; ring] at this
    exact sub_eq_zero.mp (w065243 b _ this)
  rcases b.2.2 with hi | ⟨c, hc⟩
  · exact key _ (h.1 hi) (h'.1 hi)
  · exact key _ (h.2 c hc) (h'.2 c hc)

end w667325

set_option maxHeartbeats 2000000 in
open w667325 in
theorem w732289 : w786966 := by
  intro w473844 w245618 L Ω _ _ _ t hB τ φ hφ
  have w878357 := w245618.mean L Ω t hB
  haveI := hB.char
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  refine ⟨fun b ρ hρ => v584265 hB b τ ρ (φ b) hρ (hφ b), ?_⟩
  obtain ⟨N, -, hs, -⟩ := w878357.level ⟨⊥, inferInstance⟩ {τ}
  have hτ : τ ∈ N.1 := hs _ (by simp)
  have ht : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  obtain ⟨w459568, π, hsurj, -, hlg, w387345, hK⟩ := w878357.w683356 N
  letI := w459568
  set w975862 : N.1 := ⟨t, ht⟩ with w187204
  set w588336 : N.1 := ⟨τ, hτ⟩ with w747488
  have hnc : ∀ c : L, w975862 ≠ algebraMap L N.1 c := fun c h => hB.trans (by
    have : t = algebraMap L Ω c := congrArg Subtype.val h
    rw [this]; exact isAlgebraic_algebraMap c)
  have w846707 : w975862 ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  obtain ⟨D, hD⟩ := w473844.w348956 L N.1 w975862 hnc
  set X : Frame L N.1 := ⟨w975862, D, hD⟩ with hX
  have hKX := hK X rfl
  have loc : ∀ b : w267866 L t, ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.v163401 (π b) w588336 ∧ (m : ℝ) * b.v791575 N = 1 := by
    intro b
    have hu := (w878357.w405995 N b).1
    set P := π b with hP
    have bpos : ∀ x : N.1, x ≠ 0 → (0 : ℝ) < b.1 (x : Ω) := fun x hx => by
      have : b.1 (x : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hx (Subtype.ext h))
      exact_mod_cast pos_iff_ne_zero.mpr this
    have w497500 : ∀ x : N.1, b.1 (x : Ω) < 1 → P.v494659 1 x := fun x h => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · right
        have hl := Real.log_neg (bpos x hx) (by exact_mod_cast h)
        have e := hlg b x
        unfold w553964 at e
        have : (0 : ℝ) < P.v121985 x := by
          by_contra hh; push_neg at hh; nlinarith
        exact_mod_cast (show (0 : ℤ) < P.v121985 x by exact_mod_cast this)
    have fin : ∀ (s h : N.1) (K0 : ℤ), s ≠ 0 → w588336 = (algebraMap L N.1 (φ b : L) + h) * (D s / s) → P.v494659 1 h →
        P.v494659 (-K0 - 1) (D s / s) → X.K P = K0 → w553964 (b.1 (s : Ω)) = 1 →
        ∃ m : ℤ, ((φ b * m : ℚ) : L) = X.v163401 P w588336 ∧ (m : ℝ) * b.v791575 N = 1 := by
      intro s h K0 hs0 w020018 hh hw hK0 hls
      refine ⟨P.v121985 s, ?_, ?_⟩
      · have hreg : X.v163401 P (h * (D s / s)) = 0 := by
          apply w473844.w921809 L N.1 X P
          have := w877358.w058150 P w473844.w633397 hh hw
          rw [hK0]; convert this using 1; ring
        have w463900 : X.v163401 P (X.D s / s) = (P.v121985 s : L) := w473844.w353015 L N.1 X P s hs0
        rw [w020018, add_mul, (w473844.w848692 L N.1 X P _ _ 0).1, (w473844.w848692 L N.1 X P (D s / s) 0 (φ b : L)).2,
          hreg, add_zero]
        rw [show X.D = D from rfl] at w463900
        rw [w463900]; push_cast; ring
      · rw [← hls, hlg b s]
    rcases b.2.2 with hi | ⟨c, hc⟩
    ·
      set s : N.1 := w975862⁻¹ with w039754
      have hs0 : s ≠ 0 := inv_ne_zero w846707
      have hDs : D s / s = -s := by
        rw [w039754, Derivation.leibniz_inv, hD, smul_eq_mul, mul_one]
        field_simp
      have hls : w553964 (b.1 (s : Ω)) = 1 := by
        rw [w039754, show ((w975862⁻¹ : N.1) : Ω) = t⁻¹ from rfl, map_inv₀]
        unfold w553964 at hi ⊢
        rw [NNReal.coe_inv, Real.log_inv]; linarith
      set m := P.v121985 s with hm
      have w952903 : (m : ℝ) * b.v791575 N = 1 := by rw [← hls, hlg b s]
      have w284176 := hKX b
      rw [hi] at w284176
      have w691230 : X.K P = -m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.v791575 N = ((-m - 1 : ℤ) : ℝ) * b.v791575 N := by
          push_cast; rw [w284176]; norm_num; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (-w975862 * w588336 - algebraMap L N.1 (φ b : L)) (-m - 1) hs0 ?_ ?_ ?_ w691230 hls
      · rw [hDs, w039754]; field_simp; ring
      · apply w497500
        have := (hφ b).1 hi
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (w877358.w428718 P (neg_ne_zero.mpr hs0)).mpr ?_
        rw [w877358.v755959 P w473844.w633397]; omega
    ·
      set s : N.1 := w975862 - algebraMap L N.1 c with w039754
      have hs0 : s ≠ 0 := fun h => hnc c (sub_eq_zero.mp h)
      have hDs : D s / s = 1 / s := by
        rw [w039754, map_sub, hD, Derivation.map_algebraMap, sub_zero]
      have hls : w553964 (b.1 (s : Ω)) = 1 := hc
      set m := P.v121985 s with hm
      have w952903 : (m : ℝ) * b.v791575 N = 1 := by rw [← hls, hlg b s]
      have hbt : 0 ≤ w553964 (b.1 t) := by
        have h1 : b.1 (t - algebraMap L Ω c) < 1 := by
          have hp := bpos s hs0
          have : Real.log (b.1 (s : Ω)) = -1 := by unfold w553964 at hls; linarith
          have h2 : (b.1 (s : Ω) : ℝ) < 1 := by
            rw [← Real.exp_log hp, this, ← Real.exp_zero, Real.exp_lt_exp]; norm_num
          exact_mod_cast h2
        have h2 : b.1 (algebraMap L Ω c) ≤ 1 := by
          by_cases hc0 : c = 0
          · rw [hc0, map_zero, map_zero]; exact zero_le_one
          · rw [b.2.1 c hc0]
        have h3 : b.1 t ≤ 1 := by
          have := Valuation.map_add b.1 (t - algebraMap L Ω c) (algebraMap L Ω c)
          rw [sub_add_cancel] at this
          exact le_trans this (max_le h1.le h2)
        unfold w553964
        have : Real.log (b.1 t) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h3)
        linarith
      have w284176 := hKX b
      rw [min_eq_left hbt] at w284176
      have w691230 : X.K P = m - 1 := by
        have : ((X.K P : ℤ) : ℝ) * b.v791575 N = ((m - 1 : ℤ) : ℝ) * b.v791575 N := by
          push_cast; rw [w284176]; nlinarith
        exact_mod_cast mul_right_cancel₀ (ne_of_gt hu) this
      refine fin s (s * w588336 - algebraMap L N.1 (φ b : L)) (m - 1) hs0 ?_ ?_ ?_ w691230 hls
      · rw [hDs]; field_simp; ring
      · apply w497500
        have := (hφ b).2 c hc
        rw [← map_ratCast (algebraMap L Ω)] at this
        exact this
      · rw [hDs]
        refine (w877358.w428718 P (one_div_ne_zero hs0)).mpr ?_
        rw [one_div, w877358.w926864 P w473844.w633397 hs0]; omega
  choose m hm using loc
  set w858668 := Function.surjInv hsurj with w523364
  set r : w877358 L N.1 → ℚ := fun P => φ (w858668 P) * m (w858668 P) with hr
  have hres : ∀ P, (r P : L) = X.v163401 P w588336 := fun P => by
    have e := (hm (w858668 P)).1
    rw [Function.surjInv_eq hsurj P] at e
    exact e
  have w877478 : ∀ b, r (π b) = φ b * m b := fun b =>
    Rat.cast_injective ((hres (π b)).trans (hm b).1.symm)
  have w290478 : ∀ b, (φ b : ℝ) = (r (π b) : ℝ) * b.v791575 N := fun b => by
    rw [w877478 b]; push_cast; rw [mul_assoc, (hm b).2, mul_one]
  obtain ⟨S, hS0, w956764⟩ := w473844.w414093 L N.1 X w588336
  have supp : ∀ P, (fun P => (r P : ℝ)) P ≠ 0 → P ∈ S := fun P hP => by
    by_contra w572634
    apply hP
    have := hS0 P w572634
    rw [← hres P] at this
    simp only [Rat.cast_eq_zero] at this ⊢
    exact this
  set ψ : w877358 L N.1 →₀ ℝ := Finsupp.onFinset S (fun P => (r P : ℝ)) supp with hψ
  have w022619 : (fun b => (φ b : ℝ)) = fun b => ψ (π b) * b.v791575 N := funext fun b => by
    rw [hψ, Finsupp.onFinset_apply, w290478 b]
  rw [w022619]
  refine ⟨(w387345 ψ).1, ?_⟩
  rw [(w387345 ψ).2, hψ, Finsupp.onFinset_sum _ (fun _ => rfl)]
  have w168498 : ((∑ P ∈ S, r P : ℚ) : L) = 0 := by
    rw [Rat.cast_sum, Finset.sum_congr rfl (fun P _ => hres P)]
    exact w956764
  have h0 : ∑ P ∈ S, r P = 0 := by exact_mod_cast w168498
  rw [show ∑ P ∈ S, (r P : ℝ) = ((∑ P ∈ S, r P : ℚ) : ℝ) by push_cast; rfl, h0]
  simp

end w439130.w902588.v581810
