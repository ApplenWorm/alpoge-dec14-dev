import P.M14858
import P.M32220
import P.M44677

noncomputable section

namespace w439130.w902588.w526801

open Module Finset IntermediateField
open scoped NNReal Classical

namespace w070627

theorem w513800 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : w553964 y ≤ w553964 x) : x ≤ y := by
  simp only [w553964, neg_le_neg_iff] at h
  exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)).1 h

end w070627

theorem w647448 : w933456 := by
  intro hC hA hK L Ω _ _ _ t hb N b d w110546 w718289 w hw w815067
  have hN : ∀ c ∈ N.1, d c ∈ N.1 :=
    ((hK L Ω t hb N).2 d (Or.inr w110546) fun c => ⟨0, by rw [w718289 c, map_zero]⟩).1
  obtain ⟨w459568, π, -, -, w525868, -, w485110⟩ := (hA.mean L Ω t hb).w683356 N
  have hu : 0 < b.v791575 N := ((hA.mean L Ω t hb).w405995 N b).1
  have w187204 : t ∈ N.1 := N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hs : ∀ (c : L) (x : N.1), ((c • x : N.1) : Ω) = algebraMap L Ω c * x := fun c x => by
    rw [← Algebra.smul_def]; rfl
  let D : Derivation L N.1 N.1 := Derivation.mk' ⟨⟨fun a => ⟨d a, hN a a.2⟩, fun a a' =>
    Subtype.ext (map_add d (a : Ω) a')⟩, fun c a => Subtype.ext (by
      change d ((c • a : N.1) : Ω) = ((c • (⟨d a, hN a a.2⟩ : N.1) : N.1) : Ω)
      rw [hs, hs, d.leibniz, w718289, smul_zero, add_zero, smul_eq_mul])⟩ fun a a' => Subtype.ext (by
      change d ((a : Ω) * a') = (a : Ω) * d a' + (a' : Ω) * d a
      rw [d.leibniz, smul_eq_mul, smul_eq_mul])
  let X : Frame L N.1 := ⟨⟨t, w187204⟩, D, Subtype.ext w110546⟩
  have w675665 : ∀ a : N.1, ((X.D a : N.1) : Ω) = d a := fun a => rfl
  obtain ⟨P, hP⟩ : ∃ P, π b = P := ⟨_, rfl⟩
  let w' : N.1 := ⟨w, hw⟩
  have w472461 : P.v121985 w' = 1 := by
    have h1 := w525868 b w'
    rw [hP] at h1
    rw [show ((w' : N.1) : Ω) = w from rfl, w815067] at h1
    have h2 : ((P.v121985 w' : ℝ) - 1) * b.v791575 N = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hu.ne'
    exact_mod_cast (sub_eq_zero.1 h3)
  obtain ⟨w324329, hKP⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P w472461
  have w492782 : d w ≠ 0 := fun h => w324329 (Subtype.ext (by rw [w675665]; exact h))
  have hpos : ∀ x : Ω, x ≠ 0 → 0 < b.1 x := fun x hx => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  refine ⟨w492782, ?_, ?_⟩
  · have h1 := w525868 b (X.D w')
    have h2 := w485110 X rfl b
    rw [hP] at h1 h2
    rw [w675665] at h1
    rw [h1, v599583, ← h2, hKP]
    push_cast; ring
  · intro c hc hc1
    by_cases hc0 : c = 0
    · rw [hc0, map_zero, map_zero]; exact zero_le
    let c' : N.1 := ⟨c, hc⟩
    have hnc : ∀ c0 : L, w' ≠ algebraMap L N.1 c0 := by
      intro c0 h
      by_cases h0 : c0 = 0
      · rw [h, h0, map_zero, P.v511322] at w472461
        exact absurd w472461 (by norm_num)
      · rw [h, hC.w041664 L N.1 P c0 h0] at w472461
        exact absurd w472461 (by norm_num)
    obtain ⟨w601201, w188873⟩ := hC.w348956 L N.1 w' hnc
    have hX := DFunLike.congr_fun (hC.w302471 L N.1 w601201 X.D w' w188873) c'
    rw [Derivation.smul_apply, smul_eq_mul] at hX
    have w911698 : c' ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    have w112245 : P.v494659 0 c' := by
      have h1 := w525868 b c'
      rw [hP] at h1
      have h2 : w553964 1 ≤ w553964 (b.1 c) := w599189 (hpos c hc0) hc1
      rw [w094607] at h2
      change w553964 (b.1 c) = _ at h1
      rw [h1] at h2
      refine Or.inr ?_
      have : (0 : ℝ) ≤ P.v121985 c' := by
        by_contra h; nlinarith [not_le.1 h]
      exact_mod_cast this
    have hmem : w601201 c' ∈ P.R := by
      have := (hC.w078483 L N.1 P w' (w601201.restrictScalars ℤ) 0 w472461 fun c0 => by
        change w601201 (algebraMap L N.1 c0) = _
        rw [w601201.map_algebraMap, Derivation.zero_apply, map_zero]).1
      refine this.2 ?_ c' ((hC.w130204 L N.1 P c').2 w112245)
      change w601201 w' ∈ P.R
      rw [w188873]; exact P.R.one_mem
    by_cases hz : w601201 c' = 0
    · rw [hz, mul_zero] at hX
      have : d c = 0 := by rw [← w675665 c']; exact congrArg Subtype.val hX
      rw [this, map_zero]; exact zero_le
    have w615558 := (hC.w130204 L N.1 P (w601201 c')).1 hmem
    rw [P.w428718 hz] at w615558
    have w909977 : X.D c' ≠ 0 := by rw [hX]; exact mul_ne_zero w324329 hz
    have hdc : d c ≠ 0 := fun h => w909977 (Subtype.ext (by rw [w675665]; exact h))
    apply w070627.w513800 (hpos _ hdc) (hpos _ w492782)
    have h1 := w525868 b (X.D c')
    have h2 := w525868 b (X.D w')
    rw [hP] at h1 h2
    rw [w675665] at h1 h2
    rw [h1, h2, hX, hC.w633397 L N.1 P _ _ w324329 hz]
    push_cast
    have h3 : (0 : ℝ) ≤ (P.v121985 (w601201 c') : ℝ) := by exact_mod_cast w615558
    nlinarith

end w439130.w902588.w526801
