import P.M26430
import P.M44677

noncomputable section

namespace w439130.w902588

open IntermediateField
open scoped NNReal

namespace w598455

theorem w038834 {ι : Type} (S : Finset ι) (o₁ o₂ : ι → ℤ)
    (h : ∀ i ∈ S, o₁ i ≠ 0 ∨ o₂ i ≠ 0) : ∃ n : ℕ, ∀ i ∈ S, o₁ i + n * o₂ i ≠ 0 := by
  refine ⟨1 + ∑ j ∈ S, (o₁ j).natAbs, fun i hi he => ?_⟩
  have hle : (o₁ i).natAbs ≤ ∑ j ∈ S, (o₁ j).natAbs :=
    Finset.single_le_sum (f := fun j => (o₁ j).natAbs) (fun j _ => Nat.zero_le _) hi
  by_cases h2 : o₂ i = 0
  · rw [h2, mul_zero, add_zero] at he
    exact (h i hi).elim (· he) (· h2)
  · have h1 : o₁ i = -((1 + ∑ j ∈ S, (o₁ j).natAbs : ℕ) * o₂ i) := eq_neg_of_add_eq_zero_left he
    have habs : (o₁ i).natAbs = (1 + ∑ j ∈ S, (o₁ j).natAbs) * (o₂ i).natAbs := by
      rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hpos : 1 ≤ (o₂ i).natAbs := Int.natAbs_pos.mpr h2
    have hm := Nat.mul_le_mul_left (1 + ∑ j ∈ S, (o₁ j).natAbs) hpos
    rw [mul_one] at hm
    omega

theorem w672847 {x : ℝ≥0} (hx : x ≠ 0) (h : w553964 x = 0) : x = 1 := by
  have hl : Real.log x = 0 := by simpa [w553964] using h
  rcases Real.log_eq_zero.mp hl with h0 | h1 | hm
  · exact absurd (by exact_mod_cast h0) hx
  · exact_mod_cast h1
  · have := x.coe_nonneg
    linarith

end w598455

theorem w728971 : w667670 := by
  intro c hL hR hU L Ω _ _ _ t hb p q ⟨a₁, ha₁, hp⟩ ⟨a₂, ha₂, hq⟩
  classical
  obtain ⟨N, -, hs, -⟩ := hL L Ω t hb v752461.v906890 {a₁, a₂}
  obtain ⟨w539097, π, -, -, w472461⟩ := hR L Ω t hb N
  let x₁ : N.1 := ⟨a₁, hs a₁ (by simp)⟩
  let x₂ : N.1 := ⟨a₂, hs a₂ (by simp)⟩
  have hx₁ : x₁ ≠ 0 := fun h => ha₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => ha₂ (congrArg Subtype.val h)
  have w512847 := (c.w907986 L N.1 x₁ hx₁).union (c.w907986 L N.1 x₂ hx₂)
  obtain ⟨n, hn⟩ := w598455.w038834 w512847.toFinset (fun P => P.v121985 x₁) (fun P => P.v121985 x₂)
    fun P hP => by simpa using hP
  refine ⟨a₁ * a₂ ^ n, mul_ne_zero ha₁ (pow_ne_zero _ ha₂), fun b hb1 => ?_⟩
  have hu : 0 < b.v791575 N := (hU L Ω t hb N b).1
  have e₁ : w553964 (b.1 a₁) = (π b).v121985 x₁ * b.v791575 N := w472461 b x₁
  have e₂ : w553964 (b.1 a₂) = (π b).v121985 x₂ * b.v791575 N := w472461 b x₂
  have v₁ : b.1 a₁ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₁
  have v₂ : b.1 a₂ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₂
  have e : w553964 (b.1 (a₁ * a₂ ^ n)) = w553964 (b.1 a₁) + n * w553964 (b.1 a₂) := by
    rw [map_mul, map_pow, w309752 v₁ (pow_ne_zero _ v₂), w814998]
  rw [hb1, w094607, e₁, e₂] at e
  have hr : (((π b).v121985 x₁ + n * (π b).v121985 x₂ : ℤ) : ℝ) * b.v791575 N = 0 := by
    push_cast
    linear_combination -e
  have hsum : (π b).v121985 x₁ + n * (π b).v121985 x₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu.ne'
  have hP : π b ∉ w512847.toFinset := fun hP => hn _ hP hsum
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have l₁ : w553964 (b.1 a₁) = 0 := by rw [e₁, hP.1]; simp
  have l₂ : w553964 (b.1 a₂) = 0 := by rw [e₂, hP.2]; simp
  exact ⟨hp b (w598455.w672847 v₁ l₁), hq b (w598455.w672847 v₂ l₂)⟩

end w439130.w902588
