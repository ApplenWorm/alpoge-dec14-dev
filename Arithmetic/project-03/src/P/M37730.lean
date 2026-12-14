import P.M00430

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

namespace w269442

variable {F : Type} [Field F]

def w767388 (O : ValuationSubring F) (u c : F) : Prop := u ≠ 0 ∧ c ≠ 0 ∧ u * c⁻¹ ∈ O

theorem fail {O : ValuationSubring F} {u c : F} (hu : u ≠ 0) (h : ¬ w767388 O u c) :
    ∃ p : O, p ∈ IsLocalRing.maximalIdeal O ∧ c = u * p := by
  by_cases hc : c = 0
  · exact ⟨0, Ideal.zero_mem _, by simp [hc]⟩
  have hn : u * c⁻¹ ∉ O := fun h' => h ⟨hu, hc, h'⟩
  have hm : (u * c⁻¹)⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr hn)
  obtain ⟨ha, hmax⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hm
  refine ⟨_, hmax, ?_⟩
  show c = u * (u * c⁻¹)⁻¹
  field_simp

theorem v984349 (O : ValuationSubring F) (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n : O)) : F) = OfNat.ofNat n :=
  rfl

theorem w653499 {O : ValuationSubring F} : (1 : O) ∉ IsLocalRing.maximalIdeal O :=
  fun h => (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h)) isUnit_one

theorem v784864 (O : ValuationSubring F) (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) (hη : 2 * y + x ≠ 0) :
    w767388 O x (2 * y + x) ∨ w767388 O y (3 * x ^ 2 + 8 * t * x + t - y) ∨
      w767388 O (2 * y + x) (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) ∨
      w767388 O (3 * x ^ 2 + 8 * t * x + t - y)
        ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨n1, w570428, w074350, w809400⟩ := hno
  have w062055 : (1 : O) ∉ IsLocalRing.maximalIdeal O := w653499
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hη
    have h2 : y ^ 2 = 0 := by linear_combination hc
    have : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
    simp [this]
  obtain ⟨p1, hp1, e1⟩ := fail hx0 n1
  by_cases w538510 : x ∈ O
  · have w598112 : y ∈ O := by
      by_contra w598112
      have hr : y⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr w598112)
      obtain ⟨w831384, hrm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hr
      have hy0 : y ≠ 0 := by rintro rfl; exact w598112 O.zero_mem
      have hyr : y * y⁻¹ = 1 := mul_inv_cancel₀ hy0
      have e : (1 : O) = ⟨y⁻¹, w831384⟩ * (-⟨x, w538510⟩ + (⟨x, w538510⟩ ^ 3 + 4 * t * ⟨x, w538510⟩ ^ 2
          + t * ⟨x, w538510⟩) * ⟨y⁻¹, w831384⟩) := by
        apply Subtype.ext
        push_cast [v984349]
        linear_combination (y⁻¹ ^ 2) * hc - (y * y⁻¹ + 1 + x * y⁻¹) * hyr
      exact w062055 (by rw [e]; exact Ideal.mul_mem_right _ _ hrm)
    have hy0 : y ≠ 0 := by
      rintro rfl
      have h1 : (p1 : F) = 1 := by
        have : x * 1 = x * p1 := by linear_combination e1
        exact (mul_left_cancel₀ hx0 this).symm
      exact w062055 (by rw [show (1 : O) = p1 from Subtype.ext (by simp [h1])]; exact hp1)
    obtain ⟨p2, hp2, e2⟩ := fail hy0 w570428
    have w218222 : 3 * x ^ 2 + 8 * t * x + t - y ≠ 0 := by
      intro h0
      exact w074350 ⟨hη, by rw [h0]; simpa using hη, by rw [h0]; simp [hη]⟩
    obtain ⟨w042049, hp3, w694113⟩ := fail hη w074350
    obtain ⟨w182631, w431311, w033666⟩ := fail w218222 w809400
    have hD : (12 * x + 16 * t + 1 : F) = w042049 - w182631 + w042049 * w182631 := by
      have h0 : (2 * y + x) * (12 * x + 16 * t + 1 - w042049 + w182631 - w042049 * w182631) = 0 := by
        linear_combination (1 + (w182631 : F)) * w694113 + 2 * w033666
      have := (mul_eq_zero.mp h0).resolve_left hη
      linear_combination this
    set m := IsLocalRing.maximalIdeal O with hm
    have w866059 : (12 * (⟨x, w538510⟩ : O) + 16 * t + 1) ∈ m := by
      have : (12 * (⟨x, w538510⟩ : O) + 16 * t + 1) = w042049 - w182631 + w042049 * w182631 :=
        Subtype.ext (by push_cast [v984349]; exact hD)
      rw [this]
      exact m.add_mem (m.sub_mem hp3 w431311) (m.mul_mem_left _ w431311)
    have hgm : (6 * (⟨x, w538510⟩ : O) ^ 2 + 16 * t * ⟨x, w538510⟩ + ⟨x, w538510⟩ + 2 * t) ∈ m := by
      have : (6 * (⟨x, w538510⟩ : O) ^ 2 + 16 * t * ⟨x, w538510⟩ + ⟨x, w538510⟩ + 2 * t)
          = 2 * ((⟨y, w598112⟩ : O) * p2) + ⟨x, w538510⟩ * p1 :=
        Subtype.ext (by push_cast [v984349]; linear_combination 2 * e2 + e1)
      rw [this]
      exact m.add_mem (m.mul_mem_left _ (m.mul_mem_left _ hp2)) (m.mul_mem_left _ hp1)
    have w728137 : (⟨x, w538510⟩ : O) * (4 * ⟨x, w538510⟩ + 1) * (⟨x, w538510⟩ + 4 * t) ∈ m := by
      have : (⟨x, w538510⟩ : O) * (4 * ⟨x, w538510⟩ + 1) * (⟨x, w538510⟩ + 4 * t)
          = ((⟨x, w538510⟩ : O) * p1) * ((⟨x, w538510⟩ : O) * p1) :=
        Subtype.ext (by
          push_cast [v984349]
          linear_combination -4 * hc + (2 * y + x + x * p1) * e1)
      rw [this]
      exact m.mul_mem_right _ (m.mul_mem_left _ hp1)
    have hpr : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal O).isPrime
    generalize (⟨x, w538510⟩ : O) = X at w866059 hgm w728137
    generalize ((t : ℕ) : O) = T at w866059 hgm w728137
    rcases hpr.mem_or_mem w728137 with h | h
    · rcases hpr.mem_or_mem h with h | h
      · apply w062055
        rw [show (1 : O) = (12 * X + 16 * T + 1) - 8 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            + X * (48 * X + 128 * T - 4) by ring]
        exact m.add_mem (m.sub_mem w866059 (m.mul_mem_left _ hgm)) (m.mul_mem_right _ h)
      · apply w062055
        rw [show (1 : O) = (4 * X + 1) + 2 * X * (16 * (6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (4 * X + 1) * (6 * (4 * X + 1) + 64 * T - 8) + 2 * (12 * X + 16 * T + 1)
            - 6 * (4 * X + 1)) by ring]
        exact m.add_mem h (m.mul_mem_left _ (m.sub_mem (m.add_mem (m.sub_mem
          (m.mul_mem_left _ hgm) (m.mul_mem_right _ h)) (m.mul_mem_left _ w866059))
          (m.mul_mem_left _ h)))
    · apply w062055
      rw [show (1 : O) = ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          * ((12 * X + 16 * T + 1) - 12 * (X + 4 * T))
          - 32 * ((6 * X ^ 2 + 16 * T * X + X + 2 * T)
            - (X + 4 * T) * (6 * (X + 4 * T) - 32 * T + 1)) by ring]
      exact m.sub_mem (m.mul_mem_right _ (m.sub_mem w866059 (m.mul_mem_left _ h)))
        (m.mul_mem_left _ (m.sub_mem hgm (m.mul_mem_right _ h)))
  · have hs : x⁻¹ ∈ O.nonunits := O.inv_mem_nonunits_iff.mpr (Or.inr w538510)
    obtain ⟨w290170, w387345⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hs
    have hxs : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    have hy0 : y ≠ 0 := by
      rintro rfl
      have hc0 : (0 : F) = x ^ 3 + 4 * t * x ^ 2 + t * x := by linear_combination hc
      have e : (1 : O) = ⟨x⁻¹, w290170⟩ * (-4 * t - t * ⟨x⁻¹, w290170⟩) := by
        apply Subtype.ext
        push_cast [v984349]
        linear_combination (-(x⁻¹) ^ 3) * hc0 + (-4 * x⁻¹ ^ 2 * t * x - x⁻¹ ^ 2 * t
          - x⁻¹ ^ 2 * x ^ 2 - 4 * x⁻¹ * t - x⁻¹ * x - 1) * hxs
      exact w062055 (by rw [e]; exact Ideal.mul_mem_right _ _ w387345)
    obtain ⟨q, hq, e2⟩ := fail hy0 w570428
    have h1 : x ^ 2 * ((p1 : F) ^ 2 - 1) = 4 * x ^ 3 + 16 * t * x ^ 2 + 4 * t * x := by
      linear_combination (-(2 * y + x + x * p1)) * e1 + 4 * hc
    have h2 : 4 * x = (p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹ := by
      linear_combination (-(x⁻¹) ^ 2) * h1 + ((p1 : F) ^ 2 * x⁻¹ * x + p1 ^ 2
        - 16 * x⁻¹ * t * x - 4 * x⁻¹ * t - 4 * x⁻¹ * x ^ 2 - x⁻¹ * x - 16 * t - 4 * x - 1) * hxs
    have h3 : 6 * x + 16 * t + 2 * t * x⁻¹ = ((p1 : F) - 1) * (1 + q) := by
      linear_combination 2 * x⁻¹ * e2 + x⁻¹ * (1 + (q : F)) * e1
        + ((p1 : F) * q + p1 - q - 16 * t - 6 * x - 1) * hxs
    have h4 : (1 : F) = x⁻¹ * (-8 * t - 4 * t * ((p1 : F) ^ 2 - 1 - 16 * t - 4 * t * x⁻¹))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      linear_combination (3 - 4 * t * x⁻¹) * h2 - 2 * h3 + 16 * t * hxs
    have e : (1 : O) = ⟨x⁻¹, w290170⟩ * (-8 * t - 4 * t * (p1 ^ 2 - 1 - 16 * t - 4 * t * ⟨x⁻¹, w290170⟩))
        + p1 * (3 * p1 - 2 - 2 * q) + q * 2 := by
      apply Subtype.ext
      push_cast [v984349]
      linear_combination h4
    set m := IsLocalRing.maximalIdeal O
    exact w062055 (by
      rw [e]
      exact m.add_mem (m.add_mem (m.mul_mem_right _ w387345) (m.mul_mem_right _ hp1))
        (m.mul_mem_right _ hq))

theorem w953268 (K : Type) [Field K] [Algebra K F] (t : ℕ) (x y : F)
    (hc : y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x) :
    (2 * y + x) • D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • D K F x := by
  have h := congrArg (D K F) hc
  have h4 : D K F (4 : F) = 0 := by simpa using (D K F).map_natCast 4
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_natCast, h4,
    smul_zero, add_zero] at h
  linear_combination (norm := module) h

theorem w194976 (K : Type) [Field K] [Algebra K F] (O : ValuationSubring F) (u c : F)
    (ω : KaehlerDifferential K F) (hg : w767388 O u c) (hd : D K F u = c • ω) :
    ∃ a ∈ O, ∃ v : Fˣ, ω = a • (v : F)⁻¹ • D K F v := by
  obtain ⟨hu, hc, hO⟩ := hg
  refine ⟨u * c⁻¹, hO, Units.mk0 u hu, ?_⟩
  rw [Units.val_mk0, hd, smul_smul, smul_smul]
  rw [show u * c⁻¹ * u⁻¹ * c = 1 by field_simp, one_smul]

end w269442

theorem w269442 : w768071 := by
  intro K F _ _ _ O t x y hc
  unfold w721538 at hc
  by_cases hη : 2 * y + x = 0
  · exact ⟨0, O.zero_mem, 1, by simp [hη]⟩
  have h2 : D K F (2 : F) = 0 := by simpa using (D K F).map_natCast 2
  have h3 : D K F (3 : F) = 0 := by simpa using (D K F).map_natCast 3
  have w376869 : D K F (8 : F) = 0 := by simpa using (D K F).map_natCast 8
  set ω := (2 * y + x)⁻¹ • D K F x with hω
  have hdx : D K F x = (2 * y + x) • ω := by
    rw [hω, smul_smul, mul_inv_cancel₀ hη, one_smul]
  have hdy : D K F y = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
    have hr := w439130.w611278.w732448.w269442.w953268 K t x y hc
    calc D K F y = (2 * y + x)⁻¹ • ((2 * y + x) • D K F y) := by
          rw [smul_smul, inv_mul_cancel₀ hη, one_smul]
      _ = (3 * x ^ 2 + 8 * t * x + t - y) • ω := by
          rw [hr, hω, smul_smul, smul_smul, mul_comm]
  have w916435 : D K F (2 * y + x) = (2 * (3 * x ^ 2 + 8 * t * x + t - y) + (2 * y + x)) • ω := by
    simp only [map_add, Derivation.leibniz, h2, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  have w670132 : D K F (3 * x ^ 2 + 8 * t * x + t - y)
      = ((6 * x + 8 * t) * (2 * y + x) - (3 * x ^ 2 + 8 * t * x + t - y)) • ω := by
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
      Derivation.map_natCast, h3, w376869, smul_zero, add_zero]
    rw [hdy, hdx]
    module
  rcases w439130.w611278.w732448.w269442.v784864 O t x y hc hη with h | h | h | h
  · exact w439130.w611278.w732448.w269442.w194976 K O _ _ ω h hdx
  · exact w439130.w611278.w732448.w269442.w194976 K O _ _ ω h hdy
  · exact w439130.w611278.w732448.w269442.w194976 K O _ _ ω h w916435
  · exact w439130.w611278.w732448.w269442.w194976 K O _ _ ω h w670132

end w439130.w611278.w732448
