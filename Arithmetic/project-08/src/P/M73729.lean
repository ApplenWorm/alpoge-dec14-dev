module
public import P.M49856

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace w660059

private lemma w059043 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h12 : w.valuation L 12 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have := w.valuation_le_one (K := L) (2 : 𝓞 L)
    convert this using 2; rfl
  have h3 : w.valuation L 3 ≤ 1 := by
    have := w.valuation_le_one (K := L) (3 : 𝓞 L)
    convert this using 2; rfl
  have w683721 : w.valuation L 2 * (w.valuation L 2 * w.valuation L 3) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num; exact h12
  have h23 : w.valuation L 2 * w.valuation L 3 ≤ 1 := mul_le_one' h2 h3
  have hb : w.valuation L 2 * w.valuation L 3 = 1 := by
    refine le_antisymm h23 ?_
    have := mul_le_of_le_one_left' (a := w.valuation L 2 * w.valuation L 3) h2
    rwa [w683721] at this
  have ha : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    have := mul_le_of_le_one_right' (a := w.valuation L 2) h3
    rwa [hb] at this
  refine ⟨ha, ?_⟩
  rw [ha, one_mul] at hb
  exact hb

private lemma w428505 {L L' : Type} [Field L] [Field L'] [Algebra L L']
    (w234013 : WeierstrassCurve L) (P : w234013.toAffine.Point) :
    (Affine.Point.map (W' := w234013) (Algebra.ofId L L')
      (P : (w234013.baseChange L).toAffine.Point)).xRep 0 =
      algebraMap L L' (P.xRep 0) := by
  cases P with
  | zero =>
    change ((0 : (w234013.baseChange L').toAffine.Point)).xRep 0 = algebraMap L L' 1
    rw [Affine.Point.xRep_zero, map_one]; rfl
  | some h => rfl

private lemma w229706 {K : Type} [Field K] {W : WeierstrassCurve K}
    {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P.xRep = Q.xRep := by
  cases P with
  | zero => exact absurd rfl hP
  | some hP' =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some hQ' =>
      simp only [Affine.Point.xRep_some] at h ⊢
      simpa using h

lemma w337148 {L : Type} [Field L] [NumberField L] (w234013 : WeierstrassCurve L)
    (w : HeightOneSpectrum (𝓞 L)) (T : w234013.toAffine.Point) (l : ℕ) (j₀ : ℤ) (θ ρ : L)
    (w869464 : (j₀ = 1728 ∧ ρ = -1 ∧ w.valuation L w234013.c₄ ^ 3 = w.valuation L w234013.Δ) ∨
      (j₀ = 0 ∧ ρ = θ ∧ w.valuation L w234013.c₆ ^ 2 = w.valuation L w234013.Δ))
    (h12 : w.valuation L 12 = 1) (w404670 : T ≠ 0) (w857782 : T.xRep 0 ≠ 1)
    (w180663 : l • T ≠ 0)
    (w512847 : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * w234013.b₂) ^ 6 <
      w.valuation L w234013.Δ) :
    ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (w' : HeightOneSpectrum (𝓞 L'))
      (e : ℕ) (t₀ : L') (C : VariableChange L')
      (ε : (C • w234013.baseChange L').toAffine.Point ≃+ (w234013.baseChange L').toAffine.Point)
      (T' : (C • w234013.baseChange L').toAffine.Point), 0 < e →
      (∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) →
      C • w234013.baseChange L' = w362772 j₀ t₀ →
      (∀ P, P ≠ 0 → (ε P).xRep 0 = (C.u : L') ^ 2 * P.xRep 0 + C.r) →
      (ε T').xRep 0 = algebraMap L L' (T.xRep 0) →
        w'.valuation L' ((l • T').xRep 0 - w551388 j₀ (algebraMap L L' θ) (T'.xRep 0)) < 1 := by
  intro L' _ _ _ w' e t₀ C ε T' he w573381 hC hε hT'
  have hf : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  obtain ⟨h2, h3⟩ := w059043 w h12
  have hu : (C.u : L') ≠ 0 := C.u.ne_zero
  have hb2 : (C • w234013.baseChange L').b₂ = 0 := by
    rw [hC]; unfold w362772; split_ifs <;> simp [WeierstrassCurve.b₂]
  rw [variableChange_b₂] at hb2
  have hb2' : (w234013.baseChange L').b₂ = algebraMap L L' w234013.b₂ := by
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
  have hr : 12 * C.r = - algebraMap L L' w234013.b₂ := by
    have hu' : ((C.u⁻¹ : L'ˣ) : L') ^ 2 ≠ 0 := pow_ne_zero _ (C.u⁻¹).ne_zero
    have := (mul_eq_zero.mp hb2).resolve_left hu'
    rw [hb2'] at this
    linear_combination this
  have w388132 : T' ≠ 0 := by
    rintro rfl
    apply w857782
    apply hf
    rw [← hT', map_zero, Affine.Point.xRep_zero, map_one]
    rfl
  set w177507 : (w234013.baseChange L').toAffine.Point :=
    Affine.Point.map (W' := w234013) (Algebra.ofId L L') (T : (w234013.baseChange L).toAffine.Point) with w762939
  have w639494 : ∀ P : (w234013.baseChange L).toAffine.Point,
      Affine.Point.map (W' := w234013) (Algebra.ofId L L') P = 0 → P = 0 := by
    intro P hP
    apply Affine.Point.map_injective (W' := w234013) (Algebra.ofId L L')
    rw [hP, Affine.Point.map_zero]
  have w464270 : w177507 ≠ 0 := fun h => w404670 (w639494 _ h)
  have w598737 : ε T' ≠ 0 := by
    intro h; apply w388132; exact ε.injective (h.trans (map_zero ε).symm)
  have hxr : (ε T').xRep = w177507.xRep := by
    apply w229706 w598737 w464270
    rw [hT', w762939, w428505]
  have w527694 := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
  have w448060 : l • w177507 = Affine.Point.map (W' := w234013) (Algebra.ofId L L')
      ((l • T : w234013.toAffine.Point) : (w234013.baseChange L).toAffine.Point) := by
    rw [w762939]
    exact (map_nsmul (Affine.Point.map (W' := w234013) (Algebra.ofId L L')) l
      (T : (w234013.baseChange L).toAffine.Point)).symm
  have w007199 : ε (l • T') = l • w177507 ∨ ε (l • T') = -(l • w177507) := by
    rw [map_nsmul]
    rcases w527694 with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h, smul_neg])
  have w512455 : l • w177507 ≠ 0 := by
    rw [w448060]; intro h; exact w180663 (w639494 _ h)
  have w894598 : l • T' ≠ 0 := by
    intro h
    rw [h, map_zero] at w007199
    rcases w007199 with h' | h'
    · exact w512455 h'.symm
    · exact w512455 (neg_eq_zero.mp h'.symm)
  have hxl : (ε (l • T')).xRep 0 = algebraMap L L' ((l • T).xRep 0) := by
    have : (ε (l • T')).xRep = (l • w177507).xRep := by
      rcases w007199 with h | h
      · rw [h]
      · rw [h, Affine.Point.xRep_neg]
    rw [this, w448060, w428505]
  have e1 := hε _ w894598
  have e2 := hε _ w388132
  rw [hxl] at e1
  rw [hT'] at e2
  have hv' : ∀ x : L, w.valuation L x = 1 → w'.valuation L' (algebraMap L L' x) = 1 := by
    intro x hx; rw [w573381, hx, one_pow]
  have w911673 : w.valuation L 6 = 1 := by
    have : (6 : L) = 2 * 3 := by norm_num
    rw [this, map_mul, h2, h3, one_mul]
  have w626395 : w'.valuation L' 6 = 1 := by
    have := hv' 6 w911673; rwa [map_ofNat] at this
  have w538026 : w'.valuation L' 12 = 1 := by
    have := hv' 12 h12; rwa [map_ofNat] at this
  have w219420 : w'.valuation L' (C.u : L') ^ 12 = w.valuation L w234013.Δ ^ e := by
    rcases w869464 with ⟨rfl, -, hc⟩ | ⟨rfl, -, hc⟩
    · have w148024 : (C • w234013.baseChange L').c₄ = 1296 := by
        rw [hC]; unfold w362772; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄]; norm_num
      rw [variableChange_c₄] at w148024
      have w052456 : (w234013.baseChange L').c₄ = algebraMap L L' w234013.c₄ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [w052456] at w148024
      have key : algebraMap L L' w234013.c₄ = 6 ^ 4 * (C.u : L') ^ 4 := by
        have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
        linear_combination (C.u : L') ^ 4 * w148024 - algebraMap L L' w234013.c₄ *
          (((C.u⁻¹ : L'ˣ) : L') ^ 3 * (C.u : L') ^ 3 + ((C.u⁻¹ : L'ˣ) : L') ^ 2 * (C.u : L') ^ 2 +
            ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') + 1) * hinv
      have := congrArg (w'.valuation L') key
      rw [w573381, map_mul, map_pow, map_pow, w626395, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 3 e, pow_mul, this, ← pow_mul]
    · have w833170 : (C • w234013.baseChange L').c₆ = 46656 := by
        rw [hC]; unfold w362772; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂,
          WeierstrassCurve.b₄, WeierstrassCurve.b₆]; norm_num
      rw [variableChange_c₆] at w833170
      have w427025 : (w234013.baseChange L').c₆ = algebraMap L L' w234013.c₆ := by
        simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      rw [w427025] at w833170
      have hinv : ((C.u⁻¹ : L'ˣ) : L') * (C.u : L') = 1 := by simp
      have key : algebraMap L L' w234013.c₆ = 6 ^ 6 * (C.u : L') ^ 6 := by
        have w458281 : (((C.u⁻¹ : L'ˣ) : L') * (C.u : L')) ^ 6 = 1 := by rw [hinv, one_pow]
        linear_combination (C.u : L') ^ 6 * w833170 - algebraMap L L' w234013.c₆ * w458281
      have := congrArg (w'.valuation L') key
      rw [w573381, map_mul, map_pow, map_pow, w626395, one_pow, one_mul] at this
      rw [← hc, ← pow_mul, mul_comm 2 e, pow_mul, this, ← pow_mul]
  have w836948 : w551388 j₀ (algebraMap L L' θ) (T'.xRep 0) = algebraMap L L' ρ * T'.xRep 0 := by
    rcases w869464 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [w551388]
  rw [w836948]
  set q := (l • T').xRep 0 - algebraMap L L' ρ * T'.xRep 0 with w603913
  have hq : q * (12 * (C.u : L') ^ 2) = algebraMap L L'
      (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * w234013.b₂) := by
    simp only [w603913, map_add, map_mul, map_sub, map_ofNat, map_one]
    linear_combination (-12) * e1 + 12 * algebraMap L L' ρ * e2 - (1 - algebraMap L L' ρ) * hr
  have w008990 := congrArg (w'.valuation L') hq
  rw [w573381, map_mul, map_mul, map_pow, w538026, one_mul] at w008990
  have hlt : w.valuation L (12 * ((l • T).xRep 0 - ρ * T.xRep 0) + (1 - ρ) * w234013.b₂) ^ e <
      w'.valuation L' (C.u : L') ^ 2 := by
    apply lt_of_pow_lt_pow_left' 6
    rw [← pow_mul, mul_comm e 6, pow_mul, ← pow_mul _ 2 6, w219420]
    exact pow_lt_pow_left₀ w512847 zero_le he.ne'
  by_contra hcon
  have h1 : 1 ≤ w'.valuation L' q := not_lt.mp hcon
  have := le_mul_of_one_le_left' (a := w'.valuation L' (C.u : L') ^ 2) h1
  rw [w008990] at this
  exact absurd hlt (not_lt.mpr this)


end w660059

end w387988
