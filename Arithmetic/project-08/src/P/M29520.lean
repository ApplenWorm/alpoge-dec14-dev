module
public import P.M94103
public import P.M00015
public import P.M44597
public import P.M99402

@[expose] public section

namespace w387988
namespace w380342

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def v633096 {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem w573833 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem w826259 {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    v633096 (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * v633096 x y * M.det := by
  simp [v633096, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem v768555 {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem w724615 (p : ℕ) (hp : p.Prime) (w739633 : 20 ≤ p) :
    ∃ n s k, w629690 p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold w629690
  have w376869 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have w977972 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases w977972 with w977972 | w977972
  · rcases w376869 with w376869 | w376869 | w376869 | w376869
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases w376869 with w376869 | w376869 | w376869 | w376869
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (w310518 : WeierstrassCurve K)

private theorem w245802 (h : w689465 v w310518) : w824528 v w310518 0 = 1 := by
  have : √(v w310518.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [w824528, this]

private theorem w980556 (h : w689465 v w310518) (P : w310518.toAffine.Point) :
    √(v w310518.b₈) ≤ w824528 v w310518 P ∧ w824528 v w310518 P ≤ 1 ∧ 0 < w824528 v w310518 P := by
  have w376869 : 0 < v w310518.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v w310518.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr w376869).trans_le (le_max_right _ _)

variable (hL : w419614) (w573381 : IsNonarchimedean v) (h : w689465 v w310518)
include hL w573381 h

private theorem w780086 (P Q : w310518.toAffine.Point) (hQ : w824528 v w310518 Q = 1) :
    w824528 v w310518 (P + Q) = w824528 v w310518 P := by
  obtain ⟨hs, hs1, hs0⟩ := w980556 v w310518 h P
  have w451795 := hL K v w310518 w573381 h P Q _ 1 rfl hQ.symm
  have w376869 : v w310518.b₈ / (w824528 v w310518 P * 1) ≤ w824528 v w310518 P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left w376869, mul_one] at w451795
  have hm : w824528 v w310518 (P + Q) ∈
      ({w824528 v w310518 (P + Q), w824528 v w310518 (P - Q)} : Multiset ℝ) := by simp
  rw [w451795] at hm
  simpa using hm

private theorem w479047 (Q : w310518.toAffine.Point) :
    w824528 v w310518 (-Q) = w824528 v w310518 Q := by
  obtain ⟨hs, hs1, hs0⟩ := w980556 v w310518 h Q
  have w451795 := hL K v w310518 w573381 h 0 Q 1 _ (w245802 v w310518 h).symm rfl
  have w376869 : v w310518.b₈ / (1 * w824528 v w310518 Q) ≤ 1 * w824528 v w310518 Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left w376869, one_mul] at w451795
  have hm : w824528 v w310518 (0 - Q) ∈
      ({w824528 v w310518 (0 + Q), w824528 v w310518 (0 - Q)} : Multiset ℝ) := by simp
  rw [w451795] at hm
  simpa using hm

private theorem w129521 (P Q : w310518.toAffine.Point)
    (hPQ : w824528 v w310518 P = w824528 v w310518 Q) :
    w824528 v w310518 (P + Q) = 1 ∨ w824528 v w310518 (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := w980556 v w310518 h P
  have w451795 := hL K v w310518 w573381 h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at w451795
  have hm : (1 : ℝ) ∈ ({1, max (w824528 v w310518 P * w824528 v w310518 P)
      (v w310518.b₈ / (w824528 v w310518 P * w824528 v w310518 P))} : Multiset ℝ) := by simp
  rw [← w451795] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem w104921 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    (w465311 W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : w316265 W) = 0 from rfl, map_zero]
    simp
  | some h => simp [w465311, WeierstrassCurve.Affine.Point.map_some]


private theorem w840684 {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hf : ∀ a, ∃ c : ZMod p, f a = c • a) : ∃ c : ZMod p, ∀ a, f a = c • a := by
  obtain ⟨c₀, h₀⟩ := hf ![1, 0]
  obtain ⟨c₁, h₁⟩ := hf ![0, 1]
  obtain ⟨c₂, h₂⟩ := hf (![1, 0] + ![0, 1])
  rw [map_add, h₀, h₁] at h₂
  have e₀ := congrFun h₂ 0
  have e₁ := congrFun h₂ 1
  simp at e₀ e₁
  refine ⟨c₀, fun a => ?_⟩
  have ha : a = a 0 • (![1, 0] : Fin 2 → ZMod p) + a 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [ha, map_add, w573833, w573833, h₀, h₁, e₀, e₁]
  funext i; fin_cases i <;> simp <;> ring

private theorem w830708 {p : ℕ} (c : ZMod p) (x y : Fin 2 → ZMod p) :
    v633096 (c • x) (c • y) = c * c * v633096 x y := by
  simp [v633096]; ring

open w398493 w514659 w179091 in
theorem w840128 : w380342 := by
  intro hL w170526 w703352 w900837 w241762 w577424 hMod F _ _ W p K hΔ hp w796932 hK w937357 w903114
  obtain ⟨w, hw, w192477⟩ := w937357
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have w365514 : 0 < w698702 w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold w698702; omega
  have hj : w698702 w (w420111 W) < 0 := by
    have h1 : w.valuation F (w420111 W) ≠ 0 := fun h => by rw [h] at w192477; exact absurd w192477 (by simp)
    have h2 := w192477
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold w698702; omega
  have w041014 : 0 < finrank F K := Module.finrank_pos
  have w418463 : 0 < finrank ℚ F := Module.finrank_pos
  have he := w868225 w p hp
  by_contra hcon
  push Not at hcon
  have w533221 : (12 : ℤ) * finrank F K * finrank ℚ F < p := by exact_mod_cast hcon
  obtain ⟨v, w573381, w498977, w092302⟩ := w623564 w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with w902749
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [w902749]; exact_mod_cast this
  have hj0 : w420111 W ≠ 0 := by
    intro h; rw [h] at hj; simp [w698702] at hj
  have w361038 : v (algebraMap F _ (w420111 W)) = N ^ (-w698702 w (w420111 W)) := w498977 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-w698702 w (p : F)) := by
    rw [← w498977 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have w249587 : 1 < v (algebraMap F _ (w420111 W)) := by rw [w361038]; exact one_lt_zpow₀ hN1 (by omega)
  obtain ⟨w492572, w780697, r, w647932, hu2, w925635, w827809, e, w681963⟩ := w144128 w170526 v w573381 W hΔ w249587
  have hoff : ∃ T : w316265 w492572, p • T = 0 ∧
      w824528 v (w492572.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra w264725
    push Not at w264725
    have h := w767368 w703352 v w573381 w492572 w647932 w925635 p (by omega) w264725
    have w684780 : v (algebraMap F (AlgebraicClosure F) w492572.Δ) = N ^ (w698702 w (w420111 W)) := by
      rw [eq_inv_of_mul_eq_one_left w827809, w361038, _root_.zpow_neg, inv_inv]
    rw [hvp, w684780, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have h3 : ((p : ℤ) ^ 2 - 1) * (-w698702 w (w420111 W)) ≤ 12 * w698702 w (p : F) := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : ((p : ℤ) ^ 2 - 1) ≤ ((p : ℤ) ^ 2 - 1) * (-w698702 w (w420111 W)) := by
      have : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith
    have w911673 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast w041014
    nlinarith
  obtain ⟨w744651, w129685, w404670⟩ := hoff
  set w310518 := w492572.baseChange (AlgebraicClosure F) with w939007
  have hx : ∀ X : w316265 W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ w780697 := by
    intro X hX
    have h := w681963 (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) w780697 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, w824528 v w310518 (e.symm (w465311 W σ P)) = w824528 v w310518 (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have w775050 : w465311 W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [w465311, WeierstrassCurve.Affine.Point.map_some] at h
    have w689345 : (e.symm (w465311 W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ w775050, hx _ hP, w104921, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold w824528
    rw [w689345, hσ]
  obtain ⟨n, s, k, w139591⟩ := w724615 p hp w796932
  obtain ⟨κ, hκ⟩ := w241762 n w139591.1
  obtain ⟨ρ, hρ⟩ := w577424 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, w245098, -⟩ := hMod _ _ hc
  obtain ⟨eg, w085608, ζ, hbg, -, hζ, hact⟩ := w900837 F W p n s k κ ρ ι τ μ hΔ (by omega) w139591 hκ hρ w245098
  have w637320 : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  let S : AddSubgroup (Fin 2 → ZMod p) :=
    { carrier := {a | w824528 v w310518 (e.symm (eg a)) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [w780086 v w310518 hL w573381 w925635 _ _ hb, ha]
      zero_mem' := by simp [w245802 v w310518 w925635]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        rw [w479047 v w310518 hL w573381 w925635, ha] }
  have w903681 : ∀ a, a ∈ S ↔ w824528 v w310518 (e.symm (eg a)) = 1 := fun a => Iff.rfl
  obtain ⟨a₀, ha₀⟩ := hbg.2 (e w744651) (by rw [← map_nsmul, w129685, map_zero])
  have w723626 : a₀ ∉ S := by
    rw [w903681, ha₀, e.symm_apply_apply]
    exact w404670
  have w387345 : ∀ (c : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → c • a ∈ S := by
    intro c a ha
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha m
  have hfix : ∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ := by
    intro σ w807033 hσ
    obtain ⟨t, g, w445839, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := v768555 eg hbg.1 hbg.2 eg (w465311 W σ)
    have w706694 : ∀ a, ∃ c : ZMod p, f a = c • a := by
      intro a
      have hpa : p • eg a = 0 := by
        rw [← map_nsmul]
        have : p • a = 0 := by funext i; simp
        rw [this, map_zero]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (w903114 σ w807033 (eg a) hpa)
      refine ⟨(m : ZMod p), hbg.1 ?_⟩
      rw [hf, ← hm, Int.cast_smul_eq_zsmul, map_zsmul]
    obtain ⟨c, hc⟩ := w840684 f w706694
    have w527694 : (c - 1) • a₀ ∈ S ∨ (c + 1) • a₀ ∈ S := by
      have heq : w824528 v w310518 (e.symm (eg (f a₀))) =
          w824528 v w310518 (e.symm (eg a₀)) := by
        rw [hf, hinv σ hσ]
      rcases w129521 v w310518 hL w573381 w925635 _ _ heq with h1 | h1
      · right
        rw [w903681, add_smul, one_smul, ← hc, map_add, map_add]
        exact h1
      · left
        rw [w903681, sub_smul, one_smul, ← hc, map_sub, map_sub]
        exact h1
    have hc1 : c = 1 ∨ c = -1 := by
      rcases w527694 with h | h
      · left
        by_contra h1
        apply w723626
        have := w387345 (c - 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul] at this
      · right
        by_contra h1
        apply w723626
        have h2 : c + 1 ≠ 0 := fun h3 => h1 (eq_neg_of_add_eq_zero_left h3)
        have := w387345 (c + 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hfg : ∀ a, f a = ![a 0, t * a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      rw [hf, hg]
    have ht : c * c = t := by
      have h1 := w826259 t ![1, 0] ![0, 1] g.1
      rw [← hfg, ← hfg, hc, hc, w830708, Matrix.SpecialLinearGroup.det_coe] at h1
      simpa [v633096] using h1
    have w038255 : t = 1 := by
      rw [← ht]; rcases hc1 with h | h <;> simp [h]
    rw [w445839, w038255, ZMod.val_one, pow_one]
  have h1 := w092302 K hK ζ w637320 hζ1 hfix
  have w911673 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast w041014
  have h7 : (1 : ℤ) ≤ finrank ℚ F := by exact_mod_cast w418463
  nlinarith

end w380342
end w387988
