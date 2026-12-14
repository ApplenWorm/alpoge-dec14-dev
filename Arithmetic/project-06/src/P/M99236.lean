import P.M67198
import P.M50779
import P.M51352
import P.M47759
import P.M49428

open scoped ENNReal
namespace w439130.w906888
open w357961 NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]

private theorem w565399 (b : Basis n R S) (c : S) :
    v110816 b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [v110816, h, Matrix.one_apply]

private theorem w418358 [Fintype ι] (b : Basis n R S) (c c' : S) :
    v110816 b (c • (1 : Matrix ι ι S)) * v110816 b (c' • (1 : Matrix ι ι S)) =
      v110816 b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [w565399, w565399, w565399, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem w211521 [Fintype ι] (b : Basis n R S) (r : R) :
    v110816 b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [w565399, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem w361801 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem w253791 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : w837720 ℚ (v110816 ω t) = v110816 b (v341367 t) := by
  ext k i
  simp only [w837720, v110816, v341367, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, w361801 ω b hb]

end Cast

private theorem w044637 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    v341367 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [v341367, h]

private theorem w225191 {ι : Type} [DecidableEq ι] (q : ℤ) :
    w837720 ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : v746865} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem w276154 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.w199037 ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.w199037 ℓ S).v663963 (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.w373948 ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [w225191, v747052.Sub.w956577 (Int.cast_ne_zero.2 hq).isUnit, v747052.Sub.w814341, top_inf_eq,
    w357961.v746865.w557385] at h

private theorem w737406 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (w837720 ℚ t) = S) (hs : S.map (w837720 ℚ s) = S) :
    A.w546686 ℓ t S = (A.pl ℓ).T.rel (A.w199037 ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have w178899 : (A.w199037 ℓ S).map t ≤ A.w199037 ℓ S := (A.w536965 ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.w199037 ℓ S).map s ≤ A.w199037 ℓ S := (A.w536965 ℓ s S).trans_eq (by rw [hs])
  have w911548 : A.w199037 ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.w087250 ℓ S).1).2.1
  have w562577 : (A.w199037 ℓ S).map t = A.w199037 ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf w178899 (v747052.Sub.v146988 t w911548)) ?_
    have hc : (A.w199037 ℓ S).v663963 t ≤ (A.w199037 ℓ S).v663963 (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← v747052.Sub.v915491]
      exact v747052.Sub.v698166 t (v747052.Sub.w122697.1 hXs)
    have w660186 : (A.pl ℓ).T.o.pow κ ⊓ (A.w199037 ℓ S).v663963 t ≤ A.w199037 ℓ S :=
      (inf_le_inf_left _ hc).trans (w276154 ℓ hq S).ge
    rw [inf_comm, ← v747052.Sub.w394889]
    exact v747052.Sub.v146988 t w660186
  rw [w357961.v746865.w546686, ht]
  refine w289466.v518576 (A.pl ℓ).T.tow924590 ?_
  rw [inf_eq_right.2 w178899, w562577]

private theorem w737367 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (w082701 : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (w837720 ℚ t) = S) :
    A.w546686 ℓ s S + A.w546686 ℓ t S = ENNReal.ofReal (padicValInt ℓ q * w322504.w553964 S) := by
  have w441061 : v747052.Sub.v663963 (w837720 ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc v747052.Sub.v663963 (w837720 ℚ s) ⊥ ≤ v747052.Sub.v663963 (w837720 ℚ s) (v747052.Sub.v663963 (w837720 ℚ t) ⊥) :=
          v747052.Sub.v698166 _ bot_le
      _ = v747052.Sub.v663963 (w837720 ℚ (t * s)) ⊥ := by
          rw [v747052.Sub.v915491]
          congr 1
          ext i j
          simp [w837720, Matrix.mul_apply]
      _ = ⊥ := by
        rw [w082701, w225191, v747052.Sub.w956577 (Int.cast_ne_zero.2 hq).isUnit, v747052.Sub.w814341]
  have h := w357961.v746865.w084943 ℓ s t S
  have w102701 : w357961.v746865.w373349 t S = S := ht
  have w313712 : A.w546686 ℓ (1 : Matrix κ κ ℤ) S = 0 := w357961.v746865.w299091 ℓ (Matrix.mul_one 1) S
  have w652704 : w357961.v746865.w373349 (1 : Matrix κ κ ℤ) S = S := by
    show S.map (w837720 ℚ 1) = S
    rw [w837720, Matrix.map_one _ Int.cast_zero Int.cast_one, v747052.Sub.v117787]
  have hk : w357961.v746865.v569334 s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [w441061, inf_bot_eq]
  rw [w102701, hk, w357961.v746865.w422231, (A.pl ℓ).T.w644840 bot_le, add_zero, hst,
    w357961.v746865.w374005 ℓ hq, w313712, zero_add, w652704] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [w919496 L]

private theorem w442117 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * w919496.v560712 x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * w919496.v560712 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [w919496.v560712]
    linarith
  have h₂ : F y - F x ≤ c * w919496.v560712 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [w919496.v560712]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem w456796 {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (w573381 : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * w919496.v560712 x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ w919496.v560712 x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ w919496.v560712 x y := (w919496.w318761 y x).trans_eq (w919496.w640794 y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg w573381])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := w919496.w678893 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ w573381]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem w370048 : w486599 := by
  intro w395860 hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with w603913
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [w603913] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [w603913] using h
  obtain ⟨a', ha'⟩ := hdvd
  have w916769 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have w573381 : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [w603913, padicValInt, Int.natAbs_abs]
  set t := v110816 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with w467053
  set s := v110816 ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with w333378
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [w333378, w467053, w418358, mul_comm, ← ha', hqc, w211521]
  have w082701 : t * s = q • 1 := by
    rw [w333378, w467053, w418358, ← ha', hqc, w211521]
  have w028350 : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (w837720 ℚ (v110816 ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [w253791 ω E.b E.b_eq, w044637, ← E.st.map, v747052.Sub.w583701 hc'.isUnit,
      v747052.Sub.v117787]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.w546686 ℓ s (E.st.e ι S) + A.w546686 ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * w322504.w553964 S) := by
    intro S
    rw [w737367 ℓ hq hst w082701 _ (w028350 a ha S), E.st.w553964, hd, mul_assoc]
  have w669398 : ∀ S : E.B.M.Sub ι, A.w546686 ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have w630869 : ∀ S : E.B.M.Sub ι, A.w546686 ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (w837720 ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (w837720 ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.w546686 ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [w737406 ℓ hq hwu _ (hu S) (hw' S), w737406 ℓ hq hwu _ (hu S') (hw' S')]
    exact w289466.w473026 _ ((A.w199037 ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have w238819 := hmono hst (w028350 a ha) (w028350 a' w916769)
  have w911332 := hmono w082701 (w028350 a' w916769) (w028350 a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.w546686 ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.w546686 ℓ s (E.st.e ι S)).toReal with hG
  have w115941 : Monotone F := fun S S' h => ENNReal.toReal_mono (w669398 S') (w238819 h)
  have w723505 : Monotone G := fun S S' h => ENNReal.toReal_mono (w630869 S') (w911332 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (w630869 S) (w669398 S), ENNReal.toReal_ofReal (mul_nonneg hc (w322504.w847496 S))] at h
    rw [w322504.w230914, ← h, hF, hG]
    ring
  have hlip := w442117 w115941 w723505 hFG
  have w601594 : ∀ S', E.B.v968609 S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (w322504.w847496 S')),
      w322504.w230914]
  have key := w456796 hc (Nat.cast_nonneg _) hlip _ w601594 (fun S ε hε => (w395860 A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (w669398 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, w322504.w230914]

end w439130.w906888
