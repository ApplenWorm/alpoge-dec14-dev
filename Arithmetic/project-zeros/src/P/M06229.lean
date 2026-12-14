module

public import P.M17872
public import P.M23067
public import P.M91135
public import P.M12678
public import P.M09699
public import P.M02823
public import P.M23011
public import P.M32730
public import P.M73691
public import P.M31082
public import P.M14540
public import P.M09693
public import P.M67176
public import P.M33401
public import P.M14048
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w124386 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R' : ℕ} {o' δ : ℝ}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → w206157 a ν Hn wi → (∀ α, Real.log (q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    ∀ y : w889322 w (Box q), (∀ v, w790130 (e.v049779 (ν v) y) (R' / t) o') →
      w648824.w974681 sc (w858600 h η (w716736 A f)) y lo U δ →
        w648824.w974681 sc (w858600 h η (w352927 e h η lam A f)) (e.w066707 hH.inj wi t R' hH.w117456 y) lo
          (U - Real.log Hn - 20 * Real.log sc.T) (δ + 100 * o' + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₁, w895930⟩ := w421943.w060892
  obtain ⟨c₂, w000959⟩ := w961665.w281634
  refine ⟨2 * (c₁ + c₂) + 10, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R' o' δ hH hE htc w394628 hS
    w167635 hqz w229801 hlo hUT w908310 y w833458 hab
  classical
  haveI : Fintype w776805 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  intro Q' _ hQ' w054873 J'
  rcases isEmpty_or_nonempty σ with w789497 | w355918
  · have h0 := w342532.w044754 (w := w) (w889322.v361912 fun α => (J' α).tow223076.tow889322)
      (e.w066707 hH.inj wi t R' hH.w117456 y)
    rw [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact h0
  have hT : w648824.w841544 sc := hE.w350050
  have w944431 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.w219237
  have w049930 : (3 : ℝ) ≤ sc.lo := by
    have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hE.w935568
    have w646872 : (3 : ℝ) ≤ h * sc.T := by nlinarith [sc.w487912]
    exact w646872.trans ((le_self_pow₀ (by linarith) (by omega)).trans hE.w406919)
  obtain ⟨w371426, w812732, -, -, -, -⟩ := w193164.w513973 (c' := c₁) (by omega) hE htc hH.w318159
  obtain ⟨-, -, w760597, he₂, w122504, w038255⟩ := w193164.w513973 (c' := c₂) (by omega) hE htc hH.w318159
  have w846707 : 0 < t := hH.w162176
  have w532320 : 0 < k := by have := hH.w354613; omega
  have w691000 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, w532320⟩
    exact le_trans (by exact_mod_cast h1.1) h1.2
  obtain ⟨Q₀, w853124, w132542, w287464, w552793, w355608, w338381, w678206, w445991⟩ :=
    w594603.w090156 hH.w117456 hH.w256299 w691000 w944431 w908310 Q' hQ' w054873
  have w906491 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(w355608 α).2]
  have w262979 : ∀ α, Real.log (e.w342685 a Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [(w678206 α).2]
  have J₀ : ∀ α, w.w514595 sc (Q₀ α) (w858600 h η (w716736 A f) α) := fun α =>
    Classical.choice ((hS _ (hH.ok α)).1 (Q₀ α) (w355608 α).1 (by linarith [(w355608 α).2]))
  have J₀' : ∀ α, w.w514595 sc (e.w342685 a Q₀ α) (w858600 h η (w352927 e h η lam A f) α) := fun α =>
    Classical.choice ((hS _ (w904072 hH α)).1 (e.w342685 a Q₀ α) (w678206 α).1 (by linarith [(w678206 α).2]))
  have w757713 : ∀ π, w.w514595 sc (Q₀ (e.lo π)) (w858600 h η (w352927 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hS _ (w904072 hH (e.lo π))).1 (Q₀ (e.lo π)) (w355608 (e.lo π)).1
      (by linarith [(w355608 (e.lo π)).2]))
  have h0 := hab Q₀ w552793 w355608 J₀
  have w928787 : ∀ v π, ν v * (q (e.lo π) : ℤ) ≤ q (e.up π) := by
    intro v π
    have h1 := (hH.nodes v).2
    have h2 := hH.w938749 π
    have h3 := hH.w144903
    have w190203 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h5 : (ν v : ℝ) * q (e.lo π) ≤ Hn * q (e.lo π) := mul_le_mul_of_nonneg_right h1 w190203
    have w911673 : 0 ≤ Hn * q (e.lo π) * (J - 1) :=
      mul_nonneg (mul_nonneg (by linarith) w190203) (by linarith)
    have h4 : (ν v : ℝ) * q (e.lo π) ≤ q (e.up π) := by linarith
    exact_mod_cast h4
  have w221587 : ∀ v, 0 ≤ ν v := fun v => le_trans zero_le_one (hH.nodes v).1
  have w938426 := fun v => w712366.w694325 hT w463283 (w221587 v) (w928787 v) w552793 w906491 J₀ y h0 (e := e)
  have hcp : w318935 ν ((a : ℤ) * wi + 1, (a : ℤ)) :=
    ⟨Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩, fun v w573381 => w167635.2.2 v (by
      have h5 : (a : ℤ) * wi + 1 - ν v * a = 0 := w573381
      linear_combination h5)⟩
  set w661631 : ℕ := ⌈(Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)⌉₊ with w139107
  have w380164 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ w661631 := Nat.le_ceil _
  have w736210 : 0 ≤ sc.G := by linarith [sc.w487912, sc.w935568]
  have w107182 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ w661631 := by
    refine le_trans ?_ w380164
    have w842969 : (0 : ℝ) ≤ t := t.2
    have w646646 : (0 : ℝ) ≤ Fintype.card σ := by positivity
    apply mul_le_mul_of_nonneg_left _ w646646
    nlinarith
  have w459568 := w322387 hH.inj hcp w532320 w846707 (R := w661631) (R' := R') w938426
    (fun v => fun X hX => (w084382.w929443 J₀ _ (e.w259327 (ν v)) w846707 w107182 X hX).imp
      fun u hu => ⟨hu.1, hu.2.trans (le_max_right _ _)⟩)
    (fun v => fun X hX => (w833458 v X hX).imp fun u hu => ⟨hu.1, hu.2.trans (le_max_left o' _)⟩)
  have w847125 : ∀ i, w858600 h η (w352927 e h η lam A f) (e (Sum.inr i)) =
      w858600 h η (w716736 A f) (e (Sum.inr i)) := by
    intro i
    show (w352927 e h η lam A f (e (Sum.inr i))).w321324 h η = (w716736 A f (e (Sum.inr i))).w321324 h η
    congr 1
    funext j k
    simp only [w352927, w561867.w203862, Equiv.symm_apply_apply]
  have w752278 := w000959 e w287464 hH.w256299 hT w463283 hH.inj hH.w354613 (hH.w470813.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))) hH.nodes wi w167635.1 w167635.2.1 w167635.2.2 hH.w685156
    w445991 t w038255 w760597 w661631 w380164 w847125 J₀ J₀' w757713 (Θ * Real.sqrt η / 2)
    (w895930 hH w371426 w394628 w812732 w167635) he₂
  have w855606 := w894803.w159458 hH.w117456 w287464 hH.w256299 hT w049930 w463283 w167635.1 w167635.2.1 w691000 hH.w938749 hH.w144903 w445991 w552793 w906491 w262979
    hH.inj w038255 w661631 R' J₀ J₀' w757713 _ w459568 w752278
  have w931902 : (0 : ℝ) < Real.sqrt (Fintype.card σ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have w786524 := w879698 w855606 (div_mul_cancel₀ _ w931902.ne').ge
  have hq4 : ∀ α, (e.w342685 a q α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α => by
    have w911673 := hQ' α
    have h7 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ w857782 (by norm_num)
    have w376869 : (0 : ℝ) ≤ e.w342685 a q α := by positivity
    nlinarith
  have hfin := w648824.w975252 hT w463283 (e.w066707 hH.inj wi t R' hH.w117456 y) w262979 J₀' w786524 hq4 w338381 J'
  have w551916 : 2 * Fintype.card Pl ≤ Fintype.card σ := by
    have w004267 := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at w004267
    omega
  refine w879698 hfin (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hx : 0 ≤ Θ * Real.sqrt η := mul_nonneg (le_trans w154330 hE.w943696) (Real.sqrt_nonneg _)
  have ho' : 0 ≤ o' := by
    obtain ⟨E, -, -, w904687, -⟩ := w945056 (Box q) ∅
    obtain ⟨u, -, hu⟩ := w833458 ⟨0, w532320⟩ E w904687
    exact le_trans dist_nonneg hu
  exact w129412.w319290 hT (Fintype.card_pos) w551916 w463283 w122504 ho' hx

end w920300.w502244
