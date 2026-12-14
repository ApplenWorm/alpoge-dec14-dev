module
public import P.M98476
public import P.M09036
public import P.M44868
public import P.M26118
public import P.M98990
public import P.M15420
public import P.M68529
public import P.M69055
public import P.M85515
public import P.M69716
public import P.M34820

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w222373 (hH : w416668 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (sc : w816080) (g : w566519), w.w451918 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
      (N : ℕ) [NeZero N] (w340002 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (w124944 w696289 F) := by
  classical
  obtain ⟨c', w265974, hL⟩ := w496310 hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g w080981 σ₀ σ₁ _ _ _ _ w743383 w700772 _ _ _ _ N _ w340002 _ w696289 F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.w231743 sc.ω := w080981.2.2.1.w131364
  have w916902 : w.w809109 ≤ sc.T := by
    rcases le_or_gt w.w809109 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans w080981.2.2.2
  obtain ⟨k, w082246⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have w077616 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos w404670 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ w857782
    rw [w082246]; linarith only [h1, h2, h3]
  obtain ⟨cN, w985009, hcb⟩ := w054151 k F hF
  have w611030 : w.w451918 c' sc g := w178017.w451918.mono w (by omega) w080981
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans w080981.1.2.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w597482 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := v052466.w987056 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.w694196 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let w987005 : w646399 w sc g c' σ₀ σ₁ w743383 w700772 N w340002 :=
    { w696289 with
      w725041 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 (by omega))
          (by positivity)) (w696289.w725041 γ).1, (w696289.w725041 γ).2⟩
      w868008 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) (Nat.cast_nonneg _))
          w696289.w868008.1, w696289.w868008.2⟩ }
  have w833458 := fun v : Fin k => hL w sc g w611030 hω w916902 σ₀ σ₁ w743383 w700772 N w340002 w987005 k w077616 (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z w802131 hzint w201816 w939218 using w833458
  let D : w904492.v999155 w.W.M k :=
    { g := fun v => toF (w025540 ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [w025540, Matrix.det_fin_two]
      w560302 := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply w985009
        simp [w025540] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => w696289.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (w025540 ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = w696289.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := w429198.w606071 w265974 le_rfl w080981 w696289 w082246 cN w985009
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR w802131 w201816 w939218
  obtain ⟨hnz, w581550, w375690, hfl, hsq, w032394⟩ := w429198.w447928 w265974 le_rfl w080981 w696289 w082246 hI
  have hneg := w429198.w278032 w265974 le_rfl w080981 w696289 w082246 hI
  have w850081 := w429198.w064187 w265974 le_rfl w080981 w696289 w082246 hI
  have hfp := w429198.w333701 w265974 le_rfl w080981 w696289 w082246 hI
  have hfi := w429198.w160108 w265974 le_rfl w080981 w696289 w082246 hI
  have he0 := sc.w126749
  have w549479 : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ w857782
  have w797709 : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    w080981.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have he1 : sc.e ≤ 1 := w797709.trans (inv_le_one_of_one_le₀ w549479)
  have w020018 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.w840497.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.w282656]
  have w090219 : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := w082246
    cN := cN
    w390399 := w985009
    w802241 := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    w937919 := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    w354834 := by positivity
    w595755 := le_rfl
    w258738 := hnz
    w973299 := w581550
    w350803 := w375690
    w658930 := hfl
    w442460 := hsq
    neg := hneg
    w685399 := by
      intro u hu w070823 t w038255 ht Θ _ _ hΘ Z w512847 κ hκ A₀ w257781 hA
      obtain ⟨y, hy1, hy2, w722886⟩ := w426456 hI h3 u hu w070823 w038255 ht Z w512847 hΘ κ (hκ.trans w090219) A₀ w257781
        (fun γ hγ o o' h => congrArg (w136914 (w.v072991 1)) (hA γ hγ o o' h))
      have hG : w696289.w915440 t A₀ = w609311 sc.n w696289.b w696289.j w696289.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show w346046 sc g = w280600 (g.β * sc.T ^ 2) sc.T from rfl]; linarith [w032394]⟩
    w899619 := by
      intro t w038255 ht Θ _ _ hΘ Z w512847 κ hκ A₀ w257781 hA
      obtain ⟨y, hy1, hy2, w722886⟩ := w509667 hI h3 w038255 ht Z w512847 hΘ κ (hκ.trans w090219) A₀ w257781
        (fun γ hγ o o' h => congrArg (w136914 (w.v072991 1)) (hA γ hγ o o' h))
      have hG : w696289.w915440 t A₀ = w609311 sc.n w696289.b w696289.j w696289.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show w346046 sc g = w280600 (g.β * sc.T ^ 2) sc.T from rfl]; linarith [w032394]⟩
    w414014 := hfp
    w937522 := hfi
    mean := w850081 }⟩

end w883580.Field.v690086
