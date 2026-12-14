module

public import P.M09698
public import P.M20479
public import P.M22974
public import P.M38689
public import P.M79504
public import P.M36156
public import P.M11071

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w661659

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w181075 (hH : w416668) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ w437522 : Fin (m + 1) → ℕ, (∀ i, Real.log (w437522 i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : w536022 κ m, w889322 w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ w437522 i) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (B : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N) (D : w131897 → w231710 (κ := κ) Q₂),
      w369767 (fun o => (B o, X o, D o)) →
      dist ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B o) (X o)) ⊞₂
          w851296 w.A.tow058570 D)
        ((w889322.v361912 K).Y (fun o => w345773 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          w851296 w.A.tow058570 D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨w809109, hL⟩ := w304789.w741669 hH (c₁ + 2)
  refine ⟨0, w809109 + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 _ w223642 w279686 _ w437522 w544475
  obtain ⟨hR, w619423, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ w857782).trans hR.2.2.2.1
  have w916902 : w809109 ≤ c := by omega
  have w333706 : w111917 w809109 sc g := w111917.mono w916902 hR
  have w675844 : (g.β * sc.T) ^ w809109 ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ w857782) w916902).trans w619423
  have w327218 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have w651032 : ∀ i, NeZero (max (w437522 i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have w496657 : ∀ i, Real.log ((max (w437522 i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (w437522 i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (w544475 i).trans w327218
  have hex := fun i => @hL w sc g w333706 w675844 (max (w437522 i) 1) (w651032 i) (w496657 i)
  choose hG he Q₂ hQ₂ h4 w617001 w365556 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : w536022 κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : w816080 := w920300.w614766.w683410.w387122 sc (c₁ + 2) (hG 0) (he 0) with w553095
  have hst : ∀ α : w536022 κ m, w849085 sc.n (w437361 g i₀ kl w202795 α) := fun α =>
    w883580.Cone.w329844.w650086 (w920300.w125510.w325326 g i₀ kl w202795 α) (hS.w340158.trans hS.r_le_n)
  have hon : ∀ α : w536022 κ m, g.w616240 (w437361 g i₀ kl w202795 α) := fun α =>
    w920300.w125510.w376608 i₀ kl w202795 hS.w242219 α
  have hle : ∀ α : w536022 κ m, ∀ j μ, w437361 g i₀ kl w202795 α j μ ≤ 1 := fun α j μ =>
    w920300.Filter.w482768.w808114 i₀ kl w202795 α j μ
  have w328581 : ∀ α : w536022 κ m, Nonempty (w.w514595 sc' (Q₂ α.2) (w437361 g i₀ kl w202795 α)) := fun α =>
    w365556 α.2 (w437361 g i₀ kl w202795 α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : w536022 κ m, w.w514595 sc' (Q₂ α.2) (w437361 g i₀ kl w202795 α) := fun α => (w328581 α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).tow223076.tow889322, ?_⟩
  intro Q _ hQ w227398 J B X D hU
  have hJ' : ∀ α : w536022 κ m, ∃ J' : w.w514595 sc' (Q α.2) (w437361 g i₀ kl w202795 α), J'.Y = (J α).Y := fun α =>
    w883580.w178017.w514595.v746314 w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.w126749, he 0]) le_rfl le_rfl (J α).hat
  choose J' w718391 using hJ'
  have w236722 : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have w332728 : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have w351318 : ∀ i, w223642 / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (w332728 i), ht]
    calc w223642 = w223642 * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ w236722.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 w236722.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have w251791 : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
  have w404545 : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) w251791
  have w802026 : ∀ α : w536022 κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (w437522 α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (w227398 α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (w437522 α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : w536022 κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [w617001 α.2])
  have hU' : w369767 (v908891 D (v908891 B X)) :=
    w369767.comp hU (f := fun p : w231710 (κ := κ) Q × w799124 𝓔 N × w231710 (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (w546029
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have w895881 := w920300.w125510.w948080 J' (Q₂ := fun α : w536022 κ m => Q₂ α.2) J₂ w802026 hcard w279686 w351318 w404545 B X D hU'
  have w831488 : (w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B o) (X o)) =
      (w889322.v361912 fun α => (J' α).tow223076.tow889322).Y (fun o => w345773 1 (B o) (X o)) := by
    show w889322.w467756 _ _ = w889322.w467756 _ _
    unfold w889322.w467756
    congr 1
    funext α
    exact congrFun (w718391 α).symm _
  have hR1 : (fun o => w345773 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((w877402 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [w345773]
  rw [w831488, hR1]
  refine w895881.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.w076532
  have w134156 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.w241964
  have hM : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T := by
    have w439582 : (Fintype.card (w536022 κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [w439582]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.w340158).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.w823281
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have w242877 : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; exact w857782)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.w126749.le w404670.le) (h1.trans he1) (by norm_num)
    exact sc.w840497.trans (h2.trans (h1.trans hR.1.1))
  have hf := w568287.w084055 hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 w236722.le) le_rfl
    sc.w282656.le w242877
  have w029106 : 0 ≤ w176568 (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact w568287.w595755 hT (Nat.cast_nonneg _) hM c₁ w029106 hf

end w920300.Filter.w661659
