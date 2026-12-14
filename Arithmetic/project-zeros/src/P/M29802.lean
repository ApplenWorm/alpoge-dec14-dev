module

public import P.M09698
public import P.M89922
public import P.M29538
public import P.M70164

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w661659

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w950929 (hH : w416668) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (B : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N), w369767 (v908891 B X) →
      w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B o) (X o)))
        (w851296 w.A.tow058570 B) ≤ (sc.T ^ c₁)⁻¹ := by
  classical
  obtain ⟨cF, w641820⟩ := w920300.v476208.w868051 hH (c₁ + 1)
  refine ⟨10, cF + c₁ + 100, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q _ hQ w119461 J B X hU
  have hε := hS.ε_pos
  have w240611 : (10 : ℝ) ≤ C := by exact_mod_cast hC
  obtain ⟨q₀, w244112, w893509, w902058⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.w421817]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have w356078 : ∀ α : w536022 κ m, w920300.w614766.w192698 cF sc g q₀ (i₀ - kl) (kl + w202795) m (w437361 g i₀ kl w202795 α) N :=
    fun α => w920300.w125510.w816359 hE hS hC (by omega) w244112 w893509 w902058 α
  have w789912 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w789912
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w236722 : sc.T ^ 100 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w879478 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans w789912 (le_self_pow₀ w857782 (by norm_num)))
    rw [h1]; nlinarith [pow_pos w404670 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      linarith [hS.w421817]
    have h2 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
    have h4 := hS.w265841
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) w789912
    have w911673 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) h2
    linarith
  have w504145 : (N : ℝ) / 2 ≤ w223642 := by
    obtain ⟨w644953⟩ : Nonempty w131897 := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.w219194]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : w536022 κ m := (⟨0, hκ'⟩, 0)
    let e := (X w644953).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have w107972 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := w279686 (e, fun _ => 0) α₁
    have h2 := w279686 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [w877402, ZMod.val_zero, w107972] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : w536022 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have w314142 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have w595136 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ w223642 * sc.T ^ c := by
        apply mul_le_mul w504145 (w879478.trans w236722) (by positivity) (by linarith)
  have w757490 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (w119461 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have w346592 : ∀ α (B₀ : w131897 → ZMod (Q α.2)) (X₀ : w131897 → ZMod N), w369767 (v908891 B₀ X₀) →
      w530770 ((J α).tow223076.tow889322.Y (v156606 B₀ (w136914 X₀))) (w851296 w.A.tow058570 B₀) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, w568790, hp, w474728, w717807, w354342, hmn, hst, w399561, hon, hsupp, w419551, -⟩ := w356078 α
    exact w641820 w sc g hR w568790 q₀ hp w474728 (i₀ - kl) (kl + w202795) w717807 w354342 (w437361 g i₀ kl w202795 α) m hmn hst w399561 hon
      hsupp N w419551 (Q α.2) (w314142 α.2) (w757490 α.2) (J α) B₀ X₀ hu
  have w772130 := w920300.w125510.w238654 w (fun α => (J α).tow223076.tow889322) (N := N) (B := B)
    (E := fun ω => (X ω).1) (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) w346592
  have hV : (fun ω α => B ω α + (((N : ℤ) * ((X ω).1 : w536022 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = fun o => w345773 1 (B o) (X o) := by
    funext ω α
    simp [w345773, w877402]
  rw [hV] at w772130
  have hΘ := hS.w076532
  have w463283 : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.w823281
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.w241964
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have w911673 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hlast : sc.T * (sc.T ^ (c₁ + 1))⁻¹ = (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ]
    field_simp
  calc _ ≤ (Fintype.card (w536022 κ m) : ℝ) * (sc.T ^ (c₁ + 1))⁻¹ := w772130
    _ ≤ sc.T * (sc.T ^ (c₁ + 1))⁻¹ := mul_le_mul_of_nonneg_right w463283 (by positivity)
    _ = (sc.T ^ c₁)⁻¹ := hlast

end w920300.Filter.w661659
