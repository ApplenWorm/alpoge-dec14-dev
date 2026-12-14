module

public import P.M09698
public import P.M89922
public import P.M29538
public import P.M40442
public import P.M70164
public import P.M08298
public import P.M62066
public import P.M81169
public import P.M68071
public import P.M62551
public import P.M89781
public import P.M26091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w712560

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w448494 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁)) (B' : w131897 → w231710 (κ := κ) Q),
      w369767 (fun o => (X₀ o, D o, B' o)) →
      w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)))
               (w851296 w.A.tow058570 (fun o => w345773 1 (B' o) (X₀ o))) ≤ w648824.v670591 sc 1 ∧
      w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)))
               (w851296 w.A.tow058570 X₀) = 0 ∧
      w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)))
               (w851296 w.A.tow058570 (v908891 (fun o => w345773 1 (B' o) (X₀ o)) X₀)) =
        w530770 ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
                 (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o)))
          (w851296 w.A.tow058570 (fun o => w345773 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, w641820⟩ := w920300.v476208.w868051 hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q _ hQ w119461 J N₁ _ w463522 hN₁ X₀ D B' hU
  have hε := hS.ε_pos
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
    fun α => w920300.w125510.w816359 hE hS (by norm_num) (by omega) w244112 w893509 w902058 α
  have w789912 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w789912
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.w421817]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ w857782 (by omega)
    have h4 := hS.w265841
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) w789912
    have w911673 : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have w504145 : (N : ℝ) / 2 ≤ w223642 := by
    obtain ⟨w644953⟩ : Nonempty w131897 := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.w219194]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : w536022 κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ w644953).1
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
  have w314142 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans w463522 (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) w789912) (le_self_pow₀ w857782 (by omega))
    have w595136 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ w223642 * sc.T ^ (cF + 100) := mul_le_mul w504145 h2 (by norm_num) (by linarith)
  have w757490 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (w119461 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have w174943 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have w754179 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.w421817]
    have w568137 : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact w902058
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) w568137 m) (pow_le_pow_right₀ w754179 hS.w340158)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ w857782 (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have w463283 : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.w076532
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.w823281
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.w241964
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have w911673 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : w131897 → w231710 (κ := κ) Q := fun o => w345773 1 (B' o) (X₀ o)
  have hU' : w369767 (v908891 B' (v908891 X₀ D)) := by
    let e : w799124 𝓔 N × ((w536022 κ m → ZMod N₁) × w231710 (κ := κ) Q) ≃ w231710 (κ := κ) Q × (w799124 𝓔 N × (w536022 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact v477383.w723595 (w322240 e.bijective) _ hU
  have hV : w369767 (v908891 B'' (v908891 X₀ D)) := by
    have h := w369767.w153800 hU' (fun p : w799124 𝓔 N × (w536022 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * w877402 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : w231710 (κ := κ) Q))
    exact h
  obtain ⟨w337293, hXD, w139459⟩ := (w250976).1 hV
  obtain ⟨w835569, w575570, w085066⟩ := (w250976).1 hXD
  have w574916 : Indep B'' D := w139459.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.2)
  have w034021 : Indep B'' X₀ := w139459.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h; exact h.1)
  have w094896 : Indep X₀ (v908891 B'' D) := (Indep.v084743 w139459 w085066).2
  have w522918 : w369767 (v908891 B'' D) := (w250976).2 ⟨w337293, w575570, w574916⟩
  let F : ∀ α : w536022 κ m, w889322 w (ZMod (Q α.2)) := fun α => (J α).tow223076.tow889322
  let w385731 : w131897 → w231710 (κ := κ) Q := fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have w783890 : w369767 w385731 := by
    have h := w369767.w153800 w522918 (fun d : w536022 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : w231710 (κ := κ) Q))
    exact ((w250976).1 h).1
  set f := (w889322.v361912 F).Y w385731 with w059655
  have hfN : w521195 f := w518011 ((w889322.v361912 F).mean w385731 w783890)
  have w899974 : v050344 (v908891 B'' D) f := v050344.mono ((w889322.v361912 F).fix w385731 w783890) (fun ω ω' h => by
    simp only [v908891, Prod.mk.injEq] at h
    simp only [w385731, h.1, h.2])
  have w898405 : Loc X₀ := w835569.1
  have w493937 : Loc B'' := w337293.1
  have w975256 : w530770 f (w851296 w.A.tow058570 X₀) = 0 :=
    w920300.w648824.w523470.w993020 w094896.symm hfN w899974 (w866599 (W := w.A.tow058570) w898405)
  have w768197 : v050344 (v908891 B'' D) (w851296 w.A.tow058570 B'') := v050344.mono (w866599 (W := w.A.tow058570) w493937)
    (fun ω ω' h => by simp only [v908891, Prod.mk.injEq] at h; exact h.1)
  have w458530 : w530770 f (w851296 w.A.tow058570 (v908891 B'' X₀)) = w530770 f (w851296 w.A.tow058570 B'') := by
    rw [(w878789 (W := w.A.tow058570) w034021).1, w661912, w044525,
      w368836.w627729 w094896 (w386961 (W := w.A.tow058570) w898405) (w866599 (W := w.A.tow058570) w898405)
        w768197 w899974, w044525]
  have w346592 : ∀ α (B₀ : w131897 → ZMod (Q α.2)) (Y₀ : w131897 → ZMod N₁), w369767 (v908891 B₀ Y₀) →
      w530770 ((F α).Y (v156606 B₀ (w136914 Y₀))) (w851296 w.A.tow058570 B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, w568790, hp, w474728, w717807, w354342, hmn, hst, w399561, hon, hsupp, -, -⟩ := w356078 α
    exact w641820 w sc g hR w568790 q₀ hp w474728 (i₀ - kl) (kl + w202795) w717807 w354342 (w437361 g i₀ kl w202795 α) m hmn hst w399561 hon
      hsupp N₁ w174943 (Q α.2) (w314142 α.2) (w757490 α.2) (J α) B₀ Y₀ hu
  have w772130 := w920300.w125510.w238654 w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) w346592
  have w072954 : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = w385731 := by
    funext ω α
    simp [w385731, w961946]
  rw [w072954] at w772130
  have w797454 : w530770 f (w851296 w.A.tow058570 B'') ≤ w648824.v670591 sc 1 := by
    refine w772130.trans ?_
    have h1 : (Fintype.card (w536022 κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ w404670.ne', one_mul]
      exact w463283.trans (le_self_pow₀ w857782 (by norm_num))
    refine h1.trans ?_
    unfold w648824.v670591
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  exact ⟨w797454, w975256, w458530⟩

end w920300.Filter.w712560
