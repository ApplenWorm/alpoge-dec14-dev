module

public import P.M09698
public import P.M89922
public import P.M29538
public import P.M40442
public import P.M91997
public import P.M70164
public import P.M30320
public import P.M41127
public import P.M38826
public import P.M70864
public import P.M48550
public import P.M73837
public import P.M74183
public import P.M50030
public import P.M59847

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w998115 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (B' : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N), w369767 (v908891 B' X) →
      dist ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y X ⊞₂ w851296 w.A.tow058570 B')
        ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (X o)) ⊞₂ w851296 w.A.tow058570 B') ≤
        w648824.v670591 sc 5 := by
  classical
  obtain ⟨w175595, w701769⟩ := w920300.w614766.w683410.w140537 hH 100
  obtain ⟨cF, w641820⟩ := w920300.v476208.w868051 hH 100
  refine ⟨10, w175595 + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w279686 w594416 Q _ hQ w119461 J B' X hU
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
  have w637854 : ∀ α : w536022 κ m, w920300.w614766.w192698 w175595 sc g q₀ (i₀ - kl) (kl + w202795) m (w437361 g i₀ kl w202795 α) N :=
    fun α => w920300.w125510.w816359 hE hS (by norm_num) (by omega) w244112 w893509 w902058 α
  have w356078 : ∀ α : w536022 κ m, w920300.w614766.w192698 cF sc g q₀ (i₀ - kl) (kl + w202795) m (w437361 g i₀ kl w202795 α) N :=
    fun α => w920300.w125510.w816359 hE hS (by norm_num) (by omega) w244112 w893509 w902058 α
  have w789912 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) w789912
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w236722 : sc.T ^ 100 ≤ sc.T ^ (w175595 + cF + 100) := pow_le_pow_right₀ w857782 (by omega)
  have w879478 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans w789912 (le_self_pow₀ w857782 (by norm_num)))
    rw [h1]; nlinarith [pow_pos w404670 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.w421817]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (w175595 + cF + 100) := le_self_pow₀ w857782 (by omega)
    have h4 := hS.w265841
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) w789912
    have w911673 : sc.T ^ (w175595 + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (w175595 + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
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
      _ ≤ w223642 * sc.T ^ (w175595 + cF + 100) := by
        apply mul_le_mul w504145 (w879478.trans w236722) (by positivity) (by linarith)
  have w757490 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (w119461 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.w219194]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : w536022 κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ w443710 hQ₂ w797581 w328581 using fun α : w536022 κ m =>
    w701769 w sc g q₀ (i₀ - kl) (kl + w202795) m (w437361 g i₀ kl w202795 α) N (w637854 α) (Q α.2) (w314142 α.2) (w757490 α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := w443710
  let sc' := w920300.w614766.w683410.w387122 sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : w536022 κ m, w.w514595 sc' (Q α.2) (w437361 g i₀ kl w202795 α) := fun α => (hJ' α).choose
  have w718391 : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : w536022 κ m, w.w514595 sc' (Q₂ α) (w437361 g i₀ kl w202795 α) := fun α => (w328581 α).some
  obtain ⟨I, hI⟩ : Loc (v908891 B' X) := hU.1
  obtain ⟨D, JD, hdisj, w575570, w226773⟩ := w945056 (∀ α : w536022 κ m, ZMod (Q₂ α)) I
  have w468990 : Indep (v908891 B' X) D :=
    w188743 hI (w063112.w963161 w226773) hdisj
  have hB' : w369767 B' := ((w250976).1 hU).1
  have hX : w369767 X := ((w250976).1 hU).2.1
  have hB'X : Indep B' X := ((w250976).1 hU).2.2
  have w531711 : w369767 (v908891 (v908891 B' X) D) := (w250976).2 ⟨hU, w575570, w468990⟩
  have w015004 : w369767 fun ω => (B' ω, X ω, D ω) :=
    v477383.w723595 (w322240 (Equiv.prodAssoc _ _ _).bijective) _ w531711
  let ι : w231710 (κ := κ) Q → ∀ α : w536022 κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : w131897 → ∀ α : w536022 κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : w536022 κ m, w889322 w (ZMod (Q α.2)) := fun α => (J α).tow223076.tow889322
  let F₂ : ∀ α : w536022 κ m, w889322 w (ZMod (Q₂ α)) := fun α => (J₂ α).tow223076.tow889322
  let V : w131897 → w231710 (κ := κ) Q := fun o => w345773 1 (B' o) (X o)
  let V₂ : w131897 → ∀ α : w536022 κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + w877402 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have w406998 : w369767 V := v477383.w723595 w889345 (v908891 B' X) hU
  have w835734 : w369767 V₂ := by
    have h1 : w369767 (v908891 D (v908891 B' X)) := (w250976).2 ⟨w575570, hU, w468990.symm⟩
    have h2 := w369767.w153800 h1 (fun p : w231710 (κ := κ) Q × w799124 𝓔 N => fun α : w536022 κ m =>
      ((((p.1 α).val : ℤ) + w877402 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((w250976).1 h2).1
  set a := (w889322.v361912 F).Y V with w112074
  set a₂ := (w889322.v361912 F₂).Y V₂ with w293469
  have ha : a.v463997 = 0 := (w889322.v361912 F).mean V w406998
  have w741467 : v050344 (v908891 B' X) a := v050344.mono ((w889322.v361912 F).fix V w406998) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.v463997 = 0 := (w889322.v361912 F₂).mean V₂ w835734
  have w238949 : v050344 (v908891 (fun ω => D ω + ι (B' ω)) X) a₂ := v050344.mono ((w889322.v361912 F₂).fix V₂ w835734) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [w797581 α]
  have w582426 : ∀ α : w536022 κ m, w223642 / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have w376869 : (8 : ℝ) ≤ sc.T ^ (w175595 + cF + 100) := le_trans (le_trans (by norm_num) w789912) (le_self_pow₀ w857782 (by omega))
    have := hQ α.2
    nlinarith
  have w579870 := w920300.w125510.w608471 w J' J₂ (fun α => hQ₂ α) hcard w015004 (fun x α => w877402 𝓔 N x α)
    (fun x α => w279686 x α) w582426
  have hA : (w889322.v361912 fun α => (J' α).tow223076.tow889322).Y
      (fun ω α => B' ω α + ((w877402 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show w889322.w467756 _ _ = w889322.w467756 _ _
    unfold w889322.w467756
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [w718391 α]
    congr 1
    funext ω
    simp [V, w345773]
  rw [hA] at w579870
  have w346592 : ∀ α (B₀ : w131897 → ZMod (Q α.2)) (X₀ : w131897 → ZMod N), w369767 (v908891 B₀ X₀) →
      w530770 ((F α).Y (v156606 B₀ (w136914 X₀))) (w851296 w.A.tow058570 B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, w568790, hp, w474728, w717807, w354342, hmn, hst, w399561, hon, hsupp, w419551, -⟩ := w356078 α
    exact w641820 w sc g hR w568790 q₀ hp w474728 (i₀ - kl) (kl + w202795) w717807 w354342 (w437361 g i₀ kl w202795 α) m hmn hst w399561 hon
      hsupp N w419551 (Q α.2) (w314142 α.2) (w757490 α.2) (J α) B₀ X₀ hu
  have w772130 := w920300.w125510.w238654 w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) w346592
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : w536022 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, w345773, w877402]
  rw [hV] at w772130
  have w237077 := w920300.v476208.w037057 w.A w015004 ι ha w741467 ha₂ w238949 w579870 w772130
  have w631577 : (w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y X = w831599 X (a ⊞₂ w851296 w.A.tow058570 B') := by
    unfold w518276
    rw [w920300.w889322.w636330 _ B' X hU]
    simp only [v477383.w062687, v477383.v663963, w889322.v663963, one_smul]
    rfl
  rw [w631577, dist_comm]
  refine w237077.2.2.trans ?_
  have hΘ := hS.w076532
  have w463283 : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (w536022 κ m) : ℝ) = κ * (m + 1) := by
      simp [w536022, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.w823281
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.w340158) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (w175595 + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.w241964
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have w911673 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have w252779 : H B' ≤ sc.T ^ 2 := by
    rw [w369767.H hB']
    have hc : (Fintype.card (w231710 (κ := κ) Q) : ℝ) = ∏ α : w536022 κ m, (Q α.2 : ℝ) := by
      simp [w231710, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : w536022 κ m, Real.log (Q α.2) ≤ ∑ _α : w536022 κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => w757490 α.2
      _ = (Fintype.card (w536022 κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have w506224 : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ w857782 (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ w404670.le (by linarith) _
  have w239805 : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have w904120 : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.w350050.2.2
      have w739633 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg w404670.le, w739633] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ w404670]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := w904120
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ w404670.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.w126749.le w404670.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have w390316 : 0 < w223642 := by linarith
  have hy0 : ∀ α : w536022 κ m, 0 ≤ w223642 / (Q α.2 : ℝ) := fun α => div_nonneg w390316.le (Nat.cast_nonneg _)
  have hy : ∀ α : w536022 κ m, w223642 / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := w920300.w125510.w029725 (fun α : w536022 κ m => w223642 / (Q α.2 : ℝ)) w789912 sc'.w126749.le w506224 sc'.w282656.le w239805 hy0 hy
    w463283 w252779
  exact hfin

end w920300.Filter
