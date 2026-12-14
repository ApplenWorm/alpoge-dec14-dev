module
public import P.M03453
public import P.M69434
public import P.M53616
public import P.M65739
public import P.M72227
public import P.M02800
public import P.M48431
public import P.M97304
public import P.M07945
public import P.M59365
public import P.M01645
public import P.M16394
public import P.M30268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

private theorem w511421 {T a b c : ℝ} (hT : 1 ≤ T) (h : a + b ≤ c) : T ^ a * T ^ b ≤ T ^ c := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hT h

def w996375 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ w397086 : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁] [NeZero w397086],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ →
    sc.T ^ C * w397086 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log w397086 → w683295 ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 ((w772776 (β := β) h η k₀ x).w321324 h η),
      ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
        ∀ (v : Fin 3) (B' : w131897 → w502244.Box fun _ : w386538 Φ β r => Q) (Z : w131897 → w502244.Box fun _ : w386538 Φ β r => w397086),
          w369767 (fun o => (B' o, Z o)) →
            w530770 ((w803705 (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y (fun o => w961946 (B' o) (Z o))) (w851296 w.A.tow058570 B') ≤ C * w648824.v670591 sc 6 ^ 2 * (Fintype.card (w386538 Φ β r) : ℝ)

theorem w099180 : w996375 := by
  obtain ⟨w067778, hK⟩ := w137839.w675028
  refine ⟨w067778, 10, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ w397086 _ _ _ _ hN hR w556976 w468123 w103354 w538395 w941798 w926128 w813511
    w295665 w824960 w650353 J w109593 w977047 v B' Z w182151
  classical
  have w213914 : w369767 B' := ((w250976 (E := B') (E' := Z)).1 w182151).1
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hM : Fintype.card (w386538 Φ β r) = 0 := Fintype.card_eq_zero
    have hH : H B' = 0 := by
      rw [w293663 w213914, Fintype.card_pi]
      simp
    have h2 : w225675 (w851296 w.A.tow058570 B') ^ 2 = H B' := w761826 w213914.1
    rw [hH] at h2
    have hn : dist (w851296 w.A.tow058570 B') 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 h2
    rw [dist_eq_zero.1 hn, w087532, hM]
    simp
  have w890153 : w648824.w841544 sc := hR.env.w350050
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := w890153.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w798747
  have w630199 : (1000 : ℝ) ≤ sc.T := by
    refine le_trans ?_ w798747
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have w838088 : (4 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 243).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) w798747
  clear w798747
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w463283 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.w219237
  have hM1 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by exact_mod_cast Fintype.card_pos
  have w646646 : (0 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by linarith
  have w307765 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have w531548 : (0 : ℝ) < w397086 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w397086)
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w714690 : (Q : ℝ) ≤ w272274 := by
    have h4 : (1 : ℝ) ≤ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 := by
      have ha : (1 : ℝ) ≤ 4 ^ w021946 β r := one_le_pow₀ (by norm_num)
      have hb : (1 : ℝ) ≤ (w021946 β r : ℝ) + 1 := by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) w957931
    calc (Q : ℝ) = 1 * Q := by ring
      _ ≤ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h4 w307765.le
      _ ≤ w272274 := w556976
  have w122910 : (w397086 : ℝ) * sc.T ^ 10 ≤ Q := by
    have e : sc.T ^ (10 : ℝ) = sc.T ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast sc.T 10
    have h : sc.T ^ (10 : ℝ) * w397086 ≤ Q := w103354
    rw [e] at h
    rw [mul_comm]
    exact h
  have w709788 : (w397086 : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right w531548.le w957931) w122910
  have w522455 : Real.log w272274 ≤ sc.T ^ (1 / 1000 : ℝ) := w926128.trans hR.w716809
  have w127002 : Real.log Q ≤ US := (Real.log_le_log w307765 w714690).trans w926128
  have w119461 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := w127002.trans hR.w716809
  have w780864 : Real.log w397086 ≤ US := (Real.log_le_log w531548 w709788).trans w127002
  have w823810 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have w492727 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · nlinarith [mul_nonneg hY (by nlinarith : (0 : ℝ) ≤ sc.T ^ 2 - sc.T)]
    · nlinarith [mul_neg_of_neg_of_pos hY w404670, mul_pos sc.w282656 w307765]
  set ρ : ℝ≥0 := (w288658 β r : ℝ≥0) with w782590
  have w653026 : (1 : ℝ) ≤ (ρ : ℝ) := by
    have : 1 ≤ w288658 β r := by have := hN.w879364; unfold w288658; omega
    rw [w782590]
    exact_mod_cast this
  have w401770 : (0 : ℝ) < (ρ : ℝ) := by linarith
  obtain ⟨w196975, w639965⟩ := hK hN (hR.mono le_rfl) w941798 w926128 J
  have hsup := hR.w746093 (w595104 η r k₀) (w584014 η r k₀)
  obtain ⟨Js⟩ := hsup.1 Q w824960 w127002
  obtain ⟨w724875, -⟩ := hsup.2 w397086 w295665 w780864
  have w573381 : ∀ u : ℤ, (some (w592841 v) : v617641) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : w592841 v = u := Option.some.inj hu
    subst hu'
    fin_cases v <;> simp [w592841]
  have w313956 : ((w021946 β r : ℕ) : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (w512535.w026457 (Φ := Φ) hN).2.trans w463283
  have w853793 : ∀ _ _ : w386538 Φ β r, (3 : ℝ) ^ w021946 β r * (w021946 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ w272274 := by
    intro _ _
    have w341115 : (3 : ℝ) ^ w021946 β r ≤ 4 ^ w021946 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpos : 0 ≤ ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_right w341115 hpos]
  have w800729 := v173046.w671825 (w := w) (Φ := Φ × Fin (r + 1)) (r := w021946 β r)
    (Q := fun _ => w272274) (Q' := fun _ => Q) (g := fun x => w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) w890153
    (some (w592841 v)) w573381 (2 * r : ℝ≥0) w313956 w196975 (fun x => (w196975 x).w321324) (fun x => (w196975 x).le_one) w853793
    (fun _ => w492727) (fun _ => w522455) w463283
  have w513159 : ∀ P ∈ sc.ω.S, ∀ h7 : 7 ≤ (P : ℕ), ∀ E : w131897 → w386538 Φ β r → ZMod ((P : ℕ) ^ sc.n), w369767 E →
      w530770 (v173046.w720366 (w := w) P sc.n (v173046.w040076 (2 * r : ℝ≥0)
               (fun x : w386538 Φ β r => w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) E (some (w592841 v)))
               (w851296 (w.core P).W' B') ≤
        (ρ : ℝ) * w530770 (Cone.v896483 (w.sys P h7) sc.n (fun _ => (w595104 η r k₀).w321324 h η) E)
          (w851296 (w.core P).W' B') + 0 * w225675 (w851296 (w.core P).W' B') := by
    intro P _ h7 E hE
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    have hle : ∀ (φ : Φ × Fin (r + 1)) (i : Fin (w021946 β r + 1)) m μ,
        v173046.w040076 (2 * r : ℝ≥0) (fun x : w386538 Φ β r => w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ ≤
          (ρ • (w595104 η r k₀).w321324 h η) m μ := by
      intro φ i m μ
      have e1 := (w137839.w409536 hN hN.w879364 (φ.2 : ℕ)).1
      have e2 := (w137839.w409536 hN hN.w879364 (φ.2 : ℕ)).2
      have e : v173046.w040076 (2 * r : ℝ≥0)
          (fun x : w386538 Φ β r => w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ i m μ =
          ρ * (w137839 h η β r k₀ (v599355.w929785 r η k₀ (φ.2 : ℕ)) (i : ℕ)).w321324 h η m μ := by
        rw [show v173046.w040076 (2 * r : ℝ≥0) (fun x : w386538 Φ β r => w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)) φ =
          v173046.w040076 (Φ := Unit) (r := w021946 β r) (2 * r : ℝ≥0)
            (fun b => w137839.w763547 h η β r k₀ (φ.2 : ℕ) (b.2 : ℕ)) () from rfl, e1, e2]
        rfl
      rw [e]
      show ρ * _ ≤ ρ * _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [w189047.w321324]
      split_ifs
      · exact w755627 hN.w721048 hN.w879364 hN.w890138 (φ, i) m _
      · exact le_rfl
    have w266278 := w251024 (w := w) P h7 sc.n
      (v173046.w040076 (2 * r : ℝ≥0) (fun x : w386538 Φ β r => w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (fun φ i => w849085.smul (w196975 (φ, i)).w321324 _) (Js.w321324.smul ρ) hle hE (w592841 v) w213914.1
    have hm : Cone.v896483 (w.sys P h7) sc.n (fun _ => ρ • (w595104 η r k₀).w321324 h η) E =
        ρ • Cone.v896483 (w.sys P h7) sc.n (fun _ => (w595104 η r k₀).w321324 h η) E :=
      Cone.w273869 (w.sys P h7) (fun _ => Js.w321324) ρ hE
    rw [hm, w126598] at w266278
    linarith
  have w199527 : 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; exact Real.rpow_nonneg w404670.le _
  have w565682 : w648824.v670591 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold w648824.v670591; congr 1; norm_num
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 243 : ℝ) := by
    have h1 : (4 : ℝ) ^ ((243 : ℕ) : ℝ) ≤ sc.T := by
      rw [Real.rpow_natCast]
      exact w838088
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 243)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have w915923 : w648824.v670591 sc 5 ≤ 1 / 4 := by
    rw [w565682, Real.rpow_neg w404670.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hD := w012809.w843835 (w := w) w890153 w463283 (fun _ : w386538 Φ β r => Js) w724875 w122910 w119461 w538395
    w800729 w199527 w915923 (by positivity : (0 : ℝ) ≤ (ρ : ℝ)) le_rfl w182151 w513159
  set X : w131897 → w502244.Box (fun _ : w386538 Φ β r => Q) := fun o => w961946 (B' o) (Z o) with w836095
  have hX : w369767 X := w027765.w686590 w182151 (fun z α => ((z α).val : ZMod Q))
  set ξ := v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0) (v173046.w782227 (2 * r : ℝ≥0) w196975)
    with hξ
  have w752278 : w623087 (w803705 (β := β) (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)) (ξ.smul ρ⁻¹)
      ((ρ⁻¹ : ℝ≥0) * ((w288658 β r : ℝ) * w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)))) :=
    w623087.smul _ (v173046.w074270 _ _ w639965)
  have hd := w752278 X hX
  set F := w851296 w.A.tow058570 B' with hF
  have hn2 : w225675 F ^ 2 = H B' := w761826 w213914.1
  have hH : H B' = Fintype.card (w386538 Φ β r) * Real.log Q := by
    rw [w293663 w213914, Fintype.card_pi, Finset.prod_const, ZMod.card, Finset.card_univ, Nat.cast_pow,
      Real.log_pow]
  have w484146 : w225675 F = Real.sqrt (Fintype.card (w386538 Φ β r) * Real.log Q) := by
    rw [← hH, ← hn2, Real.sqrt_sq (w603083 _)]
  have L := w903466.w000746 F ((w803705 (β := β) (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X)
    ((ξ.smul ρ⁻¹).Y X)
  rw [w903466.w044525 F, w903466.w044525 F] at L
  have L' := sub_le_iff_le_add'.mp L
  have hx₁ : w530770 ((ξ.smul ρ⁻¹).Y X) F = ((ρ⁻¹ : ℝ≥0) : ℝ) * w530770 (ξ.Y X) F := w126598 _ _ _
  have hρr : ((ρ : ℝ≥0) : ℝ) = (w288658 β r : ℝ) := by rw [w782590]; simp
  have hdist : dist ((w803705 (β := β) (some (w592841 v)) Q (w889322.v361912 fun x => (J x).tow223076.tow889322)).Y X)
      ((ξ.smul ρ⁻¹).Y X) ≤ w648824.v670591 sc 1 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
    refine hd.trans (le_of_eq ?_)
    have hr0 : (w288658 β r : ℝ) ≠ 0 := by rw [← hρr]; linarith
    rw [NNReal.coe_inv, hρr]
    field_simp
  set S := Real.sqrt (Fintype.card (w386538 Φ β r) * Real.log Q) with w677583
  set M : ℝ := (Fintype.card (w386538 Φ β r) : ℝ) with w357003
  set u := sc.T ^ (1 / 2000 : ℝ) with hu
  clear_value S
  clear_value M u
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg w404670.le _
  have hu2 : u ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w630804 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt w646646
  have w631381 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have w657484 : 1 ≤ Real.sqrt M := by
    have h := Real.sqrt_le_sqrt hM1
    rwa [Real.sqrt_one] at h
  have w139706 : Real.sqrt M ≤ M := by
    calc Real.sqrt M = Real.sqrt M * 1 := by ring
      _ ≤ Real.sqrt M * Real.sqrt M := mul_le_mul_of_nonneg_left w657484 w631381
      _ = M := w630804
  have hS0 : 0 ≤ S := by rw [w677583]; exact Real.sqrt_nonneg _
  have w886785 : S ≤ Real.sqrt M * u := by
    rw [w677583, ← Real.sqrt_sq hu0, ← Real.sqrt_mul w646646]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (w119461.trans_eq hu2.symm) w646646)
  have w952345 : w648824.v670591 sc 6 ^ 2 = sc.T ^ (-(2 / 729 : ℝ)) := by
    unfold w648824.v670591
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    congr 1
    norm_num
  have w468797 : 0 ≤ w648824.v670591 sc 6 ^ 2 := sq_nonneg _
  have f2 : w648824.v670591 sc 5 * u ≤ w648824.v670591 sc 6 ^ 2 := by
    rw [w565682, hu, w952345]; exact w511421 w857782 (by norm_num)
  have w207706 : u ≤ w648824.v670591 sc 6 ^ 2 * sc.T := by
    rw [hu, w952345]
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (-(2 / 729 : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T ^ (-(2 / 729 : ℝ)) * sc.T := by rw [Real.rpow_add w404670, Real.rpow_one]
  have w400209 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold w648824.v670591; congr 1; norm_num
  have w087074 : 0 ≤ w648824.v670591 sc 1 := by rw [w400209]; exact Real.rpow_nonneg w404670.le _
  have w816711 : w648824.v670591 sc 1 * u ≤ w648824.v670591 sc 6 ^ 2 := by
    rw [w400209, hu, w952345]; exact w511421 w857782 (by norm_num)
  have w337210 : 1000 * sc.e * sc.T ≤ w648824.v670591 sc 6 ^ 2 := by
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := w890153.2.2
    have h0 : 1000 * sc.e ≤ sc.T * sc.T ^ (-20 : ℝ) := mul_le_mul w630199 he sc.w126749.le w404670.le
    have h1 : 1000 * sc.e * sc.T ≤ sc.T * sc.T ^ (-20 : ℝ) * sc.T := mul_le_mul_of_nonneg_right h0 w404670.le
    have h2 : sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-18 : ℝ) := by
      rw [show sc.T * sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) * sc.T ^ (1 : ℝ) by
        rw [Real.rpow_one], ← Real.rpow_add w404670, ← Real.rpow_add w404670]
      norm_num
    rw [w952345]
    exact h1.trans (h2.le.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)))
  have a1 : ((ρ⁻¹ : ℝ≥0) : ℝ) * (w648824.v670591 sc 5 * S) ≤ w648824.v670591 sc 6 ^ 2 * M := by
    have hri : ((ρ⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv]; exact inv_le_one_of_one_le₀ w653026
    have w810668 : 0 ≤ w648824.v670591 sc 5 * S := mul_nonneg w199527 hS0
    have c1 := mul_le_mul_of_nonneg_right hri w810668
    have w747348 := mul_le_mul_of_nonneg_left w886785 w199527
    have w583709 : Real.sqrt M * (w648824.v670591 sc 5 * u) ≤ Real.sqrt M * w648824.v670591 sc 6 ^ 2 :=
      mul_le_mul_of_nonneg_left f2 w631381
    have w462446 : Real.sqrt M * w648824.v670591 sc 6 ^ 2 ≤ M * w648824.v670591 sc 6 ^ 2 := mul_le_mul_of_nonneg_right w139706 w468797
    linarith
  have a2 : Real.sqrt M / sc.T * S ≤ w648824.v670591 sc 6 ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_le_iff₀ w404670]
    have w747348 := mul_le_mul_of_nonneg_left w886785 w631381
    have w583709 : Real.sqrt M * (Real.sqrt M * u) = M * u := by rw [← mul_assoc, w630804]
    have c := mul_le_mul_of_nonneg_left w207706 w646646
    linarith
  have a3 : 1000 * sc.e * sc.T * M ≤ w648824.v670591 sc 6 ^ 2 * M := mul_le_mul_of_nonneg_right w337210 w646646
  have w560602 : S * (w648824.v670591 sc 1 * Real.sqrt M) ≤ w648824.v670591 sc 6 ^ 2 * M := by
    have w747348 : S * (w648824.v670591 sc 1 * Real.sqrt M) ≤ Real.sqrt M * u * (w648824.v670591 sc 1 * Real.sqrt M) :=
      mul_le_mul_of_nonneg_right w886785 (mul_nonneg w087074 w631381)
    have w583709 : Real.sqrt M * u * (w648824.v670591 sc 1 * Real.sqrt M) = M * (w648824.v670591 sc 1 * u) := by
      linear_combination (u * w648824.v670591 sc 1) * w630804
    have c := mul_le_mul_of_nonneg_left w816711 w646646
    linarith
  have w244455 : ((ρ⁻¹ : ℝ≥0) : ℝ) * w530770 (ξ.Y X) F ≤
      ((ρ⁻¹ : ℝ≥0) : ℝ) * (w648824.v670591 sc 5 * S) + Real.sqrt M / sc.T * S + 1000 * sc.e * sc.T * M := by
    have h := mul_le_mul_of_nonneg_left hD (NNReal.coe_nonneg (ρ⁻¹))
    have hr : ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ) = 1 := by rw [NNReal.coe_inv]; exact inv_mul_cancel₀ w401770.ne'
    calc ((ρ⁻¹ : ℝ≥0) : ℝ) * w530770 (ξ.Y X) F ≤ _ := h
      _ = ((ρ⁻¹ : ℝ≥0) : ℝ) * (w648824.v670591 sc 5 * S) + (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (Real.sqrt M / sc.T * S) +
          (((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ : ℝ)) * (1000 * sc.e * sc.T * M) := by ring
      _ = _ := by rw [hr]; ring
  have w424745 := mul_le_mul_of_nonneg_left hdist (w603083 F)
  rw [w484146] at w424745 L'
  rw [hx₁] at L'
  have hpos := mul_nonneg w468797 w646646
  linarith

end w920300.v468098.w990366
