module

public import P.M17219

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383 w920300.w648824 w920300.w502244

set_option maxHeartbeats 800000 in
theorem w892322 (hS : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ w480636 : ℝ}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.w342685 a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.w342685 a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    v477383.w142918 S S₁ w480636 → w480636 ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.w342685 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : v568754 w sc h η (w716736 A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : w131897 → Box q), w369767 X₀ → ∀ (w882505 : Fin k → w.A.M.F) (hz : ∀ v, w904492.w327685 (w882505 v) R'),
      (∀ v, dist (w882505 v) (t • (e.v049779 (ν v) s.y).Y X₀) ≤ t * (o + 3 * w480636) + 4) →
      (∀ v, w225675 (w882505 v) ≤ t * (Real.sqrt (v307400.w249205 sc.n (w858600 h η (w716736 A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        w225675 ((w480057 hH.inj w882505 R' hz).v565840.v892529 ((1 : ℚ), 0)) := by
  obtain ⟨w151872, hI⟩ := w706686 hS
  refine ⟨w151872 + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 w827438 w216572 w358204 w839231 e f A q iq a w739240 k ν Hn J ϖ lam t D R o ε S S₁ w480636
    hH w556666 w421401 hSup hlo w908310 hqz w922698 w229801 w394628 w906441 w199998 w772260 w227885 hδr hRS w247499 w868476 w582329 hM1 w167635 w116903 ho hε0 w316566
    w055263 w783296 w062544 hU s R' w313588 w062886 X₀ w640087 w882505 hzI w775185
  classical
  have hT : w648824.w841544 sc := hH.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ w857782 (by omega)
  have ht : sc.T ≤ (t : ℝ) := w236722.trans w421401
  have w846707 : (0 : ℝ) < t := by linarith
  have w842969 : (0 : ℝ≥0) < t := by exact_mod_cast w846707
  have w532320 : 0 < k := by have := hH.w354613; omega
  have w844882 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have w630804 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt w844882
  have w232626 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with w344415
  have w822251 : 0 ≤ s2 := by positivity
  have w181504 : s2 ^ 2 = sc.T⁻¹ := by
    rw [w344415, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num [Real.rpow_neg_one]
  have w715732 : 100 * s2 ≤ o₁ sc := w217180.w017611 hT
  have w456712 : 0 ≤ o₁ sc := by unfold o₁ w648824.v670591; positivity
  have w380575 : o₁ sc ≤ 1 := by
    unfold o₁ w648824.v670591; exact Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w910679 : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt w380575
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt w456712).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := w061547 hT le_rfl
  have w510653 : 0 ≤ sc.T⁻¹ := by positivity
  have w132991 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ w404670 ht
  have w280432 : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have w654578 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ w846707.ne'
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) w922698) w229801
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w638541 : (Fintype.card σ : ℝ) ≤ sc.T := w463283.trans w910656
  have w820940 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, w232626, w181504, ← div_eq_mul_inv, div_le_one w404670]; exact w638541
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have w324154 : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, w232626, w181504]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) w822251) w820940
  have w092456 := w217180.w376071 hH.w144903 hH.w788387 hH.w230822
  have hPl := w217180.w207029 e
  have w646323 : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have w116509 := fun v => w217180.w727861 hH ht w844882 ho hδr s X₀ w640087 w882505 w775185 v
  have w152520 := hH.nodes ⟨0, w532320⟩
  set wi : ℤ := ν ⟨0, w532320⟩ with hwi
  have w447208 : 0 ≤ wi := by have := w152520.1; omega
  have w086480 : (wi : ℝ) ≤ Hn := w152520.2
  have w220145 : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast w152520.1) w086480
  have w462405 : w206157 a ν Hn wi := ⟨w447208, w086480, fun v => w167635 _ v⟩
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) w556666.w935568
  have w646872 : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le w420040 w857782) (by omega)) w556666.w919198
  have w743664 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left w404670.le w420040) w646872
  have w739744 : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) w857782) w646872
  have w449538 : (t : ℝ) ≤ sc.G := hH.w318159.trans w739744
  have w833019 : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) w743664
  have w626430 : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) w833019 3
  have w534712 : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left w626430 (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have w996684 : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have w398006 : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have w943129 : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one w996684]
  have w226323 : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have w911673 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right w449538 (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have w352159 : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have w376869 : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right w833019 (by positivity)
    linarith
  have w754747 : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ w846707]; linarith
  have w836183 : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have w134156 : (3 : ℝ) ≤ Θ := w836183.trans w556666.w943696
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) w556666.w412723
  have w055786 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (w217180.w814282 w844882).trans w638541
  have w736648 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le w844882 w922698
  have w061202 : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (w217180.w814282 w736648).trans (w229801.trans w910656)
  have w840191 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have w253493 : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at w199998
  have w619423 : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul w671688 w055786 (Real.sqrt_nonneg _) w404670.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul w061202 (w582329.trans w671688) w840191 w404670.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul w743664 w743664 w404670.le (by linarith)
    have w560602 : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have w012105 : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left w619423 w846707.le
    linarith
  have w018080 : R' ≤ R'' := by exact_mod_cast w012105

  have w307251 : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ w846707]; linarith
  have hyR : ∀ v, w790130 (e.v049779 (ν v) s.y) ((R' : ℝ) / t) (o + 3 * w480636) := fun v =>
    w920300.v468098.w963775.w186290 (w325189 (w841605 e (ν v) w227885 (fun α => (hqz α).2.1) w922698 w247499 hRS w868476 s.rat)) w307251
  set o' : ℝ := o + 3 * w480636 + (Fintype.card σ + 3) / sc.T with ho'
  have w839262 : o + 3 * w480636 ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                            linarith
  have w807230 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) w227885.w890057
  have w522544 : 0 ≤ w480636 := le_trans (by positivity) w227885.w458423
  have w276721 : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, w790130 (e.v049779 (ν v) s.y) ((R' : ℝ) / t) o' := fun v => w217180.w622097 (hyR v) w839262
  have w967377 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have w747348 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (w638541.trans w743664) (by linarith)
    have w583709 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (w055786.trans w743664) ((by linarith [Real.log_le_sub_one_of_pos w404670] : Real.log sc.T ≤ sc.T).trans w743664)
        w565757 (by linarith)
    have w560602 : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, w790130 (e.v049779 (ν v) (w889322.v361912 fun α => (s.ζ α).tow889322)) ((R'' : ℝ) / t) o' := fun v =>
    w217180.w622097 (w920300.v468098.w963775.w186290 (w638687 e s.ζ s.good (ν v) hT w463283) w967377) w276721
  obtain ⟨X, hX, -⟩ := w264918 (Box (e.w342685 a q)) w640087.1
  have w452441 := w762090 hH.inj hH.w117456 wi w532320 w462405.2.2 w842969 w018080 hy hy' s.w305471 X hX
  have hcell : ∀ α, ∃ ζ : w551197 w sc (e.w342685 a q α) ((w352927 e h η lam A f α).w321324 h η), w648824.w464626 ζ := by
    intro α
    refine (hSup _ (w904072 hH α)).2 (e.w342685 a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := w062544 α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg w220145
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have w906234 : (w151872 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : w151872 + 1 ≤ c)
  have w785951 : (w151872 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) w565757
  have w403134 : ∀ α, zc + w151872 * Real.log sc.T ≤ Real.log (q α) ∧ zc + w151872 * Real.log sc.T ≤ Real.log (e.w342685 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.w342685 a q α) ≤ z := by
    intro α
    have w190203 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have w037347 : (0 : ℝ) < e.w342685 a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.w342685 a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) w190203.ne']
      exact Real.log_le_log w037347 (by exact_mod_cast w217180.w359228 e hH.w256299 q α)
    have w667311 : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, w836183]
    have h1 := (hqz α).1
    have h2 : ((w151872 : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right w906234 w565757
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have w456636 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + w151872 * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + w151872 * Real.log sc.T ≤ Real.log (e.w342685 a q α) := fun α =>
    ⟨by linarith [(w055263 α).1], by linarith [(w055263 α).2]⟩
  have w572729 : ∀ α, 20 * Θ + w151872 * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [w062544 α]
  have w179155 : sc.T ^ w151872 ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ w857782 (by omega)) w421401
  have w653040 : w579524 w151872 Θ sc h η (Fintype.card σ) := w579524.mono (by omega) w556666
  have hId := hI hH w653040 w179155 w394628 hSup w462405 w398006 w226323 w403134 w229801 hlo w908310 w456636 w783296 w572729 hU hM1 s.ζ ζ' s.good hζ' X hX

  have w896916 : v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f)) =
      ∑ α, w081091 sc.n ((w352927 e h η lam A f α).w321324 h η) ((w352927 e h η lam A f α).w321324 h η) := rfl
  have w895834 : Real.sqrt (v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f))) ≤
      w225675 ((w889322.v361912 fun α => (ζ' α).tow889322).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (w217180.w912893 hζ' hX)).1
    apply w217180.w568025 (w603083 _) (by positivity)
    rw [mul_pow, w232626, w181504, w896916]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with w408637
  have w350689 : 1 ≤ a := hH.w117456.1
  have w660000 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [w408637] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have w188591 : w225675 ((e.w066707 hH.inj wi t R' hH.w117456 s.y).Y X) ≤
      w225675 ((w482450 hH.inj pt t R' (fun v => e.v049779 (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    w920300.w502244.w048479.w505432 hH.w117456 hH.w256299 w447208 w086480 w220145 hH.w144903 hH.w938749 hH.w788387
    hH.w230822 hH.inj t R' s.y X hX
  have w559697 := w414997 (w482450 hH.inj pt t R' (fun v => e.v049779 (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (w723595 (e.w142416 hH.w117456 wi) X hX) w640087
  have w539097 : ((k : ℝ) * t) * w225675 ((w482450 hH.inj pt t R' (fun v => e.v049779 (ν v) s.y)).Y X₀) ≤
      w225675 ((w143472 hH.inj t R' (fun v => e.v049779 (ν v) s.y) X₀).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * w225675 (((k : ℝ≥0) * t)⁻¹ •
      ((w143472 hH.inj t R' (fun v => e.v049779 (ν v) s.y) X₀).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048) ≤ _
    rw [w889675]
    have w666504 : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ w666504, one_mul]
    exact w560912.w257955 (w280452 w.A) _
  have w220495 : ∀ v, dist (w882505 v) (w904492.w381057 R' (t • (e.v049779 (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * w480636)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ w640087
    have h1 := w920300.w121671.w477555.w704575 w842969 hu hdu
    have h2 := w775185 v
    linarith [dist_triangle (w882505 v) (t • (e.v049779 (ν v) s.y).Y X₀) (w904492.w381057 R' (t • (e.v049779 (ν v) s.y).Y X₀))]
  have hdist : dist ((w480057 hH.inj w882505 R' hzI).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((w143472 hH.inj t R' (fun v => e.v049779 (ν v) s.y) X₀).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (w882505 v) (w904492.w381057 R' (t • (e.v049779 (ν v) s.y).Y X₀)) :=
    w904492.w477901 (w480057 hH.inj w882505 R' hzI) (w143472 hH.inj t R' (fun v => e.v049779 (ν v) s.y) X₀) rfl _ w660000
  have hsum : ∑ v, dist (w882505 v) (w904492.w381057 R' (t • (e.v049779 (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * w480636)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => w220495 v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : w225675 ((w480057 hH.inj w882505 R' hzI).v565840.v892529 ((1 : ℚ), 0)) =
      w225675 ((w480057 hH.inj w882505 R' hzI).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(w480057 hH.inj w882505 R' hzI).v565840.w693819 (p := ((1 : ℚ), 0)) (by simp),
      (w480057 hH.inj w882505 R' hzI).v565840.w693819 (p := ((pt.1 : ℚ), (pt.2 : ℚ))) w660000]
  have w423081 := w217180.w491613 ((w143472 hH.inj t R' (fun v => e.v049779 (ν v) s.y) X₀).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((w480057 hH.inj w882505 R' hzI).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at w423081
  have hc1 := w217180.w491613 ((e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X)
    ((e.w066707 hH.inj wi t R' hH.w117456 s.y).Y X)
  rw [dist_comm] at hc1
  have w009678 := w217180.w491613 ((w889322.v361912 fun α => (ζ' α).tow889322).Y X)
    ((e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (s.ζ α).tow889322)).Y X)
  rw [dist_comm] at w009678

  have w307765 : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.w890138.le _
    positivity
  have w631381 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right w646323 hH.w230822
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left w092456 w631381
  have w270089 : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left w510653 w844882
  have w207706 : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have w816711 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) w631381
  have w337210 : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left w910679 w631381
  have w182488 : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) w630804
  have w544219 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg w631381 (Real.rpow_nonneg hH.w890138.le _)
  have w731313 : (1 : ℝ) ≤ Θ ^ w151872 := one_le_pow₀ (by linarith)
  have w075745 : Θ ^ w151872 + 2 ≤ Θ ^ (w151872 + 2) := by
    have w295381 : 9 ≤ Θ ^ 2 := by have := mul_le_mul w134156 w134156 (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left w295381 (by linarith : (0 : ℝ) ≤ Θ ^ w151872)
    rw [pow_add]; linarith
  have w769193 := mul_le_mul_of_nonneg_right w075745 w307765
  have w287759 : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have w152383 := w452441
  have hId' := hId
  have hC : Real.sqrt (v307400.w249205 sc.n (w858600 h η (w352927 e h η lam A f))) -
      (ε + Θ ^ (w151872 + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      w225675 ((w482450 hH.inj pt t R' (fun v => e.v049779 (ν v) s.y)).Y X₀) - (3 * (o + 3 * w480636) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at w152383
    rw [w287759] at w152383
    rw [w207706] at w152383
    linarith only [w895834, w009678, hId', hc1, w152383, w188591, w559697, f1, f2, w270089, w324154, w816711, w337210, w182488, w544219, w769193, ho, hδr, w132991,
      habs, w715732, w910679, w510653, w822251, w456712]
  have w740422 : 0 ≤ lam := by rw [hH.w193262]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC w740422
  have w591485 : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.w193262]
  have w239942 := w591485 (w225675 ((w482450 hH.inj pt t R' (fun v => e.v049779 (ν v) s.y)).Y X₀))
  have w667311 : lam * (3 * (o + 3 * w480636) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * w480636)) + 5) := by
    rw [hH.w193262]; linear_combination (5 * (k : ℝ)) * w654578
  refine ⟨w116509, ?_⟩
  linarith only [hfin, w239942, w667311, hfeq, w423081, hdist, hsum, w539097]

end w920300.w502244.w767491
