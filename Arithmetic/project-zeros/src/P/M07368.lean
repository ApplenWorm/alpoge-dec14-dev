module

public import P.M17872
public import P.M52190
public import P.M23067
public import P.M59365
public import P.M91135
public import P.M52460
public import P.M12678
public import P.M64863
public import P.M32730
public import P.M23011
public import P.M55906
public import P.M86273
public import P.M08062
public import P.M27824
public import P.M49890
public import P.M85948
public import P.M42848
public import P.M03472

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w069246

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w211284 {σ : Type} {P : σ → w189047} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).v364617 m k₀ k₁) :
    ∀ α j μ, w858600 h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ w713276
  simp only [w858600, w189047.w321324] at w713276
  split_ifs at w713276 with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ w713276
    have w491374 : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos w491374.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp w491374).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl w713276

theorem w410623 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) (Q : σ → ℕ) (α : σ) : e.w342685 1 Q α = Q α := by
  unfold w561867.w342685
  split <;> simp

theorem w409631 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : w561867 Pl w776805 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : w776805) :
    w858600 h η (w352927 e h η lam A f) (e (Sum.inr i)) = w858600 h η (w716736 A f) (e (Sum.inr i)) := by
  funext j μ
  simp [w858600, w352927, w561867.w203862, w189047.w321324]

theorem w146666 {w : w883580.w178017} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : w225675 x ≤ d + w225675 x' := by
  rw [← w648824.w184827.w349651 x, ← w648824.w184827.w349651 x']
  linarith [dist_triangle x x' 0]

theorem w481287 {sc : w816080} (hT : w648824.w841544 sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have w857782 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w216720 : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) w857782
  clear w857782
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) w216720
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) w216720 (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) w216720) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]; ring_nf
  have w846707 : 0 < t := lt_of_lt_of_le w404670 ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) w404670 ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 w404670.le)

theorem w919267 {sc : w816080} (hT : w648824.w841544 sc) : w648824.v670591 sc 4 ≤ o₁ sc := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ w648824.v670591
  exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)

theorem w172902 {sc : w816080} (hT : w648824.w841544 sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * w648824.v670591 sc 1 ≤ o₁ sc := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ w648824.v670591
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg w404670.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add w404670 _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)

theorem w830198 {sc : w816080} (hT : w648824.w841544 sc) {M t : ℝ} (w646646 : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have w313106 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w846707 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ w846707 w404670]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left w313106 (sq_nonneg sc.T)]
    linarith
  exact h1.trans (w481287 hT le_rfl)

theorem w612942 (hS : w883580.w416668) : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → w206157 a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.w342685 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.w342685 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.w342685 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, w551197 w sc (q α) (w858600 h η (w716736 A f) α)), (∀ α, w648824.w464626 (ζ α)) →
      ∀ X : w131897 → Box (e.w342685 a q), w369767 X →
        w225675 ((e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (ζ α).tow889322)).Y X) ≤
          Real.sqrt (∑ α, w081091 sc.n (w858600 h η (w352927 e h η lam A f) α)
            (w858600 h η (w352927 e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨w333408, hW⟩ := w006246.w063615 hS
  obtain ⟨w010438, hB⟩ := w719477.w521839 hS
  obtain ⟨cF, hF⟩ := w961665.w281634
  obtain ⟨w593578, w895930⟩ := w421943.w060892
  obtain ⟨cS, w978939⟩ := w767491.w953845 (w333408 + w010438 + 4)
  refine ⟨cS + 2 * (w333408 + w010438 + 4) + 2 * cF + w593578 + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT w394628
    hSup hP hR1 w043364 _ _ _ _ w055263 w049930 w721523 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (w333408 + w010438 + 4) + 2 * cF + w593578 + 4 with hC
  letI : Fintype w776805 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have w889606 : w648824.w841544 sc := hH.w350050
  have w313106 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) w889606.1
  have w518418 : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) w889606.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have w362398 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w362398
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w362398
  have w819175 : C ≠ 0 := by omega
  have w005232 : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w154330
  have w313674 : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ w362398 hn).trans htT
  have w421401 : sc.T ≤ (t : ℝ) := (le_self_pow₀ w362398 w819175).trans htT
  have w038255 : (1 : ℝ) ≤ t := w362398.trans w421401
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w362398) hE.w935568
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w362398
  have w339637 : h * sc.T ≤ sc.G := (le_self_pow₀ w306346 w819175).trans hE.w919198
  have w743664 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left w404670.le w420040) w339637
  have w417284 : (1 : ℝ) ≤ sc.G := w362398.trans w743664
  have w736210 : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := hE.w219237.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le w362398 (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have w532320 : 0 < k := by have := hH.w354613; omega
  have w220145 : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, w532320⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, w532320⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have w367410 : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.w470813.trans (Real.rpow_le_rpow_of_exponent_le w362398 (by norm_num))
  obtain ⟨wi', w613437⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have w446629 : ∀ v, ν v ≤ wi' := fun v => by rw [w613437]; exact Int.le_floor.2 (hH.nodes v).2
  have w650154 : 1 ≤ wi' := le_trans (hH.nodes ⟨0, w532320⟩).1 (w446629 _)
  have w054108 : (wi' : ℝ) ≤ Hn := by rw [w613437]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have w944985 : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast w650154
    rw [hs]; push_cast; linarith
  have w982772 : w318935 ν (s, 1) := ⟨by simp, fun v => by have := w446629 v; show s - ν v * 1 ≠ 0; omega⟩
  have w133685 : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow w362398 (by norm_num))
    exact_mod_cast this
  have w781808 : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, w307765, w312361, -, w106278, w465659, hCS, w757490, w632068⟩ :=
    w978939 (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (w055263 α).1; have := w005232 cS (by omega); linarith) w049930
      (fun α => by have := w721523 α; have := w005232 cS (by omega); linarith) hUT w220145
  haveI := w307765
  have w370980 : ∀ α, w.w514595 sc (Q α) (w858600 h η (w716736 A f) α) := fun α => Classical.choice (w632068 α)
  have w500325 : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.w318159 w404670.le).trans w339637
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 w736210
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) w736210) w404670.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ w417284 hn
      _ ≤ sc.ω.Λ := hE.w694232
  have w512847 : w369767 fun o => e.ex a wi (X o) := w723595 (e.w142416 hH.w117456 wi) X hX
  have c1 := w048479.w505432 (w := w) hH.w117456 hH.w256299 hP.1 hP.2.1 w220145 hH.w144903 hH.w938749 hH.w788387
    hH.w230822 hH.inj t R'' (w889322.v361912 fun α => (ζ α).tow889322) X hX
  have w495220 : w318935 ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := w605890.w025055 hH.inj w495220 w982772 t R''
    (fun v => e.v049779 (ν v) (w889322.v361912 fun α => (ζ α).tow889322)) (fun o => e.ex a wi (X o)) w512847
  have w752278 : ∀ v, w623087 (e.v049779 (ν v) (w889322.v361912 fun α => (ζ α).tow889322))
      (v307400.w828377 e (fun α => (w370980 α).tow223076.tow889322) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (w333408 + w010438 + 4) (by omega) w sc g w106278 w465659 e _ m 0 k₁.toNat 5 q Q _ hCS w370980 ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 w781808 hH.w144903 hH.w938749 hH.w788387 hH.w230822
  have w915672 := w069246.w146666 (v477383.w623087.w482450 hH.inj w982772 w532320 hH.w162176 R'' w752278 _ w512847)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := w541013.w200861.w009327 (Θ := Box Q) (fun o => e.ex a wi (X o)) w512847
  have w182151 : w369767 (v908891 B' fun o => e.ex a wi (X o)) := w188164.w160262 hB'
  have w905775 := hB (w333408 + w010438 + 4) (by omega) w sc g w106278 w465659 e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (w211284 (by linarith) hH.w890138 hH.w274595 hH.ratio hH.ok) le_rfl (by linarith) w370980 ν hH.inj hH.w354613 w367410
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (w313674 _ (by omega)) hH.w318159 (by rw [← hH.w193262]; linarith [hH.w571296]) (w500325 _ (by omega)) R'' hR1 w043364
    s w982772 (by rw [abs_le]; constructor <;> linarith) B' _ w182151
  have w347133 : e.w077896 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.w342685 1 Q α) := fun α => ⟨by rw [w410623]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.w342685 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := w541013.w200861.w009327 (Θ := Box (e.w342685 1 Q)) X hX
  have hX' : w369767 V := w723595 v477383.w650351 (fun o => (X o, V o)) hV
  have J' : ∀ α, w.w514595 sc (e.w342685 1 Q α) (w858600 h η (w352927 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (w904072 hH α)).1 (e.w342685 1 Q α) (by rw [w410623]; exact (w757490 α).1)
      (by rw [w410623]; linarith [(w757490 α).2.1]))
  have w757713 : ∀ π, w.w514595 sc (Q (e.lo π)) (w858600 h η (w352927 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (w904072 hH (e.lo π))).1 (Q (e.lo π)) (w757490 _).1
      (by linarith [(w757490 (e.lo π)).2.1]))
  have w119855 : v724991 sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with w117456 := ⟨le_rfl, fun _ => one_dvd _⟩, w256299 := by norm_num }
  have hP1 : w206157 1 ν Hn wi' := ⟨by omega, w054108, fun v => by have := w446629 v; push_cast; omega⟩
  have hprime := w895930 (w := w) w119855 (hE.mono (by omega)) w394628 (w313674 w593578 (by omega)) hP1
  have w813904 : sc.T ^ 4 ≤ (g.β * sc.T) ^ (w333408 + w010438 + 4) := by
    rw [w312361]
    exact (pow_le_pow_right₀ w362398 (by omega)).trans
      (pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w420040) _)
  have w476212 : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.w833329 π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (w333408 + w010438 + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul w781808 w813904 (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have w296263 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have w449538 : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) w417284
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have w616420 : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (w313106.trans w743664)).trans
        (le_self_pow₀ w417284 (by norm_num))
    have w122810 : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left w616420 (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (w463283.trans w743664)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA w736210
      _ ≤ t * sc.G ^ 5 := w122810
      _ ≤ R'' := by linarith
  have w581550 := hF (w := w) e w347133 (by norm_num) w889606 hE.w219237 hH.inj hH.w354613 w367410 hH.nodes wi' (by omega) w054108
    (fun v => by have := w446629 v; push_cast; omega) hH.w685156 w476212 t (by exact_mod_cast w038255) (w500325 cF (by omega))
    R'' w296263 (st := w858600 h η (w716736 A f)) (st' := w858600 h η (w352927 e h η lam A f))
    (w409631 e h η lam A f) w370980 J' w757713 (Θ * Real.sqrt η / 2) hprime
    (hE.w174030.trans (inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w362398 (by omega))))
  have w144299 := w581550 V hX'
  have w180136 : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [w180136] at w144299
  have w254445 : dist ((w482450 hH.inj (s, 1) t R'' fun v => v307400.w479061 e (fun α => (w370980 α).tow223076.tow889322) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((w151795.w655110 e w347133 (fun α => (J' α).tow223076.tow889322) (fun π => (w757713 π).tow223076.tow889322)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (w648824.v670591 sc 1 + 30 / t) := w144299
  have w941642 : w369767 fun o => e.ex 1 wi' (V o) := w723595 (e.w142416 w347133 wi') V hX'
  have hAdd : w369767 fun o => w961946 (B' o) (e.ex a wi (X o)) :=
    w723595 v307400.w876560 (v908891 B' fun o => e.ex a wi (X o)) w182151
  have w383179 := v477383.w414997
    (w482450 hH.inj (s, 1) t R'' fun v => v307400.w479061 e (fun α => (w370980 α).tow223076.tow889322) (ν v)) _ _ hAdd w941642
  have w550517 := w069246.w146666 w254445
  have w548892 := w851819.w710394 e w347133 w889606 hE.w219237 J' w757713 V hX'
  have w551916 : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.w943696]
  have w646646 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have w322482 : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt w551916
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have w116903 : 0 ≤ o₁ sc := Real.rpow_nonneg w404670.le _
  have w458178 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have w856471 := w481287 w889606 (le_refl sc.T)
  have w867543 := w481287 w889606 w421401
  have w190211 := w919267 w889606
  have w567661 := w172902 w889606 hM1 hE.w219237
  have w872096 := w830198 w889606 w646646 w463283 (w313674 3 (by omega))
  have w687945 : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) w872096
  have w584268 : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) w819175
  have f1 := mul_le_mul_of_nonneg_right w322482 hH.w230822
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w856471 (by linarith)
  have w207706 := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) w458178) (by norm_num)) w116903)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have w816711 := mul_le_mul_of_nonneg_left w687945 hS0
  have w337210 : (Fintype.card σ : ℝ) * w648824.v670591 sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * w648824.v670591 sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * w648824.v670591 sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt w646646]
      _ ≤ _ := mul_le_mul_of_nonneg_left w567661 hS0
  have w182488 : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := w872096
  have w544219 : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left w116903 hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.w230822 hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg w458178 hS0)
  have w731638 := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg w116903 hS0)
  linarith

end w920300.w502244.w069246
