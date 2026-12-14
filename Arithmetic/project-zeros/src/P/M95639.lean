module
public import P.M03453
public import P.M48431
public import P.M07945
public import P.M15877
public import P.M23067
public import P.M03614
public import P.M46345
public import P.M78542

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765.w933630

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

private theorem w417758 {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : w883580.w849085 n b) (t : ℝ≥0) :
    w883580.w849085 n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

private theorem w934176 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) : (4 : ℝ) ≤ T ^ ((1 : ℝ) / 2000) := by
  have h1 : (4 : ℝ) ^ (2000 : ℕ) ≤ T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 : ℝ) ≤ 10) 2000)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 2000 ≤ 5000))) hT
  have h2 : ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (4 : ℝ) = ((4 : ℝ) ^ (2000 : ℕ)) ^ ((1 : ℝ) / 2000) := h2.symm
    _ ≤ T ^ ((1 : ℝ) / 2000) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)

private theorem w148105 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2000 ≤ T) : x ≤ T ^ ((1 : ℝ) / 2000) := by
  have := Real.rpow_le_rpow (pow_nonneg hx 2000) h (by norm_num : (0 : ℝ) ≤ 1 / 2000)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((2000 : ℕ) : ℝ) * (1 / 2000) = 1 by norm_num,
    Real.rpow_one] at this

private theorem w022947 {T : ℝ} (hT : 0 ≤ T) : T ^ ((1 : ℝ) / 1000) = (T ^ ((1 : ℝ) / 2000)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT]
  norm_num

private theorem w068733 {sc : w816080} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : w648824.v670591 sc 5 ≤ 1 / 10 := by
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : (10 : ℝ) ^ (243 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 243 ≤ 5000)) hT
  have h2 : ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have w754179 : (10 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    calc (10 : ℝ) = ((10 : ℝ) ^ (243 : ℕ)) ^ ((1 / 3 : ℝ) ^ 5) := h2.symm
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h3 : (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w754179
  rw [w648824.v670591, Real.rpow_neg w404670.le]
  linarith

def w547929 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q w877360 Q₂ : ℕ} [NeZero w272274] [NeZero Q] [NeZero w877360] [NeZero Q₂],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q₂ ≤ w877360 →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h * sc.T ^ 2 * Q ≤ Q₂ →
    w683295 ≤ Real.log w272274 → Real.log w272274 ≤ US → w683295 ≤ Real.log w877360 → Real.log w877360 ≤ US →
    ∀ (J : ∀ x : w386538 Φ β r, w.w514595 sc w272274 (w920300.v468098.w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : w386538 Φ β r, w.w514595 sc w877360 (w920300.v468098.w137839.w763547 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (v : Fin 3)
      (B₂ : w131897 → w502244.Box fun _ : w386538 Φ β r => Q₂) (B : w131897 → w502244.Box fun _ : w386538 Φ β r => Q),
      w369767 (fun o => (B₂ o, B o)) →
      dist ((v173046.v493246 (fun _ : w386538 Φ β r => Q₂) (some (w592841 v)) (2 * r : ℝ≥0)
              (v173046.w782227 (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0)
              (v173046.w782227 (2 * r : ℝ≥0) J)).Y B)
        ((v173046.v493246 (fun _ : w386538 Φ β r => Q₂) (some (w592841 v)) (2 * r : ℝ≥0)
              (v173046.w782227 (2 * r : ℝ≥0) J₂)).Y B₂ ⊞₂
            (v173046.v493246 (fun _ : w386538 Φ β r => Q₂) (some (w592841 v)) (2 * r : ℝ≥0)
              (v173046.w782227 (2 * r : ℝ≥0) J₂)).Y (fun o => w961946 (B₂ o) (B o))) ≤ C * w648824.v670591 sc 5

theorem w213429 : w547929 := by
  refine ⟨2000, 25, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q w877360 Q₂ _ _ _ _ hN hR w556976 w434419 w538395 w038899 hlo w974735 w778875 w251192
    J J₂ v B₂ B hB
  have hT := hR.env.w350050
  have w798747 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w798747
  have w404670 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
  have w122819 := w934176 w798747
  have hε := w068733 w798747
  clear w798747
  have hss := w022947 w404670.le
  have w423507 : (0 : ℝ) ≤ Θ := le_trans (Nat.cast_nonneg _) hR.w776342
  have w876940 : Θ ≤ sc.T ^ ((1 : ℝ) / 2000) := w148105 w423507 hR.env.w412723
  have w227885 : (r : ℝ) ≤ w021946 β r := by
    have w264636 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hN.w751549]
      linarith [mul_le_mul_of_nonneg_left (show β ≤ 60 by linarith [hN.w496059]) (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact w264636.trans (Nat.le_ceil _)
  have hr1 : (w021946 β r : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) := hR.w776342.trans w876940
  have hsq : 3 * sc.T ^ ((1 : ℝ) / 2000) + 1 ≤ (sc.T ^ ((1 : ℝ) / 2000)) ^ 2 := by
    rw [sq]
    have := mul_le_mul_of_nonneg_right w122819 (show (0 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2000) by linarith)
    linarith
  have hc : ((1 : ℝ≥0) : ℝ) + w021946 β r + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    rw [hss]
    push_cast
    linarith
  have hρ : (w021946 β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    have : (0 : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by positivity
    linarith
  have hM : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T ^ ((1 : ℝ) / 1000) := hR.env.w219237
  have w417284 : (1 : ℝ) ≤ sc.G := le_trans w857782 sc.w935568
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ w417284 (by norm_num)) hR.env.w694232
  have hh : 0 < h := hN.h_pos
  have w551961 : 0 < sc.τ := sc.w282656
  have w327658 : 1 ≤ h * sc.τ :=
    calc (1 : ℝ) = h * h⁻¹ := (mul_inv_cancel₀ hh.ne').symm
      _ ≤ h * sc.τ := mul_le_mul_of_nonneg_left hR.env.w669941 hh.le
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hR.env.w935568
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have w044630 : (1 : ℝ) ≤ Q₂ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q₂)
  have w829011 : (Q : ℝ) ≤ Q₂ :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le w420040 (one_le_pow₀ w857782))) w038899
  have w165650 : (Q : ℝ) ≤ sc.τ / sc.T * Q₂ :=
    calc (Q : ℝ) ≤ sc.T * Q := le_mul_of_one_le_left (by positivity) w857782
      _ ≤ (h * sc.τ) * (sc.T * Q) := le_mul_of_one_le_left (by positivity) w327658
      _ = sc.τ / sc.T * (h * sc.T ^ 2 * Q) := by
        rw [div_mul_eq_mul_div, eq_div_iff w404670.ne']
        ring
      _ ≤ sc.τ / sc.T * Q₂ := mul_le_mul_of_nonneg_left w038899 (by positivity)
  have w492727 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    have w979665 : 0 ≤ sc.τ * (Q : ℝ) := by positivity
    rcases le_total 0 (10 * sc.Y ^ sc.n) with ha | ha
    · exact (mul_le_mul_of_nonneg_left (le_self_pow₀ w857782 (by norm_num : 2 ≠ 0)) ha).trans w538395
    · exact (mul_nonpos_iff.2 (Or.inr ⟨ha, w404670.le⟩)).trans w979665
  have hq : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ w404670]
    exact w492727
  have w841809 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := w492727.trans (mul_le_mul_of_nonneg_left w829011 w551961.le)
  have w403622 : Real.log w272274 ≤ sc.T ^ ((1 : ℝ) / 1000) := w974735.trans hR.w716809
  have w314530 : Real.log w877360 ≤ sc.T ^ ((1 : ℝ) / 1000) := w251192.trans hR.w716809
  have hfac : (1 : ℝ) ≤ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)])) (one_le_pow₀ w857782)
  have w497336 : Real.log Q ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) w556976)).trans w403622
  have w787778 : Real.log Q₂ ≤ sc.T ^ ((1 : ℝ) / 1000) :=
    (Real.log_le_log (by positivity) (le_trans (le_mul_of_one_le_left (by positivity) hfac) w434419)).trans w314530
  have w341115 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) ≤ 4) (w021946 β r)
  have h3 : 3 ^ w021946 β r * (w021946 β r + 1) * (Q : ℝ) * sc.T ^ 10 ≤ w272274 := by
    have hp : (0 : ℝ) ≤ ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q := by positivity
    calc 3 ^ w021946 β r * (w021946 β r + 1) * (Q : ℝ) * sc.T ^ 10 = 3 ^ w021946 β r * (((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q) := by
          ring
      _ ≤ 4 ^ w021946 β r * (((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q) := mul_le_mul_of_nonneg_right w341115 hp
      _ = 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q := by ring
      _ ≤ w272274 := w556976
  have w931942 : 3 ^ w021946 β r * (w021946 β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 ≤ w877360 := by
    have hp : (0 : ℝ) ≤ ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q₂ := by positivity
    calc 3 ^ w021946 β r * (w021946 β r + 1) * (Q₂ : ℝ) * sc.T ^ 10 = 3 ^ w021946 β r * (((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := by
          ring
      _ ≤ 4 ^ w021946 β r * (((w021946 β r : ℝ) + 1) * sc.T ^ 10 * Q₂) := mul_le_mul_of_nonneg_right w341115 hp
      _ = 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q₂ := by ring
      _ ≤ w877360 := w434419
  have w573381 : ∀ u : ℤ, some (w592841 v) = some u → |u| ≤ 2 := by
    intro u hu
    have hu' : u = w592841 v := (Option.some_injective _ hu).symm
    subst hu'
    fin_cases v <;> norm_num [w592841]
  have hst : ∀ α : w386538 Φ β r, w883580.w849085 sc.n (w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) :=
    fun α => w791053.w810858 hN hR.r_le _ _
  have hg : ∀ (α : w386538 Φ β r) (m : ℕ) (μ : ℝ), w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ) m μ ≤ 1 :=
    fun α m μ => w791053.w582004 hN _ _ m μ
  have w132971 := v173046.w671825 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => w877360)
    (Q' := fun _ => Q₂) (g := fun α : w386538 Φ β r => w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (w592841 v)) w573381 (2 * r : ℝ≥0) hρ J₂ hst hg (fun _ _ => w931942) (fun _ => w841809) (fun _ => w314530) hM
  have hyS := v173046.w671825 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => w272274)
    (Q' := fun _ => Q) (g := fun α : w386538 Φ β r => w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (w592841 v)) w573381 (2 * r : ℝ≥0) hρ J hst hg (fun _ _ => h3) (fun _ => w492727) (fun _ => w403622) hM
  have w309360 := v173046.w658928.w521067 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => w877360)
    (Q' := fun _ => Q₂) (g := fun α : w386538 Φ β r => w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (w592841 v)) w573381 1 (2 * r : ℝ≥0) hc J₂ (fun _ _ => w931942) (fun _ => w841809) (fun _ => w314530) hM
  have w197608 := v173046.w658928.w521067 (Φ := Φ × Fin (r + 1)) (r := w021946 β r) (Q := fun _ => w272274)
    (Q' := fun _ => Q) (g := fun α : w386538 Φ β r => w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) hT
    (some (w592841 v)) w573381 1 (2 * r : ℝ≥0) hc J (fun _ _ => h3) (fun _ => w492727) (fun _ => w403622) hM
  have w410772 : sc.G ^ 20 ≤ sc.G ^ 30 := pow_le_pow_right₀ w417284 (by norm_num)
  have w660758 := w975957 w309360 le_rfl w410772 le_rfl
  have w316386 := w975957 w197608 le_rfl w410772 le_rfl
  have w448493 : v477383.v542217 (v173046.v493246 (fun _ : w386538 Φ β r => Q₂) (some (w592841 v)) (2 * r : ℝ≥0)
      (v173046.w782227 (2 * r : ℝ≥0) J₂)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := w660758 X hX
    simp only [w889322.smul] at h
    rwa [one_smul] at h
  have hyR : v477383.v542217 (v173046.v493246 (fun _ : w386538 Φ β r => Q) (some (w592841 v)) (2 * r : ℝ≥0)
      (v173046.w782227 (2 * r : ℝ≥0) J)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := fun X hX => by
    have h := w316386 X hX
    simp only [w889322.smul] at h
    rwa [one_smul] at h
  have w908846 : ∀ φ, w192414 sc.n (v173046.w040076 (2 * r : ℝ≥0)
      (fun α : w386538 Φ β r => w137839.w763547 h η β r k₀ (α.1.2 : ℕ) (α.2 : ℕ)) φ) :=
    fun φ i => w417758 (hst (φ, i)) _
  have key := w455922.w099504 (σ := w386538 Φ β r) (Q := fun _ => Q₂) (q := fun _ => Q) hT
    (τ' := sc.τ / sc.T) (by positivity) (div_le_self w551961.le w857782) hM (fun _ => hq) (fun _ => w497336)
    (fun _ => w165650) (fun _ => w787778) hΛ hε (by positivity) ((div_le_one w404670).2 w857782)
    w448493 hyR w132971 hyS (fun P E E' w004449 => w045333.w403784 P sc.n _ w908846 w004449 _) hB
  have he1 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w939206 : 1 / sc.T ≤ w648824.v670591 sc 5 := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num : (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5))
    rw [Real.rpow_neg_one] at this
    rw [one_div]
    exact this
  refine key.trans ?_
  push_cast
  linarith

end w920300.v468098.w990366.w027765.w933630
