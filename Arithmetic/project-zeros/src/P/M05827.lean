module
public import P.M91486
public import P.M33217
public import P.M01689
public import P.M03723
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244
open w920300.w771498.w959246

structure w595523 (c : ℕ) (Θ : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 w835165 w089193 : ℝ) : Prop where
  ne : Nonempty Λ
  env : w579524 c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  w115822 : sc.T ^ c ≤ (t : ℝ)
  w746093 : w332475 w sc h η m 0 (w355499 η) lo (U + 30 * Real.log sc.T) zc
  w247121 : w875043 η f
  w079639 : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (w355499 η * η) ≤ 1.9
  w870050 : 2 * h / lam ≤ θ
  w114276 : θ ≤ 1 / 8
  w354613 : 3 ≤ k
  w470813 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  w685156 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  w162176 : 0 < t
  w193262 : lam = k * (t : ℝ)
  w571296 : 16 * h ≤ lam
  w318159 : (t : ℝ) ≤ h
  w144903 : 4 ≤ J
  w449225 : J ≤ sc.T
  w788387 : ϖ ^ 2 = 10 * Real.log J / J
  w230822 : 0 ≤ ϖ
  w254356 : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  w407971 : 0 ≤ zc
  w350735 : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ w669983 * Real.log 2
  w972412 : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ w669983 * Real.log 2
  ceil : w535563 * Real.log 2 ≤ z
  w297860 : 1 ≤ z
  w687568 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  w206267 : (m : ℝ) ≤ Θ
  w606842 : z ≤ Θ
  w894499 : Real.log (2 * Hn) ≤ Θ
  rat : v477383.w142918 S₀ S₁ w480636
  w772435 : w480636 ≤ sc.T⁻¹
  w751746 : w534851 ≤ S₁ / 2
  w938639 : w534851 + 6 ≤ sc.G ^ 5
  w181541 : w534851 / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  w870569 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  w874448 : Real.log S₁ ≤ Θ
  w076401 : w835165 ≤ sc.T ^ (-(1 / 2 : ℝ))
  w430901 : w089193 ≤ 1
  lo_le : lo ≤ 3 * Θ
  w185369 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def w713965 (c : ℕ) (sc : w816080) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem w993694 (hH : w883580.w416668) (hL : w583179 hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 w835165 w089193 : ℝ},
    w595523 c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 w835165 w089193 →
    w835935 w sc h η m f θ Hn J w669983 w535563 lo U (S₀ / 10 ^ 10) w534851 w835165 w089193
      (w713965 c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam w089193 ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * w480636 + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * w835165 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 w835165 w089193 w654594
  intro s e A D R o ε Uc hs w162504 w328243 w467579 hA1 hA2 hD w643336 hR ho ho' hε hε' hUc w080981 st
  haveI := w654594.ne
  have env := w654594.env
  have hη : 0 < η := env.w890138
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.w350050.1
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w754179 : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have w944431 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans w754179 env.w350050.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) w654594.rat.w890057
  have hδr : 0 ≤ w480636 := le_trans (one_div_nonneg.mpr hS₁) w654594.rat.w458423
  have w840191 : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) w654594.rat.w890057)
  have hΘ : 1 ≤ Θ := le_trans w654594.w297860 w654594.w606842
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr w654594.w162176
  have hh : 0 < h := lt_of_lt_of_le ht w654594.w318159
  have w605702 : 0 ≤ lam := by linarith [w654594.w571296]
  have w251034 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) w154330
  have w462571 : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have w675721 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) w675721) (Real.sqrt_nonneg _)
  have w691000 : 0 ≤ Real.log Hn := by
    have w573381 := w654594.nodes ⟨0, by have := w654594.w354613; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := w654594.w354613; omega⟩ : ℝ) := by exact_mod_cast w573381.1
    exact Real.log_nonneg (le_trans h1 w573381.2)
  have hfl := w654594.floor
  have w636501 := w654594.w972412
  have w611030 := w080981
  push_cast at hfl w636501 w611030
  have hm : ∀ α : Λ × Fin (m + 1), w669983 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ w535563 := fun α =>
    w467579 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), w669983 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ w535563 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 w667311.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 w667311.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), w669983 - 1 ≤ (w063115 e s α.2 : ℝ) ∧ (w063115 e s α.2 : ℝ) ≤ w535563 := by
    intro α
    have hα := hm α
    unfold w063115
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub w162504]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := w467579 (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (w669983 - 1) * Real.log 2 ≤ w063115 e s α.2 * Real.log 2 ∧
      w063115 e s α.2 * Real.log 2 ≤ w535563 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 w667311.le, mul_le_mul_of_nonneg_right (hlm α).2 w667311.le⟩
  obtain ⟨w604799, hqa⟩ := w460852 (Λ := Λ) s hs w162504
  haveI : ∀ α, NeZero ((w664751 m s hs Λ).w342685 2 (w674901 m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((w674901 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    w292409 _
  have w126852 : ∀ α : Λ × Fin (m + 1), Real.log (((w664751 m s hs Λ).w342685 2 (w674901 m e) α : ℕ) : ℝ) =
      w063115 e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact w292409 _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have w048444 : v724991 sc h η m 0 (w355499 η) (w664751 m s hs Λ) (w928885 m f) A (w674901 m e) 2 ν Hn J ϖ lam t :=
    { w350050 := env.w350050
      w890138 := hη
      w904357 := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      w349825 := hA2
      w079639 := fun α j => by
        unfold w928885
        have := w654594.w079639 α.1 j
        omega
      w206267 := w654594.m_le_n
      w284285 := fun π j => w849892 s hs f π j
      ok := fun α => w020871 hη hA2 w654594.w247121 w654594.w079639 α
      w274595 := le_refl 0
      ratio := w654594.ratio
      w117456 := w604799
      w365539 := fun α => ⟨e α.2, rfl⟩
      w256299 := le_refl 2
      w354613 := w654594.w354613
      w470813 := w654594.w470813
      inj := w654594.inj
      nodes := w654594.nodes
      w685156 := w654594.w685156
      w162176 := w654594.w162176
      w193262 := w654594.w193262
      w571296 := w654594.w571296
      w318159 := w654594.w318159
      w938749 := fun π => by
        obtain ⟨hu, hl⟩ := w030538 (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [w674901] using w328243
      w144903 := w654594.w144903
      w449225 := w654594.w449225
      w230822 := w654594.w230822
      w788387 := w654594.w788387 }
  have w308160 : 0 ≤ w807021 η m f s := Finset.sum_nonneg fun ℓ _ => w716387 _ hη _ _ _
  have w239942 : 0 ≤ w807021 η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => w716387 _ hη _ _ _
  have hsum : (∑ π : Λ, ((w189047.w225257 (w928885 m f ((w664751 m s hs Λ).up π))).wt η m 0 (w355499 η) -
      (w189047.w225257 (w928885 m f ((w664751 m s hs Λ).lo π))).wt η m 0 (w355499 η))) =
      w807021 η m f (s + 1) - w807021 η m f s := by
    unfold w807021
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := w030538 (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (w089193 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [w605702, hh]) (Real.rpow_nonneg (by linarith only [w857782]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg w605702 (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) w675721) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have w984379 : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (w089193 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) w605702
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left w462571 hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) w462571))
  have w348618 : D + w107891 sc h η m 0 (w355499 η) (w664751 m s hs Λ) (w928885 m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (w807021 η m f (s + 1) - w807021 η m f s) * Real.log 2 +
        w713965 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam w089193 ϖ t S₀ S₁ := by
    unfold w107891 w713965
    rw [hsum]
    push_cast
    linarith [hX]
  have w914168 : (A : ℝ) * h * (w807021 η m f (s + 1) - w807021 η m f s) * Real.log 2 ≤
      h * w807021 η m f (s + 1) * Real.log 2 := by
    have w138681 : (A : ℝ) * (w807021 η m f (s + 1) - w807021 η m f s) ≤ w807021 η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) w308160, mul_le_mul_of_nonneg_right hA w239942]
    have := mul_le_mul_of_nonneg_left w138681 (mul_nonneg hh.le w667311.le)
    nlinarith [this]
  have w181890 : R ≤ w534851 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) w840191
    linarith
  have w199998 : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right w181890 (Real.sqrt_nonneg _)) w654594.w181541
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((w674901 m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have w376869 : ∀ α : Λ × Fin (m + 1), Real.log ((w674901 m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, w654594.ceil]
  have w004267 : ∀ α : Λ × Fin (m + 1), Real.log (((w664751 m s hs Λ).w342685 2 (w674901 m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [w126852 α]; linarith [(hba α).2, w654594.ceil]
  have h21 : D + w107891 sc h η m 0 (w355499 η) (w664751 m s hs Λ) (w928885 m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [w348618, w643336, w914168]
  have w492433 : ∀ α : Λ × Fin (m + 1), Real.log ((w674901 m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have w353514 : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := w467579 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ w535563 by linarith [h0.2]) w667311.le
    linarith [w654594.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w462571 (Nat.cast_nonneg k))
      w654594.w230822) w654594.w254356
  have w572075 : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((w674901 m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((w664751 m s hs Λ).w342685 2 (w674901 m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [w126852 α]; linarith [(hba α).1]⟩
  have w329684 : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((w674901 m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : w332475 w sc h η m 0 (w355499 η) lo (Uc + 30 * Real.log sc.T) zc := w332475.mono (by linarith) w654594.w746093
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ w857782 (Nat.le_succ c)) w654594.w115822
  have w570654 : w579524 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := w579524.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, w726839⟩ := hc w048444 w570654 htc hsup w654594.w870050 w654594.w114276 w654594.w407971 h7 w376869 w004267
    w654594.w297860 w654594.w687568 w654594.w206267 w654594.w606842 w199998 w654594.w894499 w654594.rat w654594.w772435
    (by linarith [w654594.w751746]) w654594.w870569 hD h21 ho (by linarith [w654594.w076401]) hε
    (le_trans hε' w654594.w430901) w492433 w353514 w654594.w350735 (by linarith [w654594.w185369]) (by linarith [w654594.w938639]) w654594.w874448
    Fintype.card_pos h32 w572075 w654594.lo_le w329684 st
  obtain ⟨s₂, hs₂⟩ := v568754.mono
    (D' := D + A * h * (w807021 η m f (s + 1) - w807021 η m f s) * Real.log 2 +
      w713965 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam w089193 ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * w480636 + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) w348618 le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right w462571 hY]) s'
  obtain ⟨s₃, hs₃⟩ := w190576 hqa s₂ (w858600 h η (w773381 (A - 2 * θ) (w323308 m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact w004620 (by linarith) (by linarith [w654594.w076401]) (w726839 δ hδ)

structure w050564 (c : ℕ) (w : w178017) (sc : w816080) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 : ℝ) : Prop where
  w890138 : 0 < η
  w096919 : 0 ≤ lo
  w350735 : zc ≤ lo
  w350050 : w648824.w841544 sc
  w174030 : sc.e ≤ (sc.T ^ c)⁻¹
  w746093 : w332475 w sc h η m 0 (w355499 η) lo (U + 30 * Real.log sc.T) zc
  w247121 : w875043 η f
  w079639 : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ w669983 * Real.log 2
  ceil : w535563 * Real.log 2 ≤ z
  w297860 : 1 ≤ z
  w687568 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : v477383.w142918 S₀ S₁ w480636
  w751746 : w534851 ≤ S₁ / 2
  w870569 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  w185369 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem w543148 : ∃ c : ℕ, ∀ {w : w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 w835165 : ℝ},
    w050564 c w sc h η m f lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 →
    w402824 w sc h η m f w669983 w535563 lo U (S₀ / 10 ^ 10) w534851 w835165 (S₁ ^ 6 * Real.log S₀) w480636 (2 * w480636) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := w920300.w502244.w289898
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ w480636 w669983 w535563 w534851 w835165 w654594
  intro e₀ e A D R o ε Uc w467579 he₀ hA hD w643336 hR ho ho' hUc w080981 st
  have hη : 0 < η := w654594.w890138
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w654594.w350050.1
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w209012 : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) w654594.rat.w414919)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) w654594.rat.w890057
  have hδr : 0 ≤ w480636 := le_trans (one_div_nonneg.mpr hS₁) w654594.rat.w458423
  have w243701 : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) w209012
  have w251034 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) w154330
  have hlo := w654594.w096919
  have w704904 : 0 ≤ w535563 := by
    have h0 := w467579 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have w071767 : 0 ≤ w535563 * Real.log 2 := mul_nonneg w704904 w667311.le
  have w511244 : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), w669983 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ w535563 := fun α =>
    w467579 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), w669983 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ w535563 := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), w669983 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ w535563 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 w667311.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 w667311.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), w669983 * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ w535563 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 w667311.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 w667311.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((w674901 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    w292409 _
  have w269661 : ∀ α : Λ × Fin (m + 1), Real.log ((w674901 m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => w292409 _
  have hq : w559859 (w773381 A (w323308 m f)) (w674901 m e) (w674901 m (Function.update e 0 e₀)) =
      w674901 m (Function.update e 0 e₀) := by
    funext α
    unfold w559859
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (w690749 w654594.w079639 A α h0)
      simp only [w674901, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (w559859 (w773381 A (w323308 m f)) (w674901 m e) (w674901 m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold w559859
      split_ifs <;> infer_instance
  obtain ⟨s', -, w726839⟩ := hc (k₀ := 0) (k₁ := w355499 η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := w773381 A (w323308 m f)) (q := w674901 m e) (w674901 m (Function.update e 0 e₀)) w654594.w350050 w654594.w174030
    (w332475.mono (by linarith) w654594.w746093) (fun α => w020871 hη hA w654594.w247121 w654594.w079639 α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, w654594.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, w654594.ceil]) w654594.w297860 w654594.w687568 w654594.rat
    (by linarith [w654594.w751746]) w654594.w870569 (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) w511244 w654594.w350735 (by linarith [w654594.w185369])
    (fun α => ⟨by rw [w269661 α]; linarith [(hb₂ α).1, w654594.floor], by rw [w269661 α]; linarith [(hb₂ α).2, w654594.ceil]⟩)
    (fun α => by rw [w269661 α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := w190576 hq s' (w858600 h η (w773381 A (w323308 m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (w726839 δ hδ)⟩

end w920300.w771498
