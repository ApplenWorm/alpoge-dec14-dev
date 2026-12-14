module

public import P.M17872
public import P.M52190
public import P.M91135
public import P.M23067
public import P.M18459
public import P.M16643
public import P.M58539
public import P.M12678
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

section Aux

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem w681456.w222325 {e : w561867 Pl w776805 σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (w713276 : e.w342685 2 q α ≠ 0) :
    (∃ j : ℕ, e.w342685 2 q α = 2 ^ j) ∧ e.w342685 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.w342685 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold w561867.w342685 at w713276 ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at w713276 ⊢
    split_ifs at w713276 ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at w713276
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at w713276 ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def w583179 (hS : w883580.w416668) : Prop :=
  ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.w342685 2 q α)] {D R o ε S S₁ w480636 : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : v724991 sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.w342685 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    v477383.w142918 S S₁ w480636 → w480636 ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.w342685 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : v568754 w sc h η (w716736 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), w206157 2 ν Hn wi ∧
        ∃ s' : v568754 w sc h η (w716736 (A - 2 * θ) f) (e.w342685 2 q)
            (D + w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * w480636 + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = w792382 (A - 2 * θ) q'' (w145985 θ (e.w066707 hH.inj wi t R' hH.w117456 s.y)) ∧
          ∀ δ : ℝ, w648824.w974681 sc (w858600 h η (w716736 A f)) s.y lo U δ →
            w648824.w974681 sc (w858600 h η (w716736 (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem w986831 (hS : w883580.w416668) : w583179 hS := by
  obtain ⟨cS, hSt⟩ := w328923 hS
  obtain ⟨w591178, w094007⟩ := w985793
  obtain ⟨w335936, w805368⟩ := w560507
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + w591178 + w335936 + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A θ q _ _ D R o ε S S₁ w480636 k ν Hn J ϖ lam t hH
    hE w421401 hSup hθ w319015 w100591 hfl hqz w396965 hz w401600 w394628 w906441 w199998 w772260 w181890 hδr w825093 w127306 hD w868476 w116903 ho hε0 w316566
    w035884 hlo w275866 hUT hG w582329 hσ w384567 w636501 w783296 w987792 s
  have w234599 : cS ≤ c := by omega
  have hT := hE.w350050.1
  have w754179 : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w735590 : (0 : ℝ) < sc.T := by linarith
  have w262360 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have w667311 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w628739 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) w262360
  have w650868 : 1 ≤ Θ := hz.trans w906441
  have w720733 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w234599) w262360
  have w220145 : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.w354613; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have w860464 : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have w002491 : 0 ≤ Real.log Hn := Real.log_nonneg w220145
  have hS1 : (1 : ℝ) ≤ S := by linarith [w181890.w414919]
  have w507653 : (1 : ℝ) ≤ S₁ := by linarith [w181890.w890057]
  have w604852 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have w840191 : 0 ≤ Real.log S₁ := Real.log_nonneg w507653
  have w962639 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) w604852
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) w840191
  have w522544 : 0 ≤ w480636 := (one_div_pos.mpr (by linarith)).le.trans w181890.w458423
  have w622229 : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have w767044 : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.w318159
  have w740422 : 0 ≤ lam := by linarith [hH.w571296]
  have hlc : w107891 sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    w254918 w234599 w650868 w740422 hε0 hH.w230822 w767044
  have w731313 : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ w650868 w234599
  have w208741 : (w591178 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show w591178 ≤ c by omega)) w262360
  have w512103 : (w335936 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show w335936 ≤ c by omega)) w262360
  have w699294 : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right w731313
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.w890138.le _)) (Real.sqrt_nonneg _))
  have hab := w061547 hE.w350050 hδr
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w700505 : ∀ α, (0 : ℝ) < e.w342685 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.w342685 2 q α))
  have hqa : ∀ α, Real.log (e.w342685 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.w342685 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := w681456.w222325 hH.w365539 α (NeZero.ne (e.w342685 2 q α))
    have w860464 : ((e.w342685 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.w342685 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (w700505 α) w860464
    have a2 := Real.log_le_log (w480655 α) h2'
    rw [Real.log_mul (by norm_num) (w480655 α).ne'] at a1
    rw [Real.log_mul (by norm_num) (w700505 α).ne'] at a2
    constructor <;> linarith
  have w473490 : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.w342685 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.w342685 2 q α ∧ (e.w342685 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) w262360
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ w857782
    have w212592 : sc.T ^ n ≤ (e.w342685 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos w735590 n) (w700505 α), Real.log_pow]
      linarith [(w636501 α).2]
    obtain ⟨p2, -, -⟩ := w681456.w222325 hH.w365539 α (NeZero.ne (e.w342685 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := w997574 p2 hY w212592
    have w372449 : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (w700505 α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos w735590 n)).ne' w372449.ne',
      Real.log_mul two_ne_zero (pow_pos w735590 n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose w358612 w245895 w237292 w985561 w348418 w410040 using w473490 w591178 (by omega)
  choose w105579 w977204 w348889 w587184 w991263 w135444 using w473490 4 (by omega)
  have w676874 : w579524 cS Θ sc h η (Fintype.card σ) := w579524.mono w234599 hE
  have w210698 : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ w857782 w234599).trans w421401
  have w701847 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have w921301 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have w037037 : D + w107891 sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have w805675 : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have w073176 : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [w035884 α]
  have w967601 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have w501273 : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w731313 (by positivity)) hH.w230822
    linarith
  have w097067 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.w342685 2 q α) :=
    fun α => ⟨by linarith [(w636501 α).1], by linarith [(w636501 α).2]⟩
  have w797158 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [w987792 α]
  obtain ⟨wi, R', w462405, -, -, s₁, hy1, hA1⟩ := hSt hH w676874 w210698 hSup w701847 w396965 hqz hz w401600 w394628 w906441 w199998
    w772260 w181890 hδr w921301 w127306 hD w037037 w116903 ho hε0 w316566 w073176 w805675 hUT w967601 w582329 hσ w501273 w097067 w783296 w797158 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := w094007 (U := U - Real.log Hn - 20 * Real.log sc.T) (P := w352927 e h η lam A f)
    θ w358612 hE.w350050 (w579524.mono (by omega) hE).w174030 (w332475.mono hUle hSup) (w904072 hH)
    (fun α => by linarith [(hqa α).2, hfl α]) w396965 hz w401600 w181890 (by linarith) w127306 (by linarith)
    (fun α => by linarith [(hqa α).1, w035884 α]) (by linarith) w275866 (by linarith)
    (by have w376869 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast w319015
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨w245895 α, w985561 α, w410040 α⟩) hσ w100591 s₁
  have w447083 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.w904357
  have w262054 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast w319015
  have w624645 : 2 * θ ≤ A := by
    have w492960 : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast w492960
  have w836543 : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have w887603 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub w624645]; push_cast; linarith
  have w878231 : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.w349825
  have w842866 : ∀ α, (2 * sc.T ^ 4 * w105579 α : ℝ) ≤ 2 * sc.T ^ 10 * w105579 α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, w722886, w427030⟩ := w805368 (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := w161837 θ (w352927 e h η lam A f)) (A - 2 * θ) w105579
    hE.w350050 (w579524.mono (by omega) hE).w174030 (w332475.mono (by linarith) hSup)
    (fun α => w531379 θ (w904072 hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) w396965 hz w401600 w181890 (by linarith) w127306 (by linarith)
    (fun α => by linarith [(hqa α).1, w035884 α]) (by linarith) w275866 (by linarith)
    w887603 w878231 w977204 (fun α => ⟨w587184 α, (w991263 α).trans (w842866 α)⟩) w135444 hσ (by linarith) s₂
  have w375616 := w653861 hH hθ w624645
  obtain ⟨s₄, w159705⟩ := v568754.w884142 w375616 s₃
  obtain ⟨s₅, w221368⟩ := v568754.mono
    (D' := D + w107891 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * w480636 + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', w105579, w348889, w462405, s₅, ?_, ?_⟩
  · rw [w221368, w159705, w722886, hy2, hy1]
  · intro δ hδ
    have a3 := w427030 _ (hA2 _ (hA1 δ hδ))
    rw [w221368, w159705]
    generalize s₃.y = Y at a3 ⊢
    rw [w375616] at a3
    exact w004620 (by linarith) (by linarith) a3

end w920300.w502244
