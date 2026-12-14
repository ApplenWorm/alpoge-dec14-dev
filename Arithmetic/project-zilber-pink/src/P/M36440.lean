module
public import P.M61405
public import P.M45846
public import P.M37276
public import P.M49111

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w957514
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem w487783 (h : w464998 t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.w917391
  have h2 : 0 < 1 / (2 * e) := by have := h.w126749; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem w759372 {e al w353116 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : w579144.v724991 e al w353116 ω n i₀) (j : ℕ) :
    0 ≤ w579144.a' e al w353116 ω n j := by
  unfold w579144.a'
  have h1 := H.w882158 j
  have h2 := (w579144.w371635 H j).1
  linarith

private theorem w021226 {e al w353116 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : w579144.v724991 e al w353116 ω n i₀) (j : ℕ) :
    0 ≤ w579144.c' e al w353116 ω n j := by
  unfold w579144.c'
  have h1 := H.w882158 j
  have h2 := (w579144.w371635 H j).1
  have h3 := (w579144.w371635 H j).2.1
  linarith

private theorem w210644 {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem w897308 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem w875697 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem w510934 {k t lam μ a b : ℝ} (ht : 0 < t) (w605702 : lam = k * t) (w740422 : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have w666504 : k * t ≠ 0 := by rw [← w605702]; exact w740422.ne'
  rw [h1, mul_max_of_nonneg _ _ w740422.le, mul_zero]
  congr 1
  have w532320 : k ≠ 0 := left_ne_zero_of_mul w666504
  have w846707 : t ≠ 0 := ht.ne'
  rw [w605702]
  field_simp

theorem w670983 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    w550634 (w536034 t lam e om n) (v799669 t lam e om n) i μ = w072119 t lam e om n i μ + v108763 (n + 1) Set.univ i μ / 2 := by
  have H := w221917 h hμ
  have hn := w487783 h
  cases i with
  | zero =>
    have h1 := (w579144.w711526 H 0 (by omega)).1
    simp only [w550634, w536034, w072119, v512875, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), v108763,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : w579144.w436240 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n 0 = w579144.a' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact w210644 h1
  | succ m =>
    have e1 : w579144.w436240 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n (m + 1) =
        min (w579144.a' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n (m + 1))
          ((w579144.a' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n (m + 1) + w579144.c' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (w579144.w711526 H (m + 1) hm).1
      simp only [w550634, w536034, w072119, v799669, v512875, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), v108763,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact w897308 (w759372 H _) (w021226 H _) h1
    · have h1 : w579144.w436240 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact w579144.w522108 H
      rw [e1] at h1
      simp only [w550634, w536034, w072119, v799669, v512875, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), v108763, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [w897308 (w759372 H _) (w021226 H _) h1.ge, h1]
      simp
    · simp only [w550634, w536034, w072119, v512875, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), v108763, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem w470135 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    w694829 (w536034 t lam e om n) (v799669 t lam e om n) i μ = w561584 t lam e om n i μ + v108763 n Set.univ i μ / 2 := by
  have H := w221917 h hμ
  by_cases hi : i < n
  · have h1 := (w579144.w711526 H i hi).2.1
    simp only [w694829, w536034, v799669, w561584, v512875, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), v108763,
      Set.indicator_univ, Pi.one_apply]
    have e1 : w579144.w467756 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i =
        max (w579144.c' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i)
          ((w579144.a' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n (i + 1) + w579144.c' e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact w875697 (w759372 H _) (w021226 H _) h1
  · simp only [w694829, w536034, v799669, w561584, v512875, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), v108763,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem w856601 {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - w579144.w456816 e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold w579144.w456816
  congr 1
  ring

theorem w037637 (h : w464998 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    w072119 t lam e om n i μ - e.toNNReal = w970840 t lam e om n i μ ∧
      w561584 t lam e om n i μ - e.toNNReal = w302485 t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := w221917 h hμ
    by_cases hi : i < n
    · have hp := w579144.w621444 H i hi
      have h1 := w579144.w711526 H i hi
      simp only [w072119, w561584, w970840, w302485, v512875, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨w856601 h.w126749.le h1.1 hp.1, w856601 h.w126749.le h1.2.1 hp.2⟩
    · have hs := w585337 h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [w072119, w561584, v512875, hμ, hi]
  · simp [w072119, w561584, w970840, w302485, v512875, hμ]

theorem w903596 (h : w464998 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (w571447 t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ w571447 t lam e om n i μ) ∧
    (w302485 t lam e om n i μ ≤ w970840 t lam e om n i μ ∧ w970840 t lam e om n (i + 1) μ ≤ w302485 t lam e om n i μ) ∧
    (w561584 t lam e om n i μ ≤ w072119 t lam e om n i μ ∧ w072119 t lam e om n (i + 1) μ ≤ w561584 t lam e om n i μ) ∧
    (w883580.w136937 e om i μ ≤ w883580.w321511 (w610601 t lam) e om i μ ∧
      w883580.w321511 (w610601 t lam) e om (i + 1) μ ≤ w883580.w136937 e om i μ) := by
  have H := w221917 h hμ
  have hu : w561584 t lam e om n i μ ≤ w072119 t lam e om n i μ ∧
      w072119 t lam e om n (i + 1) μ ≤ w561584 t lam e om n i μ := by
    have hs := w431054 h
    by_cases hi : i < n
    · have h1 := w579144.w711526 H i hi
      have c0 := (w720946 h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (w720946 h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := w037637 h i μ
  have hx1 := w037637 h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := w720946 h hμ i
    have c1 := w720946 h hμ (i + 1)
    have hq := w579144.w371635 H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := w579144.w213000 H i
    have c0 := w303427 t lam e om i μ
    have c1 := w303427 t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem w040176 {p : ℕ} [Fact p.Prime] (hw : w356041) (h : w464998 t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ w357961.w560388.v383305 p) :
    w441589 N (fun _ i μ => t.toNNReal * w970840 t lam e om n i μ - t.toNNReal * w302485 t lam e om n i μ) m μ =
      w154282.w609171 t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := w221917 h hμ0
  have hc := w720946 h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := w303427 t lam e om m μ
  have hI := w903596 h m hμ0
  have ht := h.w162176
  have w605702 : 0 < lam := by
    rw [h.w193262]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have w789970 : v599770 t μ = min 1 (μ / t) := by simp [v599770, w437900, max_eq_left hμ0.le]
  have hph : w353116 lam μ = μ / lam := by simp [w353116, w367875, max_eq_left hμ0.le]
  have w328243 := w579144.w832067 H m hm (div_nonneg hμ0.le ht.le) w789970.symm
  unfold w579144.d at w328243
  have hD : ((t.toNNReal * w970840 t lam e om n m μ - t.toNNReal * w302485 t lam e om n m μ : ℝ≥0) : ℝ) =
      t * w579144.w295574 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n m - t * w579144.w848998 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - w571447 t lam e om n m μ + w883580.w321511 (w610601 t lam) e om m μ -
      w883580.w136937 e om m μ : ℝ≥0) : ℝ) = w579144.v918804 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) m +
        w579144.w034423 e (v599770 t μ) (w353116 lam μ) (v519385 om μ) m - w579144.w397505 e (v519385 om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold w579144.p
    ring
  apply NNReal.eq
  simp only [w441589, w154282.w609171, w154282.w161457, w154282.w218785, w154282.w356057]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ w605702.le, hR, hD,
    w510934 ht h.w193262 w605702, ← hph, w328243]

end w883580.w957514
