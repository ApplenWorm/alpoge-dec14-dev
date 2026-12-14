module

public import P.M24752
public import P.M46911
public import P.M34049
public import P.M01786
public import P.M61922
public import P.M51302
public import P.M94734

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w225812

open w883580 w357961 w357961.w080701 w903466

set_option maxHeartbeats 800000 in
theorem w441307 (w : w883580.w178017) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : w131897 → Γ) (Z : w131897 → Γ') (hB : Loc B') (w512847 : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).v463997 = 0) (hx : ∀ i, w.v090508 (x i) G G e) :
    w.v090508 (w831599 Z (w381257 Finset.univ x ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have w798747 : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ w857782)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have w048310 : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have w957931 : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have w868705 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C w819175 hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := w048310
  have w778692 : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity) hP0.le
  have w663769 : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ w857782 (show 1 ≤ 5 by norm_num)) hP0.le
  have w743664 : 4000 * T ≤ G := by
    have := w868705 4000 (by norm_num) (by norm_num)
    linarith
  have w359003 : 4 * P * T ≤ G := by
    have := w868705 4 (by norm_num) (by norm_num)
    linarith
  have w736210 : 0 < G := by linarith
  have w417284 : 1 ≤ G := by linarith
  have w005050 : 100 ≤ G := by linarith
  have w654377 : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos w736210 k]
  have w633919 : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := w654377 k; nlinarith [pow_pos w736210 k]
  have w891316 : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) w736210.le
  have w407668 : G ≤ T * G := le_mul_of_one_le_left w736210.le w857782
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have w848723 : 0 < e₀ := by rw [he₀]; positivity
  have w522544 : 0 < δ := by rw [hδ]; positivity
  have w254653 : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ w857782)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have w839245 : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, w423438⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [w423438]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [w423438]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have w807230 : 0 < S₁ := by rw [hS₁]; positivity
  have w840241 : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have w507653 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have w823810 : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ w848723]
    linarith
  obtain ⟨w067672, w349350⟩ : ∃ w067672 : ℝ, w067672 = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have w502370 : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, w839245]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have w344344 : 0 ≤ w067672 := by
    rw [w349350]
    positivity
  have w846540 : w067672 ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := w633919 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact w502370.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact w868705 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [w349350]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := w127349 (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have w424689 := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have w760597 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have w027480 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.w250156 Finset.univ (N := K) (by rw [w423438]; simp) (by rw [w423438]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => w178017.v090508.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) w417284 w736210.le w848723 w254653
    (by norm_num) hS₁ w424689).1
  simp only [one_smul] at hsum
  rw [← w349350] at hsum
  obtain ⟨y, hy, w590547⟩ := hsum
  have hF := w443747 w hB (N := T) (e := e₀) w857782 w848723 w254653 hH
  obtain ⟨z, hz, w775185⟩ := hF
  have w184270 : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, w839245]; ring
  have w453278 : 10 * T ^ 2 / e₀ ≤ G := by
    rw [w184270]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (by positivity)
      _ ≤ G := w868705 10 (by norm_num) (by norm_num)
  have w670538 : 2000 * (T + 1) ≤ G := by linarith
  have w394784 : G ≤ G ^ 4 := le_self_pow₀ w417284 (by norm_num)
  have w333346 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ w417284 (by norm_num)
  have w626430 : G ^ 3 ≤ G ^ 4 := w633919 3
  have w688451 : G ^ 2 ≤ G ^ 3 := w633919 2
  have w890859 : G ≤ G ^ 2 := by simpa using w633919 1
  have w078784 : 100 * G ^ 3 ≤ G ^ 4 := w654377 3
  have w489013 : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, w573381, w624778, -⟩ := w429240 w.w727006 ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := w067672) (B' := 2000 * (T + 1)) w489013
    (by linarith)
    (by linarith) (by linarith) w760597 hy hz
  obtain ⟨w829812, w666257⟩ : ∃ w829812 : ℝ, w829812 = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨w144611, w500740⟩ : ∃ w144611 : ℝ, w144611 = w067672 + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← w666257, ← w500740] at w573381
  have w383486 : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have w696072 : 0 < w829812 := by rw [w666257]; linarith
  have w038467 : 1 ≤ T * G := by nlinarith
  have w057983 : w829812 ≤ 10 * T * G := by rw [w666257]; linarith
  have w126783 : w829812 + 1 ≤ 11 * T * G := by linarith
  have w817782 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos w736210).trans (by linarith)
  have w870257 : 0 ≤ Real.log G := Real.log_nonneg w417284
  have w676231 : w144611 ≤ 4 * G ^ 3 := by
    rw [w500740, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := w868705 (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, w986768⟩ : ∃ NE : ℕ, NE = ⌈(4 * w829812 / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have w016829 : (4 * w829812 / δ) ^ 2 ≤ NE := by rw [w986768]; exact Nat.le_ceil _
  have w830546 : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) w016829
    exact_mod_cast this
  have hq : 4 * w829812 / δ = 16 * P * T * w829812 := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have w146550 : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * w829812 / δ) ^ 2 + 1 := by rw [w986768]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * w829812 / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * w829812) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ w857782))
        (one_le_pow₀ w417284)
    linarith
  have w790002 : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ w857782 (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have w962812 : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := w146550
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ w417284 (by norm_num)
  have w159343 : G ^ 4 ≤ G ^ 5 := w633919 4
  have w673373 : 100 * G ^ 4 ≤ G ^ 5 := w654377 4
  obtain ⟨w', hw', w185534, -⟩ := w917266 w.w727006 ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := w829812) (B := w144611) (by linarith) (by linarith) w512847 w573381 w830546 w962812 one_pos le_rfl w027480
  have hsq : 4 * w829812 / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le w016829
  have w494859 : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have w762077 : 2 * w829812 / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ w494859]
    have : 2 * w829812 = δ / 2 * (4 * w829812 / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (w829812 + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (w829812 + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) w126783 (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 w404670.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : w144611 ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have w730102 : dist y (w381257 Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := w590547
    have w911405 : dist z (w851296 w.A.tow058570 B') ≤ e₀ := w775185
    have w377764 : dist v (y ⊞₂ z) ≤ δ := w624778
    have w049835 : dist w' (w831599 Z v) ≤ δ + 2 * w829812 / Real.sqrt NE := w185534
    have w110546 : dist (w831599 Z v) (w831599 Z (w381257 Finset.univ x ⊞₂ w851296 w.A.tow058570 B')) ≤
        dist v (w381257 Finset.univ x ⊞₂ w851296 w.A.tow058570 B') := w357961.w080701.v155653.w646289 Z _ _
    have w469865 : dist (y ⊞₂ z) (w381257 Finset.univ x ⊞₂ w851296 w.A.tow058570 B') ≤
        dist y (w381257 Finset.univ x) + dist z (w851296 w.A.tow058570 B') := w903466.w933315 _ _ _ _
    have w999239 := dist_triangle v (y ⊞₂ z) (w381257 Finset.univ x ⊞₂ w851296 w.A.tow058570 B')
    have w780940 := dist_triangle w' (w831599 Z v) (w831599 Z (w381257 Finset.univ x ⊞₂ w851296 w.A.tow058570 B'))
    have w430520 : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have w706548 : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 w848723.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, w706548, h4]
    have w481518 : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [w110546, w469865, w999239, w780940, w730102, w911405, w377764, w049835, w762077, w430520, w481518, hfin]

end w920300.v307400.w225812
