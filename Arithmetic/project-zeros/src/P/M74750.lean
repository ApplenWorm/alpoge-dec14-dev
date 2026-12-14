module

public import P.M57269
public import P.M02534
public import P.M22597
public import P.M77737
public import P.M39691
public import P.M82972
public import P.M12591
public import P.M05796
public import P.M34292
public import P.M47719
public import P.M46797

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open w535383.w808971

namespace w535383.w850613


set_option maxHeartbeats 800000 in
theorem w314849 (hH : w883580.Field.v690086.w416668 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    ∀ (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q'), R.w903134 X w698149 →
    ∀ bi : Fin w231743.I × Fin R.v958648,
      (haveI := w231743.w107780; R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inr bi))) w231743.q (X (.inr bi))).v463997 = 0 ∧
      w231743.w.v090508 (haveI := w231743.w107780; R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inr bi))) w231743.q (X (.inr bi)))
        (w231743.x ^ ((a + 12) * (cH + 1))) (w231743.h * w231743.x ^ (-(10 * a + 70))) (w231743.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := w497097.v075138 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := w600025.w286001 (L := L) β₀ A a K₀ Q cH
  obtain ⟨w175595, w513829⟩ := w133020.w755554 hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG w175595), fun w402844 hc w908345 w066321 c B => ?_⟩
  obtain ⟨w943003, w507001⟩ := hF w402844 (le_trans (le_max_left _ _) hc) w908345 w066321 c B
  obtain ⟨w915862, w130028⟩ := hG w402844 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) w908345 w066321 c B
  obtain ⟨w955980, w176867⟩ := w513829 w402844 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) w908345 w066321 c B
  refine ⟨max (max w943003 w915862) (max w955980 (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun w231743 R hx X w698149 w073787 bi => ?_⟩
  have := w231743.w107780
  have hxF : w943003 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w895189 : w915862 ≤ w231743.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : w955980 ≤ w231743.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ w231743.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, w577631, w223311, -⟩ := w507001 w231743 R hxF
  obtain ⟨g, -, -, -, -, w408410⟩ := w130028 w231743 R w895189 bi
  have J := fun τ => (w176867 w231743 R hxJ bi τ).some
  have w815779 : w369767 (X (.inr bi)) := R.w208513 w073787 (.inr bi)
  have w490760 : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast w490760
  have hx1 : 1 ≤ w231743.x := by linarith
  have hx0 : 0 < w231743.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ w231743.x := by linarith
  have ha : 0 ≤ a := R.w128842
  have hD1 : (1 : ℝ) ≤ Fintype.card w231743.w.D := by exact_mod_cast w231743.w.v304463
  have w694370 : (Fintype.card w231743.w.D : ℝ) ≤ w231743.w.w809109 := w231743.w.w284840
  have w336675 : 1 ≤ w231743.w.w809109 := hD1.trans w694370
  have w922451 : Real.log w231743.x ≤ w231743.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have w242979 : w231743.w.w809109 ≤ w231743.x := by
    have h1 : w231743.w.w809109 ≤ w231743.w.w809109 ^ 10 := le_self_pow₀ w336675 (by norm_num)
    have h2 := w231743.w370779.w490487
    linarith
  have w252782 : (Fintype.card w231743.w.D : ℝ) ≤ w231743.x := w694370.trans w242979
  have w610489 : 100 ≤ R.Z := R.w472339
  have w081952 : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ w231743.h := (pow_le_pow_right₀ w081952 (by omega)).trans R.w723118
  have w420040 : 1 ≤ w231743.h := (one_le_pow₀ w081952).trans hh
  have hc1 : 1 ≤ c := R.w146648.trans R.w931760
  have w879478 : 100 ≤ w231743.sc.T := w231743.sc.w487912
  have w306346 : 1 ≤ w231743.h * w231743.sc.T := one_le_mul_of_one_le_of_one_le w420040 (by linarith)
  have w848679 : w231743.h * w231743.sc.T ≤ w231743.sc.G := (le_self_pow₀ w306346 (by omega)).trans w231743.w370779.w919198
  have w480414 : w231743.h * w231743.sc.T ≤ w231743.sc.lo := (le_self_pow₀ w306346 (by omega)).trans w231743.w370779.w406919
  have w453616 : 1 ≤ w231743.sc.ω.Λ := (one_le_pow₀ w306346).trans w231743.w370779.w659948
  have w533376 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have hxp : 1 ≤ w231743.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have w141260 : w231743.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ w533376
    calc w231743.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.w357577
  have w859824 : w231743.x ≤ R.Z := by
    have : w231743.x ≤ w231743.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one w231743.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have w431311 : 0 ≤ 4 * (a + 30) := by linarith
  have w169846 : w231743.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (w443157 hx1 w431311 w141260 3)
  have w460004 : w231743.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (w443157 hx1 w431311 w141260 5)
  have hP2 : w231743.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (w443157 hx1 w431311 w141260 2)
  have w455376 : w231743.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.w313123
  have w994910 : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ w533376 (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * w231743.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.w357577
  have w692529 : w231743.x ^ ((a + 12) * cH) ≤ R.Z := w455376.trans w994910
  have w488907 : 1 ≤ w231743.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have w783926 : 100 ≤ R.sc'.T := R.sc'.w487912
  have w388132 : 0 < R.sc'.T := by linarith
  have w251034 : 1 ≤ w908345 := by
    rcases Nat.eq_zero_or_pos w908345 with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.w487912
      have h2 : R.sc'.T = 1 := R.w120267.trans (key w908345 h0)
      linarith
    · exact h0
  have w925077 : R.Z ≤ R.sc'.T := by rw [R.w120267]; exact le_self_pow₀ w081952 (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have w941848 : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ w388132.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) w783926
  have w361889 : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.w174030
  have w925897 : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right w361889 hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.w126749.le w388132.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.w840497
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have w472331 : w883580.w176568 (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    w505188 R.sc'.w282656.le hs0 hs1 w941848 w925897
  have w317062 : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.w351637)
  have w251178 : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [w941848]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right w317062 (by positivity)
  have w344415 : s ^ 2 ≤ w231743.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) w925077 2))
  have hn : w231743.sc.n ≤ w231743.w246276 := by
    have w502370 : 1 ≤ Real.log w231743.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : w231743.x ≤ w231743.x * Real.log w231743.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ w502370)
    rw [w231743.w370779.n_eq]
    exact Nat.ceil_mono h1
  have w905080 : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have w814361 : 0 < R.w390990.β := by
      refine lt_of_lt_of_le ?_ R.w229732
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : w231743.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : w231743.x ≤ w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one w231743.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.w313123.trans (le_self_pow₀ w533376 (by norm_num)))
    have w691213 : R.w390990.β ≤ R.sc'.lo := by
      rw [R.w830005]
      have w423175 : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : w231743.h * w231743.x / (R.q₀ : ℝ) ^ 2 ≤ w231743.h := by
        rw [div_le_iff₀ w423175]; nlinarith
      have h2 : w231743.h ≤ w231743.h * w231743.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.w365417]
    exact (inv_anti₀ w814361 w691213).trans R.w767447.1.1.2
  have w441161 : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : w131897 → ZMod ((P : ℕ) ^ w231743.sc.n),
      w231743.w.w625872 P w231743.sc.n R.sc'.τ E (w231743.w.w623945 τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ w231743.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have w572634 : P ∈ w231743.w.w467740 := w231743.w370779.w294370.2.1 (by rw [← R.w447921]; exact hP)
    have w768970 : (P : ℝ) ≤ R.sc'.Y := (R.sc'.w694196 P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have w722820 : 1 ≤ R.sc'.Y := hP1.trans w768970
    have w206306 : 1 ≤ R.sc'.lo := by rw [R.w830005]; linarith
    have w773064 : ((P : ℝ) ^ w231743.sc.n) * R.sc'.lo ≤ w231743.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) w768970 _).trans (pow_le_pow_right₀ w722820 hn))
        (by linarith)).trans w223311.1
    have w912229 : 0 ≤ (P : ℝ) ^ w231743.sc.n := by positivity
    have hm : (P : ℕ) ^ w231743.sc.n ≤ w231743.q := by
      have h : ((P : ℝ) ^ w231743.sc.n) ≤ w231743.q := (le_mul_of_one_le_right w912229 w206306).trans w773064
      exact_mod_cast h
    obtain ⟨E, w904687, w455779⟩ := w883580.Field.v690086.w177933 w231743.w (β := τ) (σ := Unit) (q := fun _ => w231743.q)
      (X := fun _ => X (.inr bi)) (w883580.Field.v690086.w808030.w988446 w815779) w572634 (n := w231743.sc.n) (fun _ => hm)
    refine ⟨E (), (w834876.mp w904687).1 (), (w455779 ()).trans ?_⟩
    have w190203 : (0 : ℝ) < w231743.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w231743.q)
    show (((P : ℕ) ^ w231743.sc.n : ℕ) : ℝ) / (w231743.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ w190203]
    push_cast
    have w971163 : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ w231743.sc.n = (P : ℝ) ^ w231743.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ w231743.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right w773064 (inv_nonneg.2 w971163.le)
      _ ≤ w231743.q * R.sc'.τ := mul_le_mul_of_nonneg_left w905080 w190203.le
      _ = R.sc'.τ * w231743.q := mul_comm _ _
  have w848723 : 0 < w231743.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have w254653 : w231743.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : w231743.x ^ (-2 : ℝ) = (w231743.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : w231743.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card w231743.w.D) := by
    have h1 : w231743.x ^ (-(20 * (a + 12))) ≤ w231743.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card w231743.w.D : ℝ) ≤ w231743.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ w231743.x by linarith) hx0.le
      rw [sq]; linarith
    calc w231743.x ^ (-(20 * (a + 12))) * (20 * Fintype.card w231743.w.D) ≤ (w231743.x ^ 2)⁻¹ * w231743.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have w683248 : w231743.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ w231743.sc.T := by
    have h := R.w867972
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have w599816 : w231743.x ^ ((a + 12) * cH) ≤ max R.sc'.G w231743.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (w683248.trans (w231743.sc.w935568.trans (le_max_right _ _)))
  have w287275 : w231743.h * w231743.x ^ (-(10 * a + 79)) ≤ max R.sc'.G w231743.sc.G := by
    have h1 : w231743.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : w231743.h ≤ w231743.h * w231743.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : w231743.h * w231743.x ^ (-(10 * a + 79)) ≤ w231743.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (w848679.trans (le_max_right _ _)))
  have w827815 : (max R.sc'.G w231743.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G w231743.sc.G with h | h
    · rw [max_eq_right h, R.w447921]
      have hee : w231743.sc.e ≤ R.sc'.e :=
        R.w174030.trans (div_le_self R.sc'.w126749.le (one_le_pow₀ (by linarith)))
      have w736210 : 0 ≤ w231743.sc.G := by linarith [w231743.sc.w935568]
      calc (w231743.sc.G / R.sc'.e) ^ 20 ≤ (w231743.sc.G / w231743.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg w736210 R.sc'.w126749.le) (div_le_div_of_nonneg_left w736210 w231743.sc.w126749 hee) 20
        _ ≤ w231743.sc.ω.Λ := w231743.sc.w659948
    · rw [max_eq_left h]; exact R.sc'.w659948
  have hdist := w071900.w405279 R.ℛ (by have := R.w351637; omega) (w577631 (.inr bi)) w223311 hn J
    (fun τ => (w408410 τ).1) w254653 (le_max_left R.sc'.G w231743.sc.G) w827815 w599816 w287275 hε w815779 w441161
  have w509091 : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ w231743.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans w453616
  obtain ⟨hsum, -⟩ := w231743.w.w250156 (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) w490760 (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) w231743.sc.ω
    w231743.w370779.w294370.2.1 (R₀ := w231743.x ^ ((a + 12) * cH)) (B₀ := w231743.h * w231743.x ^ (-(10 * a + 79)))
    (e₀ := w231743.x ^ (-(20 * (a + 12)))) (S := d * (w231743.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => w521195.v463997 ((J τ).w252960 _ w815779)) (fun τ _ => (J τ).approx _ w815779) (fun _ _ => le_rfl)
    w488907 (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) w848723 w254653
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (w509091 _)
  simp only [one_smul] at hsum
  have happ := w883580.Field.v690086.w178017.v090508.w586441 w231743.w hsum hdist
  refine ⟨w521195.v463997 (R.ℛ.w252960 (X (.inr bi)) (w577631 (.inr bi)) w223311 w815779),
    w883580.Field.v690086.w178017.v090508.mono w231743.w happ ?_ ?_ ?_⟩
  · exact v351515 hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact v050269 hx1 ha w110546 hdx w610489 hh w859824 (by linarith) (w242979.trans w859824) w488907 w692529 w169846 w460004
  · exact w266498 (by linarith) ha (by linarith) (by linarith) w252782 (Real.sqrt_nonneg _) w472331 w251178 w344415

end w535383.w850613

end w920300
