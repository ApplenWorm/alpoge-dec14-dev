import P.M54950
import P.M41081
import P.M80197

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466

private theorem v210071 {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem w008717 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (w213991 α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (w213991 α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y)
            ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [w224828, one, one_smul, w213991]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y)
        (α.toNNReal • x) :=
        w933315 _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, w903466.v039638, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} {t l η : ℝ}
  (T : v298554 W n l η) (hj : j < n)
  {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
include hj hE

private theorem w490309 (hl : 0 ≤ lo η l) (σ : ℤ) :
    w225675 (v532100 T j E₁ E₂ σ) = w771743 η l j ∧ (v532100 T j E₁ E₂ σ).v463997 = 0 := by
  have hL := v645675.w926828 hE σ
  have h₂ := (w250976.1 hE).2.1
  have sq := w502244.w821170 (T.w907751 (j + 1) hj) (T.w907751 j hj.le).eqv hE σ
  rw [(T.w804817 (j + 1) hj E₁ (w250976.1 hE).1).1, (T.w804817 j hj.le E₂ h₂).1] at sq
  have hsq : w225675 (T.G (j + 1) (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * v489123 η) := by
    rw [show (2 * j + 1) * v489123 η = ((j + 1 : ℕ) : ℝ) * v489123 η + j * v489123 η by push_cast; ring, ← sq,
      Real.sqrt_sq (w603083 _)]
  have w833458 : v532100 T j E₁ E₂ σ = w170394 η l • (T.G (j + 1) (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [v532100, v645675.w501155, v645675.w917709]
  refine ⟨by rw [w833458, w889675, w170394, Real.coe_toNNReal _ hl, hsq, w771743], ?_⟩
  rw [w833458, w560912.w064075, w560912.w115079, w842465 ((T.w907751 (j + 1) hj).w252960 _ hL),
    w842465 ((T.w907751 j hj.le).w252960 _ h₂), add_zero, mul_zero]

private theorem v220501 (w654594 : w111917 p n t η l) :
    w593731 W t η l (w771743 η l j) (v532100 T j E₁ E₂) := by
  have hw := v645675.w247121 w654594.par.w512593 w654594.par.w173977 (by linarith [w654594.par.w079641])
  have w281919 : 0 < lo η l := by linarith [hw.w406919, w654594.par.w079641]
  have t1 : 1 ≤ t := by linarith [w654594.w641148]
  have w166225 : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [w654594.pow, w654594.w641148]
  have w303567 : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := w166225.trans (Nat.le_ceil l)
    exact_mod_cast this
  have w374330 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [w654594.par.lp, w654594.par.w079641])
  have w450000 : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨w681495, w437339⟩ := w490309 T hj hE w281919.le σ
  refine ⟨w681495, w437339, fun g hg => ?_⟩
  have hα : 2 * Real.exp (v489123 η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one w450000]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast w303567
    linarith [hw.w419725, hw.small]
  obtain ⟨norm, w305471⟩ := T.w903478 j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ w303567
    (v210071 (ZMod p) w374330) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * w225675 (v532100 T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - w225675 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (v579514 η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * w170394 η l)⁻¹ • g)
      (T.w950745 j (1 - 1 / ⌈l⌉₊) (v642264 E₁ E₂ σ) ⊞₂ T.w950745 j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * v489123 η) / ⌈l⌉₊ := by
    subst hg
    exact w305471
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(w490309 T hj hE w281919.le _).1] at this
    rw [w469999]
    linarith
  have hL := v645675.w926828 hE σ
  have w463963 := (w250976.1 hE).2.1
  have w786746 : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one w450000).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have w642916 : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [w786746.2], by linarith [w786746.1]⟩
  have d₁ : dist (T.w950745 j (1 - 1 / ⌈l⌉₊) (v642264 E₁ E₂ σ)) (T.w950745 j 1 (v642264 E₁ E₂ σ)) =
      1 / ⌈l⌉₊ * √(v489123 η) := by
    rw [v645675.w917709, v645675.w533953 T hj w642916 hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(v489123 η) := by
    have := v645675.w533953 T hj (α := 0) ⟨le_rfl, zero_le_one⟩ w463963
    rwa [show T.w950745 j 0 E₂ = T.G j E₂ by simp [v298554.w950745, w213991], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.w950745 j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(v489123 η) :=
    (w008717 w786746 _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * w170394 η l with hc
  have w698356 : (c : ℝ) = ⌈l⌉₊ * lo η l := by
    rw [hc, NNReal.coe_mul, w170394, Real.coe_toNNReal _ w281919.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [w698356, NNReal.coe_zero] at this
    exact (mul_pos w450000 w281919).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • v532100 T j E₁ E₂ σ = c • (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [v532100, v645675.w501155, smul_smul]
  have w278090 : dist (c⁻¹ • g) (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * v489123 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(v489123 η) + 1 / ⌈l⌉₊ * √(v489123 η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((w933315 _ _ _ _).trans (add_le_add d₁.le d₂)))
  have w169351 : √(v489123 η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← w654594.width]
    exact Real.sqrt_le_sqrt hw.w433810
  have w120777 : 0 ≤ √(v489123 η) := Real.sqrt_nonneg _
  have r2 : √(2 * v489123 η) = √2 * √(v489123 η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • v532100 T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.w950745 j 1 (v642264 E₁ E₂ σ) ⊞₂ T.G j E₂) := w903466.v039638 _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * v489123 η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(v489123 η) + 1 / ⌈l⌉₊ * √(v489123 η))) := by
        rw [← w698356]
        exact mul_le_mul_of_nonneg_left w278090 c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(v489123 η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) w120777)
          (by linarith [w654594.par.w079641])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem v094498 : w850933 := by
  intro p _ _ w103826 n j t η l S E₁ E₂ w654594 hj hE
  have w002935 := v220501 S.T hj hE w654594
  refine ⟨w002935, fun σ => ?_⟩
  obtain ⟨w681495, w437339, w482450⟩ := w002935 σ
  refine ⟨by rw [(S.w839020 _).2, w681495], by rw [(S.w839020 _).1, w437339], fun g hg => ?_⟩
  have w374330 : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [w654594.par.lp, w654594.par.w079641])
  obtain ⟨w641148, w305471⟩ := w482450 _ rfl
  rw [hg, ← S.w233226 (v210071 _ w374330), (S.w839020 _).2, ← S.w460046, S.w739804]
  exact ⟨w641148, w305471⟩

end w439130.E.w969710

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466 w357961.w080701.w551233

namespace v398553
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {η l : ℝ}

theorem v791119 (h : w478944 p η l) (L : w057328 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ w762319 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E =>
          L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := w787681.Lift.box (O := O) h hG hG' (O.w823148 h hG)
  exact ⟨(O.w823148 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.w228972,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end v398553

theorem w154976 : v398553 := by
  intro p _ _ w103826 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, w228972, flat⟩ := v398553.v791119 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (w204390 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨w968797 hj' le, ?_, ?_⟩
  · exact w990687 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' w228972
  · exact w968797 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end w439130.E.w969710

end

end

noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701

private theorem w023036 {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem w306719 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have w911673 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have w754179 : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem w073685 {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (w773892 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ w773892]; linarith
  have h4 := mul_le_mul_of_nonneg_left (w306719 hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem w196920 {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤
        u / 2 * M := by
  have w287050 : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left w287050 (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem w459001 {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (w095620 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ w095620]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have w911673 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem w659124 {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (w641148 : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have w645937 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right w641148 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem w273506 {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w))
    (w563615 : L * u ^ 2 / 2 ≤ ν)
    (w678936 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K)
    (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have w641148 := w023036 hu0 hu hL
  have w763331 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    w641148.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) w763331)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have w268965 := lower 9 (by norm_num)
  have w109661 := lower 10 (by norm_num)
  have w881982 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have w092168 := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 w092168 s1
  have w694113 : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have w592558 : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have w338154 : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le w592558
  have w441309 : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left w563615 (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have w886201 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := w073685 hu0 hu w592558 hD0 hD (by linarith) ratio
  have termB := w196920 hu0 hu w763331 w441309 he0 w694113 M0
  have termC := w459001 (ν := ν) (X := ν + e + 14) hu0 hu (by linarith)
      (by linarith) hK0 hK he0 w694113 M0
  have termD := w659124 (X := ν + e + 14) hu0 hu w763331 w441309 hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem w584047 {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤
    v489123 η * (1 + η / 2) ∧ v489123 η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have w277002 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 w277002
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ w277002]; nlinarith
    unfold v489123
    linarith

private theorem v498324 {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    w469999 η l ≤ (1 + η) * (lo η l ^ 2 * v489123 η) := by
  have w277002 : 0 < 1 - η / 4 := by linarith
  have hw := (w584047 h0 h1).1
  refine le_of_mul_le_mul_right ?_ w277002
  have w763331 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * v489123 η * (η / 4 - η ^ 2 / 4) := by
    have w579066 : 0 ≤ v489123 η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc w469999 η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold w469999 lo v579514; ring
    _ ≤ lo η l ^ 2 * (v489123 η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * v489123 η) * (1 - η / 4) := by nlinarith

theorem w621397 : w336028 := by
  intro p n j t η l ε w654594 hj ε0 w873955
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) w654594.w641148
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have w252278 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [w654594.w641148]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have w496604 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left w252278 u0.le]
  have hη : η = u ^ 4 := by rw [w654594.width, ← s2, hu]; ring
  have w512593 := w654594.par.w512593
  have w305028 := w654594.par.w173977
  have hl : 0 ≤ l := by linarith [w654594.par.w079641]
  have w763331 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have w684822 : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right w654594.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, w503105⟩ := w584047 w512593 w305028
  have hw : u ^ 4 / 2 ≤ v489123 η := by rw [← hη]; nlinarith
  have hD := v498324 w512593 w305028 hl
  have w033666 : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [w033666] at hD
  have hD0 : 0 ≤ w469999 η l := by
    have e : w469999 η l = lo η l * (l * (3 * η / 4)) := by unfold w469999 lo v579514; ring
    rw [e]
    positivity
  have w579066 : 0 ≤ v489123 η := le_trans (by positivity) hw
  have w426023 : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [w654594.order]
  have w640062 : u ^ 2 / 2 ≤ √((2 * j + 1) * v489123 η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : v489123 η ≤ (2 * j + 1) * v489123 η := le_mul_of_one_le_left w579066 (by linarith)
    nlinarith
  have w086907 : √((2 * j + 1) * v489123 η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * v489123 η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) w503105 (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have w563615 : lo η l * u ^ 2 / 2 ≤ w771743 η l j := by
    unfold w771743; nlinarith [mul_le_mul_of_nonneg_left w640062 w763331]
  have w678936 : w771743 η l j ≤ 2 * lo η l * u := by
    unfold w771743; nlinarith [mul_le_mul_of_nonneg_left w086907 w763331]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at w873955; rw [hu]; convert w873955 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hε w763331]
  have hK : (w124642 t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (w124642 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (w496604.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := w273506 u0 w496604 hL hw hD0 hD w563615 w678936 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have w450665 : 0 < w771743 η l j - 1 := by linarith [key.1]
  have w314287 : 0 ≤ w469999 η l / (w771743 η l j - 1) + 4 * (lo η l * ε + 6) +
      (w124642 t : ℝ) * (lo η l * ε + 6) ^ 2 / w771743 η l j + 9 * ((w124642 t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 w450665.le
    have h2 : 0 ≤ (w124642 t : ℝ) * (lo η l * ε + 6) ^ 2 / w771743 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (w124642 t : ℝ) := by positivity
    linarith
  unfold w053433
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) w314287) key.2.2

end w439130.E.w969710

end

noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701

theorem w944051 : w323191 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ w439130.w181769.v594492 s := (w439130.w181769.w056155 le_rfl).trans ok.1
  have w326185 : w439130.w181769.v594492 s ≤ s.lam := by
    simpa using ok.w358736 (a := 1) (by have := w.exponent; omega)
  have w308795 : s.lam ≤ s.J := by simpa using ok.w008682 (a := 1) (by have := K.w093699; omega)
  have w513829 : 2 ≤ s.J := by linarith
  have w798810 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < w439130.w181769.v594492 s := by linarith
  refine ⟨⟨?_, by rw [w439130.w181769.v066965]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (w439130.w181769.w293353 (n : ℝ)).trans ok.1, ok.w358736 w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [w439130.w181769.v066965, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end w439130.E.w969710

end
