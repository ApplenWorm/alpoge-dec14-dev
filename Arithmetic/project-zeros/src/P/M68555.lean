module

public import P.M80458
public import P.M42479
public import P.M55734
public import P.M40657
public import P.M89077
public import P.M72875
public import P.M74183
public import P.M70893
public import P.M88747
public import P.M62551
public import P.M93060
public import P.M98724
public import P.M71103
public import P.M59505
public import P.M49636

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w173761
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : w131897 → w778835 D Ω) (V : w131897 → w778835 D M) : w131897 → w778835 D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem w726378 {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : w131897 → w778835 D Ω)
    (V : w131897 → w778835 D M) (h : w369767 (v908891 X V)) : w369767 (lift X V) :=
  (v476373.w815037 X V h).1

theorem w518221 (E : w541013 L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : w131897 → w778835 E.w.D Ω)
    (V : w131897 → w778835 E.w.D M) (o : w131897) :
    E.w.w623945 1 (lift X V) o = 1 * E.w.w623945 1 X o + (Ω : 𝓞 L) * w136914 (E.w.v072991 1) (V o) := by
  simp only [v690086.w178017.w623945, w883580.Field.w136914, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have w573381 : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ w573381
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem w181797 {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : w131897 → w778835 D M) (hV : w369767 V) :
    H V = Fintype.card D * Real.log M := by
  rw [w369767.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem w985498 (E : w541013 L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w460004 : 5 ≤ E.P := E.w982104
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have w513159 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) w513159
  have w985095 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [w541013.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ w081952 (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.w472339]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans w985095) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem v193183 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m : ℕ) (a : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], w668408 E.w E.sc m Ω → w668408 E.w E.sc m (Ω * M) →
        w668408 E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : w131897 → w778835 E.w.D Ω) (V : w131897 → w778835 E.w.D M)
        {Θ : Type} [Fintype Θ] (W : w131897 → Θ) (Y : w131897 → w778835 E.w.D N), w369767 (v908891 V (v908891 X W)) →
        w704569 Y (v908891 X W) → w369767 Y →
        dist (E.v153280 a (Ω * M) (lift X V)) (E.v153280 a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.v153280 a Ω X) (E.v153280 a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm w677183 hmn ha Ω M N _ _ _ w976298 w889180 hN hle X V Θ _ W Y w907826 hY w388665 hd
  haveI : E.w.tov166225.W.IsDense := E.w.tov166225.w175832
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hV : w369767 V := w907826.v206528
  have w300802 : w369767 (v908891 X W) := w907826.snd
  have hX : w369767 X := w300802.v206528
  have w439871 : w080701.Indep V X := Indep.mono w907826.v255836 (w181844.w656511 V) (w181844.w918754 X W)
  have w090455 : w369767 (v908891 X V) := w181844.w291054 hX hV w439871.symm
  have hL : w369767 (lift X V) := w726378 X V w090455
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm, hmn, E.g, E.w654594, E.w989337, ha⟩
  have hc1 : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w760078 : H V = Fintype.card E.w.D * Real.log M := w181797 V hV
  have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have w260099 : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have w412286 : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [w760078]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left w260099 w579870
      _ ≤ E.sc.T := w889180.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ w857782 (by norm_num)
  have w523757 : H V ≤ E.Z ^ 7 := by
    rw [w760078]
    exact (mul_le_mul_of_nonneg_left (w260099.trans w412286) w579870).trans (w985498 E)
  have hshift := E.ℛ.w511651 hc1 w630299 w976298 w889180 w090455 hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * w883580.Field.w136914 (E.w.v072991 1) v) (by
      rw [w181844.w206529 (fun o h => h (w518221 E X V o))]
      exact div_nonneg E.sc.w282656.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hcR : 2 * k + 12 ≤ E.w229224 := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ w081952 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos w019127 _) (pow_le_pow_left₀ w019127.le hZT _)
  have hd₁ : dist (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V) (E.ℛ.w293067 a Ω X ⊞₂ w851296 E.w.W V) ≤ ε :=
    hshift.trans w251178
  obtain ⟨w760178, hIs, w479898⟩ := w369767.w503276 hV w907826.v255836
  have htop : w760178.top E.w.W = w851296 E.w.W V := w036615.Is.top (W := E.w.W) hIs
  have w339905 : w560912.w880964 (w851296 E.w.W V) (w760178.v480196 E.w.W) := htop ▸ w036615.w224517 (W := E.w.W) w760178
  have w414540 : w760178.w932892 E.w.W (E.ℛ.w293067 a Ω X) :=
    v050344.v187697 (v050344.mono (E.ℛ.fix X w630299 w976298 hX) (w181844.w918754 X W)) w479898
  have w096621 : w760178.w932892 E.w.W (E.ℛ.w293067 a N Y) := v050344.v187697 (v050344.mono (E.ℛ.fix Y w630299 hN w388665) hY) w479898
  have hkx : w560912.w746031 (w851296 E.w.W V) (w760178.v480196 E.w.W) (E.ℛ.w293067 a Ω X) := htop ▸ w036615.w043260 w414540
  have w026327 : w560912.w746031 (w851296 E.w.W V) (w760178.v480196 E.w.W) (E.ℛ.w293067 a N Y) := htop ▸ w036615.w043260 w096621
  have hxf : w530770 (w851296 E.w.W V) (E.ℛ.w293067 a Ω X) = 0 := by
    rw [← htop]; exact w887121 (w036615.w252960 w760178).1 (w036615.w208856 w760178).1 w414540
  have hyf : w530770 (w851296 E.w.W V) (E.ℛ.w293067 a N Y) = 0 := by
    rw [← htop]; exact w887121 (w036615.w252960 w760178).1 (w036615.w208856 w760178).1 w096621
  have w328220 : v690086.w950391 E.w.tov166225 (w851296 E.w.W V) := w883580.Field.v690086.w690848 (h := E.w.tov166225) hV.1
  have w026516 : v690086.w950391 E.w.tov166225 (w760178.v480196 E.w.W) := w883580.Field.v690086.w242078 (h := E.w.tov166225) w760178
  obtain ⟨w914142, -, w631134⟩ := E.S.w965826 w328220 w026516 w339905 hkx
  obtain ⟨w767542, w468227, -⟩ := E.S.w965826 w328220 w026516 w339905 w026327
  have w013774 := E.S.w382473 w328220 w026516 w339905
  have hfm : (w851296 E.w.W V).v463997 = 0 := w883580.Field.v690086.w950391.w745794 w328220
  have hgm := E.S.res.w194888 (w851296 E.w.W V)
  have w581550 : w225675 (w851296 E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : w225675 (w851296 E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [w761826 hV.1]
      calc H V ≤ E.Z ^ 7 := w523757
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ w081952 (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.v153280 a (Ω * M) (lift X V)) (E.v153280 a N Y) with hδ
  have w522544 : 0 ≤ δ := dist_nonneg
  have w797454 : w530770 (E.v153280 a (Ω * M) (lift X V)) (E.S.v040221 (w851296 E.w.W V)) ≤ w225675 (w851296 E.w.W V) * δ := by
    have h := w366186 (E.S.v040221 (w851296 E.w.W V)) (E.v153280 a (Ω * M) (lift X V)) (E.v153280 a N Y)
    rw [hgm.2] at h
    have hy0 : w530770 (E.S.v040221 (w851296 E.w.W V)) (E.v153280 a N Y) = 0 := by rw [w044525, w468227, w044525, hyf]
    rw [w044525, ← sub_zero (w530770 _ _), ← hy0]
    exact (le_abs_self _).trans h
  have w975256 : -(w225675 (w851296 E.w.W V) * ε) ≤ w530770 (E.ℛ.w293067 a (Ω * M) (lift X V)) (w851296 E.w.W V) := by
    have hb := w339905.w772878 hkx w339905.w472739
    rw [hxf, zero_add, w206583] at hb
    have h1 := w366186 (w851296 E.w.W V) (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V)
      (E.ℛ.w293067 a Ω X ⊞₂ w851296 E.w.W V)
    have h2 := w366186 (w851296 E.w.W V) (E.ℛ.w293067 a (Ω * M) (lift X V))
      (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V)
    rw [w809199] at h2
    have w143865 : 0 ≤ w225675 (w851296 E.w.W V) := w603083 _
    have w860464 := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ w143865))).1
    have h2' := (abs_le.mp h2).1
    rw [w044525]
    nlinarith
  have w506414 := w379801.w241890 E.S.res (E.ℛ.w293067 a (Ω * M) (lift X V)) (w851296 E.w.W V)
  simp only [w560912.w219048, hgm.1, hfm, neg_zero, w560912.w352774, w560912.w129695, mul_zero, add_zero] at w506414
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have w401770 : 0 ≤ ρ := by positivity
  have w585043 : ε ≤ ρ := inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w081952 (by omega))
  have w462571 : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.v040221 (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V))
      (E.v153280 a (Ω * M) (lift X V) ⊞₂ E.S.v040221 (w851296 E.w.W V)) ≤ 2 * ρ := by
    have w344415 : dist (E.S.v040221 (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V))
        (E.v153280 a (Ω * M) (lift X V) ⊞₂ E.S.v040221 (w851296 E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have w456419 : δ ≤ ε := hd.trans (le_of_eq rfl)
      have w143865 : 0 ≤ w225675 (w851296 E.w.W V) := w603083 _
      calc _ ≤ 2 * (w225675 (w851296 E.w.W V) * δ + w225675 (w851296 E.w.W V) * ε) := by
            have := w506414; unfold w541013.v153280 at w797454; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [w462571]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp w344415
  have hA : dist (E.v153280 a Ω X ⊞₂ E.S.v040221 (w851296 E.w.W V)) (E.S.v040221 (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V)) ≤ ε := by
    rw [← w631134, dist_comm]
    exact (E.S.res.w429674 _ _).trans hd₁
  have hC : dist (E.v153280 a (Ω * M) (lift X V) ⊞₂ E.S.v040221 (w851296 E.w.W V)) (E.v153280 a N Y ⊞₂ E.S.v040221 (w851296 E.w.W V)) ≤ δ := by
    have := w933315 (E.v153280 a (Ω * M) (lift X V)) (E.S.v040221 (w851296 E.w.W V)) (E.v153280 a N Y) (E.S.v040221 (w851296 E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.v153280 a Ω X) (E.v153280 a N Y) =
      dist (E.v153280 a Ω X ⊞₂ E.S.v040221 (w851296 E.w.W V)) (E.v153280 a N Y ⊞₂ E.S.v040221 (w851296 E.w.W V)) :=
    (w013774.w933315 w914142 w767542).symm
  have w963490 : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have w934531 : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.w472339 (le_self_pow₀ w081952 (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have w456419 : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.v153280 a Ω X ⊞₂ E.S.v040221 (w851296 E.w.W V)) (E.S.v040221 (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V)) +
        dist (E.S.v040221 (E.ℛ.w293067 a (Ω * M) (lift X V) ⊞₂ w851296 E.w.W V))
          (E.v153280 a (Ω * M) (lift X V) ⊞₂ E.S.v040221 (w851296 E.w.W V)) +
        dist (E.v153280 a (Ω * M) (lift X V) ⊞₂ E.S.v040221 (w851296 E.w.W V)) (E.v153280 a N Y ⊞₂ E.S.v040221 (w851296 E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end w920300.w541013.w173761

end
