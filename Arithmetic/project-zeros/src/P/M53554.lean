module
public import P.M24467
public import P.M52190
public import P.M09480
public import P.M29913
public import P.M76062
public import P.M53740
public import P.M05345

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

def w272666 : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (w877402 𝓔 N) ∧
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        v477383.w623087 (w954675 (w := w) 𝓔 N ϖ R) (v477383.w062687 (5 * m : ℝ≥0) id (w204465 𝓔 N ϖ R)) (w648824.v670591 sc 6) ∧
        v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
              (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
              (C * m ^ 3 * √(ε * κ) + w648824.v670591 sc 7))

set_option maxHeartbeats 800000 in
theorem w214250 (hF : w603929) (hH : w883580.w416668) : w272666 := by
  obtain ⟨w929030, cF, hFs⟩ := hF
  obtain ⟨w296332, w335936, w245098⟩ := w058697.w214370
  obtain ⟨w954241, w229224, hrank⟩ := w058697.w445407
  obtain ⟨w327192, w519884, w562440⟩ := w058697.w585075
  obtain ⟨cN, hmono⟩ := w058697.w741902
  obtain ⟨w156657, w575097⟩ := w058697.w457325 hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = w929030 + (w954241 + w327192) * (w929030 + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + w296332 + w954241 + w327192 + w929030 + 10 := ⟨_, rfl⟩
  obtain ⟨cr, w652731⟩ : ∃ cr : ℕ, cr = w229224 + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + w335936 + w519884 + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + w156657 := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := w575097 ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g w221876 w040182 hG w528228 he hT ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410 w886349 hY hΘ w641282 w671688 ϖ i₀ kl w202795 w794563 w407437 hϖ
    w550424 w171090 N _ hN w587115
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w106278 : ∀ j, j ≤ K → w111917 j sc g := fun j hj => w883580.w111917.mono hj w221876
  have w227212 : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ w650868 hj).trans w671688
  have w195375 : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := w040182.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) w857782
  have w462811 : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ w195375 hj).trans hG
  have w417284 : (1 : ℝ) ≤ sc.G := le_trans w857782 sc.w935568
  have w316791 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ w417284 hj).trans w528228
  have w491196 : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) w641282
  have w261925 : Θ ^ (1000 * C) ≤ sc.T := w227212 _ (by omega)
  have w472762 : 4 * Θ ≤ sc.T := by
    have h2 := w227212 2 (by omega)
    nlinarith only [h2, hΘ]
  have w164382 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := w058697.w690038 (j := 1) (r := 2000) w650868 w671688 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have w080981 := w058697.w380788 hΘ w671688 (by omega)
  have w722820 : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w513758 : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε w316566
    norm_num at h
    linarith
  have w944147 : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have w169478 : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) w944147
  have w352035 : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left w944147 hε.le, h1, w513758]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr w352035
  have w821773 : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have w428159 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le w169478 hm1
  have w572771 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ w428159
  have w022361 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w821773) w572771
  have w186227 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [w821773, w316566]
  have w186266 : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [w394628, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul w263410 h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine w186266.trans ?_
    have h := w058697.w690038 (j := 3) (r := 1000) w650868 w671688 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have w665134 : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ w186227
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 w572771)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ w857782 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ w186227 (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) w572771
      _ ≤ N := hN
  obtain ⟨𝓔, w608516, hinj, w240261, w264725⟩ := hFs w sc g (w106278 cF (by omega)) (w462811 cF (by omega)) (w316791 cF (by omega)) hT
    ε Θ m κ hε w316566 hη hκ hmn w394628 w263410 w886349 w722820 hΘ (w491196 w929030 (by omega)) (w227212 cF (by omega)) ϖ i₀ kl w202795 w794563 w407437 hϖ w550424 w171090
    N (hNF w929030 (by omega) cF m (by omega) le_rfl) w587115 m hm le_rfl
  have hsz' : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (w240261 x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ w428159 (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show w929030 ≤ C by omega)
  refine ⟨𝓔, w608516, hinj, hsz', fun R hR1 w043364 => ?_⟩
  have w024255 : (ϖ : ℝ) * Θ ^ w929030 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w650868 (by omega)) ϖ.2) hR1
  obtain ⟨w784412, hsupp⟩ := w264725 R w024255 w043364
  have w022437 : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ w857782 hj).trans w665134
  have w758179 := w245098 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (w106278 K₀ (by omega)) hT hε hκ w394628 w263410 hΘ w641282
    (w227212 K₀ (by omega)) hϖ hR1 w043364 hinj hsz' w587115 (w022437 K₀ (by omega))
  refine ⟨w784412, w758179, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have w038255 : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have w846707 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr w404670).ne'
  have w342257 : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one w404670.le
    rw [← ht] at h
    nlinarith only [h, sc.w487912]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ w404670.le w038255 a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) w342257 a⟩
  have w517109 : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) w022361) (pow_le_pow_right₀ w857782 hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have w633110 : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ w857782 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ w186227 hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ w846707)⟩
  have w328297 : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ w857782 hj).trans (htp _).1) (by positivity)
  have w109546 : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have w314142 : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := w517109 _ (by omega)
  have w785277 : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w857782)) w314142
  have w122617 : (N₁ : ℝ) ≤ Q := by simpa using w328297 0 (by omega)
  have w119461 : Real.log Q ≤ Θ := (Real.log_le_log (w058697.w880731 Q) w785277).trans w587115
  have w502370 : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := w119461.trans w164382
  obtain ⟨τ, w357142⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have w905841 : 0 < sc.T ^ 11 := by positivity
  have w242663 : 0 ≤ τ := by rw [w357142]; positivity
  have w723971 : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    w186266.trans ((w227212 3 (by omega)).trans (le_self_pow₀ w857782 (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [w357142]; exact (div_le_one w905841).mpr w723971
  have w979665 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [w357142, div_mul_eq_mul_div, le_div_iff₀ w905841]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (w328297 11 (by omega)) (by positivity)
  have w438600 : τ * Θ ^ C ≤ 1 := by
    rw [w357142, div_mul_eq_mul_div, div_le_one w905841]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := w227212 _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ w857782 (by norm_num)
  have hkp := w058697.w331954 w242663 hτ₁ w438600
  have w639091 : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := w633110 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have w626417 : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (w058697.w880731 N₁) w122617).trans (by linarith only [w119461, w472762])
  have w034466 : w058697.w332475 w sc g i₀ kl w202795 m Q :=
    hsup c (by omega) w sc g (w106278 w156657 (by omega)) w040182 hG he hT Θ ε i₀ kl w202795 m hΘ w671688 hY hε w316566 w886349 hη w794563 w407437 w550424
      w171090 hmn Q (w639091.trans w122617) (by linarith only [w119461, w472762])
  have hsq : w058697.w332475 w sc g i₀ kl w202795 m N₁ :=
    hsup c (by omega) w sc g (w106278 w156657 (by omega)) w040182 hG he hT Θ ε i₀ kl w202795 m hΘ w671688 hY hε w316566 w886349 hη w794563 w407437 w550424
      w171090 hmn N₁ w639091 w626417
  have h0 : ∀ w065344 : ∀ α : w536022 κ m, w551197 w sc Q (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (w065344 α)) →
      Le (w137588 (𝓔 := 𝓔) (N₁ := Q)) (w204465 (w := w) 𝓔 N ϖ R)
        (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (w065344 α).tow889322)) ((w929030 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun w065344 w396909 => hsupp Q w314142 ((w633110 w929030 (by omega) cF m (by omega) le_rfl).trans w122617)
      (fun α Q₀ _ h₁ h₂ => w058697.w147288 w407437 le_rfl w034466 α Q₀ h₁ h₂) w065344 w396909
  have w726358 := w058697.w316245 sc 7
  have hbase : 0 ≤ (w929030 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : w536022 κ k, w551197 w sc N₁ (w437361 g i₀ kl w202795 β), (∀ β, w648824.w464626 (ζ₂ β)) →
      Le (w275601 (k := k) 𝓔 N (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
        (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun β => (ζ₂ β).tow889322)))
        (((w954241 : ℝ) + w327192) * ((w929030 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * w648824.v670591 sc 7)) := by
    intro k w815056 ζ₂ hζ₂
    have w321957 : 0 ≤ ((m : ℝ) + 1) * w648824.v670591 sc 7 := by have := w726358.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | w578897
    · have h := w562440 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (w202795 := w202795) (w106278 K₀ (by omega)) hT hε hκ
        w394628 w263410 hΘ w641282 (w227212 K₀ (by omega)) hϖ hR1 w043364 hinj hsz' w587115 (w022437 K₀ (by omega)) w261925 hm
        (w517109 K₀ (by omega)) w758179 ζ₂ hζ₂
      refine v477383.w879698 h ?_
      have w858106 : (w327192 : ℝ) ≤ (w954241 : ℝ) + w327192 := le_add_of_nonneg_left (Nat.cast_nonneg w954241)
      exact mul_le_mul w858106 (le_add_of_nonneg_left hbase) w321957 (by positivity)
    · have w837573 : (k : ℝ) ≤ m := by exact_mod_cast w815056.le
      have h := w058697.w801966         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) w821773 (w106278 K₀ (by omega)) (w462811 cF (by omega)) (w316791 cF (by omega)) hT hε w316566 hη hκ w169478 hmn
        w394628 w263410 w886349 w722820 hΘ w641282 (w227212 K₀ (by omega)) w261925 w794563 w407437 hϖ w550424 w171090 hinj hsz' w587115 (w022437 K₀ (by omega)) hR1 w043364
        w758179 hN₁ (w633110 w929030 (by omega) cF k (by omega) w815056.le) hsq w578897 w815056 ζ₂ hζ₂
      refine v477383.w879698 h ?_
      have w784561 : (w954241 : ℝ) ≤ (w954241 : ℝ) + w327192 := le_add_of_nonneg_right (Nat.cast_nonneg w327192)
      exact mul_le_mul w784561 (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : w536022 κ m, w551197 w sc Q (w058697.w958551 g i₀ kl w202795 m m α.2), ∀ α, w648824.w464626 (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : w536022 κ m => w058697.w618875 (kl := kl) w407437 w034466 m α.2
    exact ⟨ζ₁, hζ₁⟩
  have w907166 := w058697.w259421 hmn w407437 hT w080981 hcard w034466 hsq (w328297 10 (by omega)) w502370 w758179 w242663 hτ₁ w979665
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn w407437 w080981 w034466 (w328297 cN (by omega)) w502370 ζ₁ ζ hζ₁ hζ w907166 w758179 w242663 hτ₁ w979665
  refine v477383.w879698 hfin ?_
  have w439291 := w058697.w128108 (sc := sc) (k := 6) (by norm_num)
  have w441559 := w058697.w128108 (sc := sc) (k := 2) (by norm_num)
  have w132615 := (w058697.w316245 sc 6).1
  have w627056 := (w058697.w316245 sc 2).1
  have w707094 : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [w169478, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := w058697.w690038 (j := 3) (r := 2000) w650868 w671688 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := w186266
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have w911673 : w648824.v670591 sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left w707094 w132615.le).trans w439291
  have h2 : w648824.v670591 sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left w707094 w627056.le).trans w441559
  have w795546 : 2 * (w929030 : ℝ) + 2 * ((w954241 : ℝ) + w327192) * ((w929030 : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * w929030 + 2 * (w954241 + w327192) * (w929030 + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact w058697.w395716 w795546 hm1 hs1 w726358.1.le w726358.2 (by positivity) w911673 (by positivity) h2 (Real.sqrt_nonneg _) hkp

end w920300.v193216
