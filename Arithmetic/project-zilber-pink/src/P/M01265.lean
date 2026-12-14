module
public import P.M26888

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.v690086.w993584.w984843
open w357961 w357961.w080701 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem w930110 (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem w094482 {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc g w465045 σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.v886155 N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.w677233 N₁ ∧ K.w677233 ρ ∧ K.w677233 (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.w809109 * ((w.w809109 * (w147085 p : ℕ)) * (w.w809109 * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.w809109 * (w147085 p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, w665466⟩, -, -, w874779, w691213, -, -, -, -⟩, -⟩ := K.w654594
  have hT := K.T_eq
  have w132871 := K.w509209
  have w356727 : K.w688360.Y = sc.Y := K.w953151.2.2.1
  have hn : K.w688360.n = sc.n := K.w953151.2.1
  have w404670 : K.w688360.T = sc.T := K.w953151.2.2.2.1
  obtain ⟨w595136, hdvd, w631487, w448075⟩ := hN
  rw [w356727, hn, w404670] at w631487
  have w879478 := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w813904 : sc.T ≤ g.β := (le_self_pow₀ w857782 (by omega)).trans w874779
  have w577954 : w465045 ^ 30 ≤ g.β := by rw [← hT]; exact w813904
  have w354110 : w465045 ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have w869705 : 0 < g.β := g.w751549
  have w137334 : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have w726002 : sc.lo ≤ sc.Y := (sc.w694196 P0 hP0).1.trans (sc.w694196 P0 hP0).2
  have w845443 : 10000 ≤ g.β * w465045 := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * w465045 := mul_le_mul w137334 w132871 (by norm_num) (by linarith)
    linarith
  have w257621 : g.β * w465045 ≤ g.β * sc.T := mul_le_mul_of_nonneg_left w354110 w869705.le
  have w442233 : 1 ≤ g.β * sc.T := by linarith
  have w560400 : g.β * w465045 ≤ sc.Y :=
    w257621.trans ((le_self_pow₀ w442233 (by omega)).trans (w691213.trans w726002))
  have w722820 : 1 ≤ sc.Y := hY
  have w146394 : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg w722820
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
    exact (le_mul_of_one_le_left h0 hn1).trans sc.w746105
  have w331395 : Real.log (g.β * w465045) ≤ sc.T :=
    (Real.log_le_log (by linarith) w560400).trans w146394
  have w626430 : (g.β * w465045) ^ 3 ≤ (K.Γ : ℝ) := K.w950682
  have w394784 : (K.Γ : ℝ) ≤ (g.β * w465045) ^ 4 := K.w335662
  have w473959 : g.β ^ 3 * w465045 ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact w626430
  have w628043 : 10000 ≤ (K.Γ : ℝ) :=
    w845443.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans w626430)
  have w914767 : 0 < (K.Γ : ℝ) := by linarith
  have w998829 : 0 < K.Γ := by exact_mod_cast w914767
  have w151134 := sc.w282656
  have w607208 : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right w665466 w869705.le
    rwa [inv_mul_cancel₀ w869705.ne'] at h1
  have w613162 : g.β ^ 2 * w465045 ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * w465045 ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * w465045 ^ 3) :=
          le_mul_of_one_le_left (by positivity) w607208
      _ = sc.τ * (g.β ^ 3 * w465045 ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left w473959 w151134.le
  have w955314 : 4 ≤ w465045 ^ 27 := by
    calc (4 : ℝ) ≤ w465045 := by linarith
      _ ≤ w465045 ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have w877520 : 4 * w465045 ^ 3 ≤ g.β := by
    calc 4 * w465045 ^ 3 ≤ w465045 ^ 27 * w465045 ^ 3 := by gcongr
      _ = w465045 ^ 30 := by ring
      _ ≤ g.β := w577954
  have w794384 : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have w619423 : 4 * w465045 ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * w465045 ^ 6 = (4 * w465045 ^ 3) * w465045 ^ 3 := by ring
      _ ≤ g.β * w465045 ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * w465045 ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := w613162
  have w877290 : 100 ≤ w.w809109 := w.w949725.hundred
  have w951789 : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w860387 : w.w809109 < (w147085 p : ℝ) := K.w927916
  have w110546 : 1 ≤ Fintype.card w.D := w.v598649
  have hP1 : (1 : ℝ) ≤ (w147085 p : ℝ) := by linarith
  have w790002 : (w147085 p : ℝ) ≤ w465045 := (le_self_pow₀ hP1 (by omega)).trans K.w534064
  have w251034 : w.w809109 ≤ w465045 := by linarith
  have w958299 : (Fintype.card w.D : ℝ) ≤ w465045 := by linarith
  have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize w190548 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at w631487
  have hA1 : 1 ≤ A := by
    rw [← w190548]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w722820) (Real.one_le_rpow w442233 (Nat.cast_nonneg _))
  have w130519 : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans w631487
  have w417284 : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have w032856 : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ w417284 (by norm_num)
  have w333346 : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ w417284 (by norm_num)
  have w113431 : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ w417284 (by norm_num)
    linarith
  have w128625 : (0 : ℝ) < N := by positivity
  obtain ⟨w358612, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨w862949, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have w694113 : (K.Γ : ℝ) ^ 3 * w358612 + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have w894543 : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos w998829 3)
  have w033666 : (K.Γ : ℝ) ^ 4 * w862949 + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have w258653 : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos w998829 4)
  have w080042 : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have w773159 : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have w845349 : (1 : ℝ) ≤ w862949 := by
    have h1 : (0 : ℝ) < w862949 := by
      by_contra h
      have h0 : (w862949 : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at w033666
      linarith
    have h2 : 0 < w862949 := by exact_mod_cast h1
    exact_mod_cast h2
  have w624816 : ((K.Γ ^ 2 * (w358612 + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (w358612 + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * w862949 : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * w862949 := by push_cast; ring
  have w437511 : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (w358612 + 1) := by positivity
  have w220821 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) = (K.Γ : ℝ) ^ 3 * w358612 + (K.Γ : ℝ) ^ 3 := by ring
  have w242314 : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) := by
    rw [w220821]; linarith
  have w399561 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [w220821]; linarith
  have w799343 : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) w417284 (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left w130519 (by linarith)
  have w560823 : (K.Γ : ℝ) ^ 2 * (w358612 + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ w914767
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have w405464 : (K.Γ : ℝ) ^ 2 * w862949 * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (w358612 + 1) := by
    refine lt_of_mul_lt_mul_left ?_ w914767.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * w862949 * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * w862949 := by ring
    rw [h1]; linarith
  have w358827 : (0 : ℝ) ≤ w862949 := Nat.cast_nonneg _
  have w821099 : (K.Γ : ℝ) ^ 2 * w862949 ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right w032856 w358827
    linarith
  have w583792 : A ≤ (K.Γ : ℝ) ^ 2 * w862949 := by
    have h1 : A < w862949 + 1 := by
      by_contra h
      have h2 : (w862949 : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos w914767 4).le
      have h4 : ((w862949 : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * w862949 + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right w113431 w358827
    linarith
  have w530217 : A ≤ (K.Γ : ℝ) ^ 2 * (w358612 + 1) := by
    have w671926 : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((w358612 : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((w358612 : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (w358612 : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right w671926 w417284
    have w911673 : (w358612 : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (w358612 + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have w545067 : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have w679712 : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have w910240 : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.w677233 M := by
    intro M hM w571516 hMN
    unfold w446630.w677233
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [w356727, hn, w404670, w190548]; exact w571516
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have w320445 : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr w320445) w579870
        _ ≤ w465045 := w448075
  have w340581 : K.Γ ^ 2 * (w358612 + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (w358612 + 1) : ℕ) : ℝ) ≤ N := by rw [w624816]; exact w560823
    exact_mod_cast h1
  have w913678 : K.Γ ^ 2 * w862949 ≤ N := by
    have h1 : ((K.Γ ^ 2 * w862949 : ℕ) : ℝ) ≤ N := by rw [hρr]; exact w821099
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero w595136) hdvd) (pow_pos w998829 2)
  refine ⟨K.Γ ^ 2 * (w358612 + 1), K.Γ ^ 2 * w862949, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, w340581,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos w998829 2)]; omega
  · refine w910240 _ (Nat.mul_pos (pow_pos w998829 2) (Nat.succ_pos _)) ?_ w340581
    rw [w624816]; exact w530217
  · refine w910240 _ ?_ ?_ w913678
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * w862949 : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact w583792
  · refine w910240 _ hs0 ?_ (Nat.div_le_self _ _)
    rw [w545067]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left w032856 (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (w358612 + 1) : ℕ) : ℝ) := by
      rw [w545067, w624816]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ w914767]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * w862949 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (w358612 + 1) : ℕ) : ℝ) := by
      rw [hρr, w624816]; linarith
    exact_mod_cast h1
  · rw [w624816, div_le_iff₀ w128625]
    have w376869 : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have w754179 : (2 : ℝ) ≤ w465045 ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have w004267 : 8 * w465045 ≤ 4 * w465045 ^ 6 := by
        have w206190 := mul_le_mul_of_nonneg_left w754179 (by linarith : (0 : ℝ) ≤ w465045)
        have h12 : w465045 * w465045 ^ 5 = w465045 ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ w914767
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) w579870
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, w624816, div_le_iff₀ w437511]
    have hnum : (Fintype.card w.D : ℝ) * (w.w809109 * ((w.w809109 * (w147085 p : ℕ)) *
        (w.w809109 * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * w862949)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.w809109 ^ 3 * (w147085 p : ℕ)) * ((K.Γ : ℝ) ^ 2 * w862949) := by
      ring
    have w639332 : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.w809109 ^ 3 * (w147085 p : ℕ) ≤ w465045 ^ 6 := by
      have w223204 : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ w465045 * w465045 :=
        mul_le_mul w958299 w958299 w579870 (by linarith)
      have hc3 : w.w809109 ^ 3 ≤ w465045 ^ 3 := pow_le_pow_left₀ (by linarith) w251034 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.w809109 ^ 3 * (w147085 p : ℕ)
          ≤ w465045 * w465045 * w465045 ^ 3 * w465045 :=
            mul_le_mul (mul_le_mul w223204 hc3 (by positivity) (by positivity)) w790002 (by positivity)
              (by positivity)
        _ = w465045 ^ 6 := by ring
    rw [hnum]
    have w401770 : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * w862949 := by positivity
    refine le_of_mul_le_mul_left ?_ w914767
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.w809109 ^ 3 * (w147085 p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * w862949))
        ≤ (K.Γ : ℝ) * (w465045 ^ 6 * ((K.Γ : ℝ) ^ 2 * w862949)) := by gcongr
      _ = w465045 ^ 6 * ((K.Γ : ℝ) ^ 2 * w862949 * (K.Γ : ℝ)) := by ring
      _ ≤ w465045 ^ 6 * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) := by gcongr
      _ = (4 * w465045 ^ 6) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (w358612 + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (w358612 + 1))) := by ring
  · rw [w930110]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * w465045) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * w465045) ^ 4) ^ 3 := pow_le_pow_left₀ w914767.le w394784 3
        _ = (g.β * w465045) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * w465045) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * w465045) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.w809109 * (w147085 p : ℕ) ≤ (g.β * w465045) ^ 2 := by
      have h2 : w.w809109 * (w147085 p : ℕ) ≤ w465045 * w465045 := mul_le_mul w251034 w790002 (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (w465045 * w465045) ≤ (g.β * w465045) ^ 2 := by
        have h4 : (g.β * w465045) ^ 2 = (g.β * g.β) * (w465045 * w465045) := by ring
        rw [h4]
        have w911673 : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul w137334 w137334 (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right w911673 (by positivity)
      have h5 : (1 : ℝ) ≤ w465045 * w465045 := by
        have h7 := mul_le_mul w132871 w132871 (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.w809109 * (w147085 p : ℕ)) ≤ Real.log ((g.β * w465045) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.w809109 * (w147085 p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * w465045) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end w883580.Field.v690086.w993584.w984843
