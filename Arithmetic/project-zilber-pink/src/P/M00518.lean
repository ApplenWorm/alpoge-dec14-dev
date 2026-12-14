import Mathlib
import P.M62231
import P.M95225
import P.M02927

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.H.w017986

open Metric Finset

noncomputable section

variable {n : ℕ}

def v232698 (P : w558414 n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ v017302, P.β u k₀ = w) ∧ Indep P (v195999 S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def v724991 (P : w558414 n) (S : Finset (Fin n)) (i k i' k' : Fin n) (w421579 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (w421579 : Set ℂ) ⊆ R ∧ (∀ u ∈ w421579, w626052 (w702151 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ w421579, w626052 (w702151 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ w421579, w358128 (w702151 0 (x u))) ∧ (i' = k' → ∀ u ∈ w421579, w358128 (w702151 1 (x u))) ∧
    (∀ u ∈ w421579, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ v195999 S i k i' k', P.e s = 0) ∨ ∀ u ∈ w421579, u.im ≤ T)

theorem w946781 {P : w558414 n} {S : Finset (Fin n)} {i k i' k' : Fin n} {w421579 : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : v724991 P S i k i' k' w421579 x T) {w980669 : Finset ℂ} (hs : w980669 ⊆ w421579) :
    v724991 P S i k i' k' w980669 x T := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => w911673 u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem v919740 {P : w558414 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : v232698 P S i k i' k' v1 v2) {w421579 : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : v724991 P S i k i' k' w421579 x T) (z δ : ℕ) (hz2 : 2 ≤ z) (w714430 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : v750023 z δ (w421579 : Set ℂ) x) :
    ∃ Q : w998398 (z - 1) → (Fin 8 → ℕ) → MvPolynomial (v195999 S i k i' k') ℂ,
      (∀ J' : w998398 (z - 1), ∃ α ∈ w118272 J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : w998398 (z - 1), ∀ u ∈ w421579, ∑ α ∈ w118272 J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : v195999 S i k i' k' => P.β u s) (Q J' α) * w595827 (x u) α = 0 := by
  obtain ⟨hc, -, w360252, hv1, w599530, w507646, w416164, w291978⟩ := hs
  obtain ⟨hR, w646646, hM1, w595136, hN1, -, -⟩ := h
  have H := fun J' : w998398 (z - 1) => w099071.H.w455471 n P S i k i' k' v1 v2 w421579 x z δ hc w360252 hv1 w599530
    w507646 w416164 w291978 (hR.trans w788328) w646646 hM1 w595136 hN1 hz2 w714430 hδ hst J'.1 J'.2
  choose Q w146387 w376242 w853793 using H
  exact ⟨Q, w146387, w376242, w853793⟩

theorem w561322 (P : w558414 n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : w998398 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : w998398 1, ∑ α ∈ w118272 J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * w595827 (x u) α = 0)
    (U : Set ℂ) (w005232 : v943885 (w430135 P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := w005232
  funext w271445
  let a : w998398 1 := ⟨{w271445}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have w800715 : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have w713276 : w430135 P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, w430135 P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb w713276 => absurd (w326378 w271445 d b hb α.1 α.2) w713276)] at hr
  have hx : w595827 (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold w595827 at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, w098946⟩ := pow_eq_zero_iff'.1 hj
  have w610183 : j = w271445 := by
    by_contra hne'
    have w683209 := α.2
    simp only [w118272, Finset.mem_filter] at w683209
    exact w098946 (w683209.2 j (by simp [a, hne']))
  subst w610183
  simpa using hxj

theorem w920414 {P : w558414 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : v232698 P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (w421579 : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → v724991 P S i k i' k' w421579 x T → v750023 (w + 2) δ (w421579 : Set ℂ) x →
        (w421579.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨w189078, w800889, hcov⟩ := v738330 P (v195999 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨w189078 * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T w421579 x hT h hst
    obtain ⟨Q, w759951, w382668, w431276⟩ := v919740 hs h 2 δ le_rfl (by norm_num) hδ hst
    have w944431 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, w144612, hW⟩ := hcov (2 - 1) Q w382668 w759951 w421579 T (1 / 8) (1 / 8) h.1 w944431
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((w421579.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : w421579.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu w738766
          have h0 := w561322 P _ Q x u (fun J' => w431276 J' u hu) _ hc ⟨w738766, hu⟩
          have w557112 := (h.2.1 u hu).1
          rw [h0] at w557112
          simp [w702151, Matrix.det_fin_two] at w557112
        rw [hempty]
        norm_num
      · exact hc
    have hcard := w767529 w421579 m W w144612 3 hB
    have w857782 : (1 : ℝ) ≤ T := by linarith
    have w463900 : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have w734877 : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have w376869 : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, w734877]
        apply Real.log_le_log (by positivity)
        have w661768 : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) w944431 3
          norm_num at this
          linarith
        have w954857 : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [w734877]; linarith)
      have := w006342 T (3 * ε) w857782 (by positivity)
      nlinarith
    calc (w421579.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (w189078 * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (w189078 * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left w463900 (mul_nonneg w800889 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have w110546 : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨w288486, w653026, w744651, w730429⟩ := w099071.H.w010676 (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε w110546 hε
    have hD1 : 1 ≤ w607093 (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ w779918 ε := by
        unfold w779918
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ w110546
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * w779918 ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold w607093 w826518
      omega
    obtain ⟨C', w216659, w213212⟩ := ih (by omega) (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨w189078, w800889, hcov⟩ := v738330 P (v195999 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have w953708 : 0 < min w288486 (1 / 2) := lt_min w653026 (by norm_num)
    refine ⟨w189078 * (4 / (min w288486 (1 / 2)) ^ 2) *
      ((2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max w744651 w216659) 2, ?_⟩
    intro T w421579 x hT h hst
    have w404670 : w744651 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have w902941 : w216659 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have w944431 : 2 ≤ T := le_trans (le_max_right _ _) hT
    have w351038 : (2 : ℝ) ≤ T := by exact_mod_cast w944431
    have w735590 : (0 : ℝ) < T := by linarith
    obtain ⟨Q, w759951, w382668, w431276⟩ := v919740 hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have w276637 := Real.rpow_pos_of_pos w735590 (-ε)
    have w586141 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min w288486 (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have w807921 : min w288486 (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right w288486 (1 / 2 : ℝ)
      nlinarith
    have w458178 : 0 < (T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos w735590 _
    have w932457 : (T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg w735590.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, w144612, hW⟩ := hcov (w + 1 + 2 - 1) Q w382668 w759951 w421579 T
      (min w288486 (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 w351038 hr0 w807921 w458178 w932457 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((w421579.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((w421579.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ w421579 := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := w099071.A.w117727 _ _ (w430135 P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min w288486 (1 / 2) * (T : ℝ) ^ (-ε) / 2) (w288486 * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) w276637.le)
          le_rfl hUs hc
        obtain ⟨t, ch, w351557⟩ := (w997840 _ _ _ _).1 hc'
        have hrel : w511861 (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (w430135 P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((w421579.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ w421579 := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (w118272 J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : v195999 S i k i' k' => P.β u s) (Q J' α) *
              w595827 (x u) α)).trans (w431276 J' u hu')
        have hxb : ∀ u ∈ ((w421579.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have w725189 := w730429 (w + 1 + 2) x T _ (w430135 P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => w614747 J'.1 _) w404670 hxb hrel w351557
        have w873083 := w213212 T (w421579.filter (fun u => u ∈ W j)) x w902941
          (w946781 h (Finset.filter_subset _ _)) w725189
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := w873083
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := w767529 w421579 m W w144612 _ hB
    have hte := Real.rpow_pos_of_pos w735590 ε
    have w367731 : (min w288486 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min w288486 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg w735590.le ε
      have w342257 : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul w735590.le, Real.rpow_two]
      rw [ht, w342257]
      have h1 : min w288486 (1 / 2) ≠ 0 := w953708.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have w463900 : Real.log (T / (T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div w735590.ne' w458178.ne', Real.log_rpow w735590]
      ring
    have hls := w006342 T ε (by linarith) hε
    have w354342 : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add w735590, ← Real.rpow_add w735590]
      congr 1
      push_cast
      ring
    have w671926 : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (w421579.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (w189078 * (min w288486 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm w671926
      _ = w189078 * (4 / (min w288486 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [w367731, w463900]; ring
      _ ≤ w189078 * (4 / (min w288486 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ w671926
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg w800889 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (w189078 * (4 / (min w288486 (1 / 2)) ^ 2) *
            ((2 * (w607093 (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [w354342]

end

end w099071.H.w017986
