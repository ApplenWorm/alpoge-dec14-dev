import P.M89925
import P.M01112

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w304296

theorem w977345 : v023688 0 = 0 := by simp [v023688]

theorem w536627 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    v023688 (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have w239411 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have w463900 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : v023688 (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem w283887 (w206190 : w832637) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ w468242 k ∧ 2 / (w468242 k : ℝ) ≤ w164545 k / k ∧ w164545 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((w889255 d n k s + 2) * (k + 1)) + 2 ≤ w164545 k / k * w468242 k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := w206190 k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ w468242 k := by exact_mod_cast w782495 k
  have w809222 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : w164545 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold w164545; ring
  have w502370 : 0 ≤ Real.log (w468242 k : ℝ) := Real.log_nonneg hR1
  have w203211 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (w468242 k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) w502370, mul_nonneg (by linarith : (0:ℝ) ≤ k) w203211]
  have w777271 : 24 * (k:ℝ) ^ 3 ≤ w468242 k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem v604374 {t R J : ℝ} (w513829 : 0 ≤ J) (ht : 1 / R ≤ t) : v023688 0 ≤ (t - 1 / R) * J := by
  rw [w977345]; exact mul_nonneg (by linarith) w513829

theorem v799560 {a τ t e R J : ℝ} (w513829 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) w513829
  linarith

theorem v150566 {a t R J : ℝ} (ht : t = 1) (w513829 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 w513829
  nlinarith

theorem w040007 {a t R J : ℝ} (ht : t = 1) (w513829 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 w513829
  nlinarith

theorem v865427 {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (w555993 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) w555993 hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem w560602 {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (w555993 : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have w157310 : 0 < R := by linarith
  have w632629 : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left w632629 w157310 hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left w632629 (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem v356608 {Q J : ℝ} (w513829 : 0 ≤ J) : Q * v023688 0 ≤ J := by rw [w977345, mul_zero]; exact w513829

theorem v873229 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (w513829 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem v310244 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (w513829 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have w157310 : 0 < R := by linarith
  have w632629 : 0 ≤ J := by nlinarith
  have w409268 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ w409268 w157310]; nlinarith
  have w860464 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 w632629
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left w632629 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have w911673 : Q * R ≤ J := by nlinarith
  nlinarith

end w304296

open w304296 in
theorem w069957 : w488056 := by
  intro w864800 w206190 ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 Q J z ρ u g τ γ x w513829 hH hA w059894
  have hk : 1 ≤ k := by omega
  obtain ⟨w142965, w441559, w176982, hL⟩ := w283887 w206190 (d := Fintype.card ι) (n := n) hk w550517 c1 w383179
  have w157310 : (0:ℝ) < w468242 k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (w468242 k : ℝ) ≤ J := by exact_mod_cast w513829
  have w307765 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have w555993 : (w468242 k : ℝ) ≤ J := by nlinarith
  have w281186 : (0:ℝ) < J := by linarith
  have w632629 : (0:ℝ) ≤ J := w281186.le
  have he1 : 1 / (w468242 k : ℝ) ≤ w164545 k / k := by
    have : 1 / (w468242 k : ℝ) ≤ 2 / (w468242 k : ℝ) := by gcongr; norm_num
    linarith
  have w711700 : (w468242 k : ℝ) ≤ (((Q + 1) * w468242 k : ℕ) : ℝ) := by push_cast; nlinarith
  have w314511 : ((Q:ℝ) + 1) * (w468242 k : ℝ) ≤ (((Q + 1) * w468242 k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have w332728 : 0 < (Q + 1) * w468242 k := Nat.mul_pos (Nat.succ_pos Q) (w782495 k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have w551961 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ v023688 (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h w281186
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have w266924 : ∀ m, 1 / (w468242 k : ℝ) ≤ (w754010 x m : ℝ) := fun m => by linarith [(hA2 m).1, w551961 m]
  have htT : ∀ l, 1 / (w468242 k : ℝ) ≤ (w029735 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (w468242 k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one w157310]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact w266924 m
    · exact h1
    · exact h1
    · exact w266924 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (w067630 ι n s k + 1)) m, ((gp m : ℕ)) ≤ w889255 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change v023688 (w491099 (s := s) (k := k) n z ρ u v l) ≤ ((w029735 (κ := κ) x l : ℝ) - 1 / (w468242 k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact v604374 w632629 (htT _)
    · exact v604374 w632629 (htT _)
    · exact v604374 w632629 (htT _)
    · exact v604374 w632629 (htT _)
    · exact v604374 w632629 (htT _)
    · exact v799560 w632629 (hz m).1 (hA2 m).1 he1
    · exact v604374 w632629 (htT _)
    · exact v150566 NNReal.coe_one w632629 ((hu j j.2).1 f).2.2.2 w142965
    · by_cases hji : j ≤ i
      · have w573381 : w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [w573381]; exact v799560 w632629 (hz m).1 (hA2 m).1 he1
      · have w573381 : w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [w573381]; exact v604374 w632629 (htT _)
    · exact v604374 w632629 (htT _)
    · exact v865427 (w536627 k (hgp gp m)) hL (hA2 m).1 (w551961 m) w441559 w157310 w555993
    · exact w560602 NNReal.coe_one (w864800 ι k _ (w889255 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 w332728
        (hgp gp) (hρ c).1) w711700 w142965 hL w176982 w555993
    · exact w560602 NNReal.coe_one (w864800 ι k _ (w889255 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 w332728
        (hgp gp) ((hu j j.2).1 f).1) w711700 w142965 hL w176982 w555993
    · by_cases hji : j ≤ i
      · have w573381 : w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [w573381]; exact v865427 (w536627 k (hgp gp m)) hL (hA2 m).1 (w551961 m) w441559 w157310 w555993
      · have w573381 : w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [w573381]; exact v604374 w632629 (htT _)
    · exact v604374 w632629 (htT _)
  · intro v w573381 l
    change (Q : ℝ) * v023688 (w491099 (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact v356608 w632629
    · exact absurd rfl (w573381 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact v873229 w307765 (w536627 k (hgp gp m)) hL w176982 w157310 hJ'
      · exact v310244 w307765 (w864800 ι k _ (w889255 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 w332728
          (hgp gp) (hρ c).1) w314511 w142965 hL w176982 hJ'
      · exact v310244 w307765 (w864800 ι k _ (w889255 (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 w332728
          (hgp gp) ((hu j j.2).1 f).1) w314511 w142965 hL w176982 hJ'
      · by_cases hji : j ≤ i
        · have w573381 : w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [w573381]; exact v873229 w307765 (w536627 k (hgp gp m)) hL w176982 w157310 hJ'
        · have w573381 : w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [w573381]; exact v356608 w632629
      · exact v356608 w632629
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change w980071 κ x i l = w029735 (κ := κ) x l ∨ (w980071 κ x i l = 0 ∧ w491099 (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold w980071
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [w591434]) hl
      · exact absurd (by simp [w591434]) hl
      · exact absurd (by simp [w591434]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [w591434, h])
        exact if_neg hji
      · exact absurd (by simp [w591434]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have w660186 := w059894 i f hfi
      rw [le_div_iff₀ w281186] at w660186
      change 0 < eval z (u i f) ∧ J / (w468242 k : ℝ) ≤ v023688 (eval z (u i f)) ∧
        2 * v023688 (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (w468242 k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, w040007 NNReal.coe_one w632629 hf'.2.2.2 w142965⟩
      have : J / (w468242 k : ℝ) = 1 / (w468242 k : ℝ) * J := by ring
      rw [this]; exact w660186
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end w439130.w949381
