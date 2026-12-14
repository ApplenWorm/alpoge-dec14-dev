import P.M47644
import P.M17004
import P.M57476
import P.M08771
import P.M10020
import P.M70271
import P.M96667
import P.M36672
import P.M69619
import P.M16624
import P.M48805
import P.M55066

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959 w439130.w000119 w042895

private def w393435 (q r : ℕ) (h o A J c : ℝ) (x : w966525 r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem w680635 (q r : ℕ) (h o A J c : ℝ) :
    w393435 q r h o A J c ∘ w599952 r = w726179 q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [w393435, w726179, w599952]
  · simp [w393435, w726179, w599952]

private theorem w988527 {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : w966525 r → ℝ}
    (ho : 0 ≤ o)
    (w638113 : o ≤ h) (hA : 0 ≤ A) (w665042 : A ≤ q * h + o) (w632629 : 0 < J) (w513829 : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (w264725 : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : w966525 r) :
    ℓ x ≤ w393435 q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      w393435 q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ w393435 q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans w638113
  have w348626 : 0 ≤ q * h := mul_nonneg hq hh
  have w515419 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold w393435
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ w632629.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ w632629]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') w632629.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ w632629.ne']
      exact hc
    · rw [div_le_iff₀ w632629]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ w632629.ne']; exact w264725 x, ?_, by positivity⟩
    rw [div_le_iff₀ w632629]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem w024765 {e₀ : ℕ} (he : 1 ≤ e₀) (w184031 : w072961) (B : ℕ → ℕ) (s : ℕ)
    (w187845 kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (w632393 : w316428 q s w187845 kf) (hB : w213642 (fun F _ _ ι κ _ _ => w509073 F ι κ) e₀
        (w187845 (w246861 s q n) + 1)
      (max (w265872 q n ^ 2 + 11) (w187845 (w246861 s q n) + 1)) B) :
    w074723 q (1 / (n + 1)) e₀ (w242830 B s w187845 kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy w125360
  by_contra hcon
  unfold w242830 w131092 at w125360
  obtain ⟨hgk, -, w810295, w053627, w062960, w795580, w367731, w356582, w492424⟩ :=
    w098952 s (w187845 (w246861 s q n)) (kf (w246861 s q n)) 1 q n le_rfl hq
  set l := w246861 s q n
  set m := w187845 l
  set κ := kf l
  set r := w265872 q n
  set k := w160667 s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * w701306 q s l m + 9 + Q) + Q with hΦ
  set hgt := w351061.ht ((a : F) / b)
  set N := w426654 q G a b
  set o := w202772 q r F H
  obtain ⟨w221876, hmono, -, w462571, -⟩ := w539082 e₀ F
  have w110546 : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg w110546]
  have w646408 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + w836812 F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have w423963 : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + w836812 F)) := rfl
  have w122121 : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + w836812 F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [w423963]
    linarith
  have w285666 := w462571 Φ 1 he
  have w905033 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * w701306 q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have w931121 : (0 : ℝ) ≤ w701306 q s l m := Nat.cast_nonneg _
  have w911548 : (3 * (w701306 q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + w836812 F) =
        (3 * (w701306 q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + w836812 F)) := by
      rw [w905033, w423963]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + w836812 F)) :=
      mul_nonneg w307765 (by linarith)
    linarith
  have w240924 : v538031 e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have w116903 : 0 ≤ o := by linarith
  have w638113 : o ≤ hgt := (le_mul_of_one_le_left w116903 (by linarith)).trans w911548
  have w724898 : (3 * (w701306 q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) w116903).trans w911548
  have w070215 : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) w116903).trans w911548
  have w767044 : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := w184031 F q r (w182598 q m) G H a b w367731 hG hH hHG hb hy w638113
  set G' := w051846 j G
  replace fd : w817248 q r (w182598 q m) G' hgt N A o z s₀ n₀ M := fd
  have w941003 : G'.IsHomogeneous q := (w687051 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨w965044, u₀, w₀, w826227, w358853, w962167⟩ :=
      w618993 F q j G o (by omega) hG hsq fd.lead w116903 fd.w373745.2.2.2
  set J := w618599 1 q m hgt with w513829
  have w757178 : J = 10 * (2 * (w182598 q m : ℝ) + 9 * q) * hgt := by
    rw [w513829, w618599]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ w182598 q m := Nat.cast_nonneg _
  have w515419 : 0 ≤ (w182598 q m : ℝ) * hgt := mul_nonneg hK0 w767044.le
  have w348626 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' w767044.le
  have w632629 : 0 < J := by rw [w757178]; positivity
  have w011952 : 8 * (((w182598 q m : ℝ) + q + 1) * hgt) ≤ J := by rw [w757178]; linarith
  have w127340 : 90 * q * hgt ≤ J := by rw [w757178]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((w182598 q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := w393435 q r hgt o A J c
  have hwt := w988527 (K := w182598 q m) (ℓ := fun x => w168457 (z x))
      (by omega : 1 ≤ r) w116903 w638113
    fd.range.1 fd.range.2 w632629 w011952 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have w020018 : τ ∘ w599952 r = w726179 q r hgt o A J (fun _ => c) :=
      w680635 q r hgt o A J c
  set γ := w911179 1 q r s l m κ (τ ∘ w599952 r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨w586492, g1⟩ := w708861 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq w767044 w116903
    (by rw [Nat.cast_one, mul_one]; exact w724898) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, w731638⟩ := w237917 1 q n s m κ hgt o A (fun _ => c) le_rfl hq w767044 w116903
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) w116903).trans w911548)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← w020018] at w586492 g1 g2 w731638
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul w367731 w367731
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at w795580
    omega
  have hC := hB F (w966525 r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard w062960)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have w845335 : ∀ x, w168457 (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have w472424 : ∀ i, w837088 k Q J (w597723 r (w182598 q m) G' s₀ n₀ M i) ∧
      eval z (w597723 r (w182598 q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := w410792 F q r
        (w182598 q m) G' s₀ n₀ M o w367731 w941003 w116903 fd.w373745.2.2.2 fd.w373745.1 fd.w373745.2.1
      fd.w373745.2.2.1 i
    refine ⟨⟨d1.trans w795580, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) w307765
    linarith
  have w443195 : ∀ i < 2, w752526 q s l m κ i ≤ k ∧ z (w771717 r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ w752526 q s l m κ i * (w370835 (z (w771717 r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((w182598 q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          w370835 (z (w771717 r 0)) := by
        have w169087 : (w182598 q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            w370835 (z (.inl 7)) :=
          fd.w464261
        show _ ≤ w370835 (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, w586492,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg w632629.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ w370835 (z (w771717 r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        w731638.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg w632629.le)
            (Nat.cast_nonneg _))⟩
  have w006960 : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * w965044 ≠ 0 := by
    obtain ⟨e1, e2, w694113, w033666, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) w694113) w033666)
        fd.lead) w826227
  have w508389 : w370835 (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * w965044) ≤ k * J := by
    have e0 := (w732037 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * w965044) 1).2
    have e1 := (w732037 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') w965044).1
    have e2 := (w732037 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have w694113 := (w732037 F (s₀ * n₀ * M) (z (.inl 0))).1
    have w033666 := (w732037 F (s₀ * n₀) M).1
    have w574061 := (w732037 F s₀ n₀).1
    have hs0 : w168457 s₀ ≤ o := (le_mul_of_one_le_left (w779849 _) hr1).trans fd.w373745.1
    have w254759 : w168457 (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from w568884.w730899 w941003]
      exact fd.w373745.2.2.2 _
    have w030863 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have w423175 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right w030863 w632629.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left w127340 (by positivity)
    have w823203 : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right w423175 w767044.le
    have w748634 : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.w373745.2.1, fd.w373745.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, w934598, hkp, w225853⟩ := hC z (w597723 r (w182598 q m) G' s₀ n₀ M) (w771717 r)
    (w752526 q s l m κ) τ γ _ w845335 w472424 w443195 w006960 w508389
  simp only [map_mul, IsUnit.mul_iff] at w934598
  obtain ⟨⟨⟨⟨⟨us, un⟩, w338154⟩, w026888⟩, w371046⟩, w552569⟩ := w934598
  obtain ⟨θ, hθ, w628723⟩ := w948340 F p σ q G' w965044 u₀ w₀ (by omega) w941003 w358853 w371046 w552569
  obtain ⟨E, hE⟩ := w851393.w944140 q s l m κ r k (w632393 l) (by omega) w367731 w356582 le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) w371046 hθ us un w338154 τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (w597723 r (w182598 q m) G' s₀ n₀ M i)) =
      w597723 r (w182598 q m) (w328949 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [w592411, w628723]
  rw [← hρ] at hE
  exact w308051 p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) w026888 (w225853 _ hE)

end w439130.w906888.v033979
