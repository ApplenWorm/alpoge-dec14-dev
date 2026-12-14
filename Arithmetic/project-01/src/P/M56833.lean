import P.M60607
import P.M86570
import P.M12119
import P.M52892
import P.M11219

namespace w595962.v240081

open w242173.K w123946 w807688 NumberField Height Module w544855 Finset

namespace w064460

theorem w562162 {ι : Type} {σ : RingAut ℂ} {v w : ι → ℂ} {c : ℂ} (c₀ : c ≠ 0) (w573381 : v = c • w)
    (hw : ∀ b, σ (w b) = w b) : ∃ κ : ℂ, σ ∘ v = κ • v :=
  ⟨σ c / c, funext fun b => by
    simp only [w573381, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hw]
    field_simp⟩

theorem w708851 (S T : Finset ℕ) :
    ∑ p ∈ S ∪ T, Real.log p ≤ ∑ p ∈ S, Real.log p + ∑ p ∈ T, Real.log p := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)

theorem w310496 {e C : ℕ → ℕ → ℕ} {d t g k : ℕ} (hg : g ≤ t) (hk : k ≤ t) :
    (w436066 (w874027 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * w493923 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * w874027 g k d + 2) * w145952 e C g (2 * w493923 g) (w874027 g k d)) *
        (w874027 g k d * (2 * w493923 g) ^ 2) + w874027 g k d ≤ w189785 e C d t := by
  let f : ℕ → ℕ → ℕ := fun g k =>
    (w436066 (w874027 g k d) + 2 * 64 ^ g + 2) * (((16 * (2 * w493923 g * k) ^ 2) ^ g) ^ 2 +
      (4 ^ g * w874027 g k d + 2) * w145952 e C g (2 * w493923 g) (w874027 g k d)) *
        (w874027 g k d * (2 * w493923 g) ^ 2) + w874027 g k d
  have e : w189785 e C d t = ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k := rfl
  rw [e]
  exact (Finset.single_le_sum (f := fun k => f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (Finset.single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))

theorem w483221 {η fL N2 M2 sc w421781 D w989572 slope h0 hn T lb : ℝ} (w009972 : 0 ≤ η) (w584781 : 0 ≤ fL) (w900527 : fL ≤ D)
    (w551202 : 0 ≤ N2) (w423498 : 0 ≤ M2) (w688360 : 0 ≤ sc) (w851111 : 0 ≤ slope) (w696974 : 0 ≤ w989572) (w953684 : 0 ≤ w421781)
    (w608333 : 0 ≤ h0) (D₀ : 0 ≤ D) (low : 1 + h0 ≤ sc * (fL * (N2 * η))) (hn₀ : hn ≤ h0)
    (hT : T = (slope + 2 * w989572 + 2) * (M2 + (w421781 * D + 2) * sc) * (D * N2) + D) (w935568 : T ≤ lb) :
    hn ≤ lb * η ∧ ∀ w079641 s1 s2 : ℝ, w079641 ≤ 1 → s1 ≤ 2 * w989572 * hn →
      s2 ≤ slope * (fL * (N2 * η) * M2 + h0 + w421781 * D + 1) → 1 + (w079641 + s1 + s2) ≤ lb * η := by
  set η' := fL * (N2 * η) with w018422
  have w441473 : 0 ≤ η' := by positivity
  set Q := (M2 + (w421781 * D + 2) * sc) * η' with hQ
  have one : 1 ≤ sc * η' := by linarith
  have w184719 : 0 ≤ sc * η' := by positivity
  have w371693 : sc * η' ≤ Q := by
    rw [hQ]
    nlinarith [mul_nonneg w423498 w441473, mul_nonneg (by positivity : (0 : ℝ) ≤ w421781 * D + 1) w184719]
  have w823801 : η' * M2 + h0 + w421781 * D + 1 ≤ Q := by
    rw [hQ]
    nlinarith [mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ w421781 * D)]
  set A := slope + 2 * w989572 + 2 with hA
  have A₁ : 1 ≤ A := by rw [hA]; linarith
  have Q₀ : 0 ≤ Q := le_trans (le_trans zero_le_one one) w371693
  have w102747 : A * Q ≤ lb * η := by
    have P₀ : 0 ≤ A * (M2 + (w421781 * D + 2) * sc) := by positivity
    have h1 : η' ≤ D * N2 * η := by
      rw [w018422, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w900527 w551202) w009972
    have step : A * Q ≤ A * (M2 + (w421781 * D + 2) * sc) * (D * N2 * η) := by
      rw [hQ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 P₀
    have h2 : T * η ≤ lb * η := mul_le_mul_of_nonneg_right w935568 w009972
    rw [hT] at h2
    nlinarith [mul_nonneg D₀ w009972]
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_right A₁ Q₀], fun w079641 s1 s2 hl hs1 w344415 => ?_⟩
  have d1 : s2 ≤ slope * Q := w344415.trans (mul_le_mul_of_nonneg_left w823801 w851111)
  have d2 : s1 ≤ 2 * w989572 * Q := hs1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have : A * Q = slope * Q + 2 * w989572 * Q + 2 * Q := by rw [hA]; ring
  linarith

end w064460

open w064460

theorem w657524 : w436331 → w956239 → w379968 → w045056 → w165404 → w138543 →
    w965117 → w064460 := by
  intro unique field rules bound w990904 red w312980 e C w771921 g k Γ X d t a η g₀ hgt i₀ hd fixed height w067686
  have w009972 : 0 ≤ η := height.1
  set N := 2 * w493923 g with hN
  have four : 4 ∣ N := ⟨2 ^ (g + 3) * (g + 2).factorial, by simp only [hN, w493923]; ring⟩
  obtain ⟨w509120, w454184⟩ : ∃ c, c * 8 = N := ⟨2 ^ (g + 2) * (g + 2).factorial, by simp only [hN, w493923]; ring⟩
  have N₀ : N ≠ 0 := by simp only [hN, w493923]; positivity
  have w812142 : 0 < w509120 := Nat.pos_of_ne_zero fun h => N₀ (by rw [← w454184, h, zero_mul])
  have even : Even N := even_two_mul _
  set D := w874027 g k d with hD
  obtain ⟨rat, -, w219976⟩ := field g k Γ X N N₀ even
  obtain ⟨L, _, _, i, hL, rep⟩ := w219976 d i₀ hd
  have hL' : finrank ℚ L ≤ D := hL
  have fix (j : ℕ) : X.w847327 (j • a) := by
    rcases Nat.eq_zero_or_pos j with rfl | j₀
    · intro σ
      simpa [w487470] using (unique g k Γ X σ).2.1 0 0 (by rw [QuotientAddGroup.mk_zero, map_zero])
    · exact ((rules g k Γ X a η fixed).2 j _ j₀.ne' (by rw [sub_self]; exact zero_mem _)).1
  choose y hy using fun j : ℕ => rep _ (fix j)
  set a₀ : V (Fin g) := (N : ℝ) • a
  have repr (j : ℕ) : v760179 i (y j) (v779970 N X.Ω (j • a₀)) := by
    have e : v779970 N X.Ω (j • a₀) = (w871485 N X.Ω · (j • a)) := funext fun b => by
      simp only [w871485, a₀, smul_comm j (N : ℝ) a]
    rw [e]
    exact hy j
  have fL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  set η' : ℝ := finrank ℚ L * (N ^ 2 * η) with w018422
  have w441473 : 0 ≤ η' := by positivity
  have w127987 : w164741 y η' := by
    intro ε ε₀
    filter_upwards [(height.2 N (w529675 (Fin g) N) (w871485 N X.Ω) rat) (ε / finrank ℚ L) (by positivity)]
      with j hj
    refine (hj L i (y j) (hy j)).trans (le_of_eq ?_)
    rw [w018422]
    field_simp
  have w953006 : w899227 e C d t ≠ 0 := by unfold w899227; positivity
  have dvd : ((w632187 e C g N D + 2) * N ^ 2).factorial ∣ w899227 e C d t := by
    unfold w899227
    refine Dvd.dvd.mul_left (Nat.factorial_dvd_factorial ?_) 2
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show g < t + 1 by omega)))
    exact Finset.single_le_sum (f := fun k' => (w632187 e C g (2 * w493923 g) (w874027 g k' d) + 2) *
      (2 * w493923 g) ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show k < t + 1 by omega))
  obtain ⟨w410223, keep⟩ := w990904 g k Γ X (w899227 e C d t) N (w632187 e C g N D) a N₀ even w953006 dvd w067686
  obtain ⟨w226499, w100657⟩ := bound e C g N D X.Ω a₀ L i y η' w771921 g₀ le_rfl four X.w499241 hL' repr w127987 w410223
  set w040275 : w529675 (Fin g) 8 → L := y 0 ∘ w730065 w812142 w454184
  have w057762 : v760179 i w040275 (w071700 8 X.Ω) := by
    obtain ⟨κ, w568087, hκ⟩ := repr 0
    rw [zero_smul] at hκ
    refine ⟨κ, w568087, funext fun b => ?_⟩
    rw [w106022 w812142 w454184 X.w499241.1, hκ]
    rfl
  have w286368 : logHeight w040275 ≤ logHeight (y 0) := logHeight_comp_le _ _
  set M := (16 * (N * k) ^ 2) ^ g
  set μ : ℝ := η' * (M : ℝ) ^ 2 + logHeight (y 0) + 4 ^ g * D with hμ
  have w257032 (j : Fin M) : logHeight (y j) ≤ μ := by
    have hj : ((j : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by gcongr; exact_mod_cast j.2.le
    refine (w100657 j).trans ?_
    rw [hμ]
    gcongr
  have M₀ : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (mul_ne_zero N₀ X.ne_zero))))
  have μ₀ : 0 ≤ μ := (logHeight_nonneg _).trans (w257032 ⟨0, M₀⟩)
  obtain ⟨F, _, _, f, x, -, w739387, hx⟩ := w824500 (α := Fin M) (y := fun j => y j) hL' μ₀ w257032
  obtain ⟨S₁, s₁, w392496⟩ := (w312980 L).1 (w529675 (Fin g) 8) w040275
  obtain ⟨S₂, s₂, w660804⟩ := (w312980 F).2.1
  have arith := w483221 (η := η) (fL := finrank ℚ L) (N2 := (N : ℝ) ^ 2) (M2 := (M : ℝ) ^ 2)
    (sc := ((w145952 e C g N D : ℕ) : ℝ)) (w421781 := 4 ^ g) (D := D) (w989572 := 64 ^ g)
    (slope := w436066 D) (h0 := logHeight (y 0)) (hn := logHeight w040275)
    (T := (((w436066 D + 2 * 64 ^ g + 2) * (M ^ 2 + (4 ^ g * D + 2) * w145952 e C g N D) *
      (D * N ^ 2) + D : ℕ) : ℝ))
    (lb := w189785 e C d t) w009972 fL.le (by exact_mod_cast hL') (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity) (by positivity) (logHeight_nonneg _) (by positivity) w226499 w286368
    (by push_cast; ring) (by exact_mod_cast w310496 (by omega) (by omega))
  have w580392 : logHeight w040275 ≤ w189785 e C d t * η := arith.1
  refine ⟨⟨L, inferInstance, inferInstance, i, w040275, w057762, ?_, w580392⟩, {2} ∪ S₁ ∪ S₂, ?_, ?_⟩
  · exact hL'.trans (le_trans (Nat.le_add_left _ _) (w310496 (e := e) (C := C) (by omega) (by omega)))
  · intro e' p _ ι σ γ hp hσ hγ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hp
    obtain ⟨⟨p₂, p₁⟩, p₂'⟩ := hp
    obtain ⟨w856600, w330347⟩ := w064460.w667823 i e'
    obtain ⟨w658321, w195420⟩ := w064460.w667823 (i.comp f) e'
    have w374330 : X.w746031 σ (w871485 N X.Ω) := keep σ fixed fun j hj => by
      obtain ⟨κ₁, w182731, h₁⟩ := hy j
      obtain ⟨κ₂, w949459, h₂⟩ := (hx ⟨j, hj⟩).1
      refine w562162 (w := i ∘ f ∘ x ⟨j, hj⟩) (mul_ne_zero w182731 ((map_ne_zero i).2 w949459)) ?_ fun b => ?_
      · rw [h₁]
        funext b
        have := congrFun h₂ b
        simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at this ⊢
        rw [this, map_mul]
        ring
      · have e₁ := RingHom.congr_fun w195420 (x ⟨j, hj⟩ b)
        simp only [RingHom.comp_apply, Function.comp_apply] at e₁ ⊢
        rw [← e₁, hσ, w660804 p w658321 ι γ p₂' hγ]
    refine w768766 red N₀ four rat.form p₂ hσ hγ (y := w856600 ∘ w040275) ?_ ?_ w374330
    · obtain ⟨κ, w568087, hκ⟩ := w057762
      refine ⟨κ, w568087, hκ.trans (funext fun b => ?_)⟩
      simp only [Pi.smul_apply, Function.comp_apply, ← w330347, RingHom.comp_apply]
    · intro b b' hb hb'
      exact w392496 p (ι.comp w856600) p₁ b b' (fun h => hb (by simp [h])) (fun h => hb' (by simp [h]))
  · have s : ∑ p ∈ {2} ∪ S₁ ∪ S₂, Real.log p ≤ Real.log 2 + ∑ p ∈ S₁, Real.log p + ∑ p ∈ S₂, Real.log p := by
      refine (w708851 _ _).trans (add_le_add ((w708851 _ _).trans (le_of_eq ?_)) le_rfl)
      rw [Finset.sum_singleton, Nat.cast_ofNat]
    have card : (Fintype.card (w529675 (Fin g) 8) : ℝ) = 64 ^ g := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [← mul_pow]
      norm_num
    rw [card] at s₁
    have w460442 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have := arith.2 (Real.log 2) (∑ p ∈ S₁, Real.log p) (∑ p ∈ S₂, Real.log p) w460442 s₁
      (s₂.trans (by rw [hμ, w018422] at w739387; exact w739387))
    linarith

end w595962.v240081
