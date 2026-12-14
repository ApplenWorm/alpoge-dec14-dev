module
public import P.M15122
public import P.M03162
public import P.M85716
public import P.M72470
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

private lemma w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem w164774 (w580392 : w127424) (w621114 : w568987)
    (sum : w172136) {G : ℕ → ℕ} (fibre : w054166 G) {F : Type} [Field F] [NumberField F] {a b c : F}
    (hc : c ≠ 0) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hN : ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) < (w967160 a b c).encard) :
    ∃ u : F, u ≠ 0 ∧ ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤
      ht c + 2400 + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨w151962, -, hH⟩ := w580392
  set N₀ := 2 * G (2 * 10 ^ 6) + 20 with hN₀
  set S := {p ∈ w967160 a b c | p.1 ≠ 0 ∧ p.2 ≠ 0}
  have hS : (N₀ : ℕ∞) < S.encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have hsub : w967160 a b c ⊆ S ∪
        {p : F × F | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ (p.1 = 0 ∨ p.2 = 0)} := by
      intro p hp
      by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, by tauto⟩
    have : (w967160 a b c).encard ≤ ((2 * G (2 * 10 ^ 6) + 25 : ℕ) : ℕ∞) := by
      calc _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (N₀ : ℕ∞) + 5 := add_le_add hle (w028217 a b)
        _ = _ := by rw [hN₀]; push_cast; ring
    exact absurd hN (not_lt.mpr this)
  have w901280 : S.Nonempty := Set.encard_pos.mp (zero_le.trans_lt hS)
  have w459568 : ∀ p ∈ S, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b := fun p hp => hp.1.1
  set W := (fun p : F × F => w557612 a b p.1) '' S
  have w703229 : BddBelow W := ⟨0, by
    rintro _ ⟨p, hp, rfl⟩
    exact (hH F a b p.1 p.2 (w459568 p hp) hdisc).1⟩
  obtain ⟨_, ⟨P₀, hP₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (w901280.image _) (lt_add_one (sInf W))
  have hinf : ∀ p ∈ S, sInf W ≤ w557612 a b p.1 := fun p hp => csInf_le w703229 ⟨p, hp, rfl⟩
  set u := P₀.1 / P₀.2
  have hu : u ≠ 0 := div_ne_zero hP₀.2.1 hP₀.2.2
  have w121828 := (w621114 F a b P₀.1 P₀.2 (w459568 P₀ hP₀) hdisc).2
  have w331450 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) S := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ (pow_ne_zero _ hu) h.1, mul_left_cancel₀ (pow_ne_zero _ hu) h.2⟩
  have hT : ∀ p ∈ (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) '' S,
      p.2 ^ 2 = p.1 ^ 3 + u ^ 4 * a * p.1 + u ^ 6 * b ∧ ∀ w : FinitePlace F, w 6 = 1 → w c = 1 →
        w (u ^ 4 * a) ≤ 1 → w (u ^ 6 * b) ≤ 1 → w (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) = 1 →
          w p.1 ≤ 1 := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, fun w hw hw' ha hb hD => hp.1.2 w u hw hw' ha hb (by rw [← w331450]; exact hD)⟩
    dsimp only
    linear_combination u ^ 6 * w459568 p hp
  have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
  obtain ⟨_, ⟨p, hp, rfl⟩, w876976⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
    (u ^ 4 * a) (u ^ 6 * b) c _ trivial hc (by rw [w331450]; exact mul_ne_zero (pow_ne_zero _ hu) hdisc) hT
    (by rw [hinj.encard_image, hk]; exact hS)
  have hinv := (hH F a b p.1 p.2 (w459568 p hp) hdisc).2.2.1 u hu
  rw [hinv, hk] at w876976
  refine ⟨u, hu, ?_⟩
  set L := Real.log |(discr F : ℝ)|
  set E : ℝ := (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) with hE
  have w076856 : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) (by linarith [w564298 F])
  rw [max_eq_right w076856] at w876976
  have h1 := hinf p hp
  have w347544 : 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) * (1 + L) = 400 * E := by rw [hE]; ring
  rw [w347544]
  push_cast at w876976
  linarith

private lemma v119957 {G : ℕ → ℕ} (hG : w767388 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((w174552 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma w570977 {G : ℕ → ℕ} (hG : w767388 G) (d : ℕ) :
    2400 + 400 * G (2 * 10 ^ 6 + d) ≤ G^[99] d := by
  obtain ⟨-, -, -, hmono, w252694, w004267, -⟩ := w174552 G hG
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] d := fun n hn => hn.trans (w004267 d)
  have hd : d ≤ G^[3] d := hmono 0 3 d d (by norm_num) le_rfl
  have h4 := (w252694 3 d _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have h5 := (w252694 4 d _ _ h4 h4).2.2.2.2.2
  have w911673 := (w252694 5 d _ _ (v119957 hG d 5 (hc 400 (by norm_num)) (by norm_num)) h5).2.1
  have h7 := (w252694 6 d _ _ (v119957 hG d 6 (hc 2400 (by norm_num)) (by norm_num)) w911673).1
  exact v119957 hG d 99 h7 (by norm_num)

private lemma w876439 {G : ℕ → ℕ} (hG : w767388 G) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) ≤ G^[99] 0 := by
  obtain ⟨-, -, -, -, w252694, w004267, -⟩ := w174552 G hG
  have up := fun {x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] 0) (hij : i ≤ j) => v119957 hG 0 j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] 0 := fun n hn => hn.trans (w004267 0)
  have w763547 := (w252694 3 0 _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have w315688 := (w252694 3 0 _ _ (hc (2 * 10 ^ 6 + 1) (by norm_num)) (hc 0 (by norm_num))).2.2.2.2.2
  have w277002 := (w252694 5 0 _ _ (up 5 (hc 2400 (by norm_num)) (by norm_num))
    (w252694 4 0 _ _ (up 4 (hc 400 (by norm_num)) (by norm_num)) w315688).2.1).1
  have w838305 := (w252694 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) w315688).2.1
  have w747348 := (w252694 7 0 _ _ (w252694 6 0 _ _ w277002 (up 6 w838305 (by norm_num))).1 (up 7 (hc 10 (by norm_num)) (by norm_num))).1
  have s1 := (w252694 7 0 _ _ (up 7 (hc 1 (by norm_num)) (by norm_num)) (up 7 w277002 (by norm_num))).1
  have s2 := (w252694 8 0 _ _ s1 w747348).1
  have hH := (w252694 9 0 _ _ (up 9 (hc 100 (by norm_num)) (by norm_num)) s2).2.1
  have g1 := (w252694 10 0 _ _ (up 10 (hc 1 (by norm_num)) (by norm_num)) hH).1
  have w721260 := (w252694 11 0 _ _ g1 g1).2.2.2.2.2
  have gg := (w252694 12 0 _ _ w721260 w721260).1
  have w475049 := (w252694 4 0 _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) w763547).2.1
  have w198026 := (w252694 5 0 _ _ w475049 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have w252336 := (w252694 5 0 _ _ w475049 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (w252694 13 0 _ _ (up 13 w198026 (by norm_num)) gg).1
  exact max_le (up 99 w252336 (by norm_num)) (up 99 tot (by norm_num))

private lemma w791004 (w580392 : w127424) (w621114 : w568987)
    (sum : w172136) {G : ℕ → ℕ} (facts : w171614 G) (fibre : w054166 G) {a b : ℚ}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (w967160 a b 1).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) + (2400 + 400 * G (2 * 10 ^ 6 + 1) +
        2 * G (2 * 10 ^ 6 + 1) + 10))) + G (1 + 100 * (1 + (2400 + 400 * G (2 * 10 ^ 6 + 1)) +
          (2400 + 400 * G (2 * 10 ^ 6 + 1) + 2 * G (2 * 10 ^ 6 + 1) + 10))))) : ℕ) := by
  set X := G (2 * 10 ^ 6 + 1)
  set B₀ := 2400 + 400 * X
  set B₁ := B₀ + 2 * X + 10
  set w448691 := 100 * (1 + B₀ + B₁)
  by_cases w740289 : (w967160 a b 1).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact w740289.trans (by exact_mod_cast le_max_left _ _)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hL : Real.log |(discr ℚ : ℝ)| = 0 := by rw [discr_rat]; simp
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, logHeight₁_one]
  obtain ⟨u, hu, hab⟩ := w164774 w580392 w621114 sum fibre one_ne_zero hΔ (not_le.1 w740289)
  rw [hd, hL, h1] at hab
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : ((B₀ : ℕ) : ℝ) = 2400 + 400 * (G (2 * 10 ^ 6 + 1) : ℝ) := by simp only [B₀, X]; norm_cast
    rw [e]; linarith
  obtain ⟨w151962, -, hh⟩ := w580392
  have w721516 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have w870431 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [w721516]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have w399197 : ∀ p ∈ w967160 a b 1, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ w557612 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = w557612 a b p.1 := by
    intro p hp
    have w459568 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨w459568, (hh ℚ a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : w967160 a b 1 ⊆ {p ∈ w967160 a b 1 | (B₁ : ℝ) < w557612 a b p.1} ∪
      {p ∈ w967160 a b 1 | w557612 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (w557612 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ w967160 a b 1 | (B₁ : ℝ) < w557612 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ w967160 a b 1 | (B₁ : ℝ) < w557612 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 ℚ
      (u ^ 4 * a) (u ^ 6 * b) 1 ((fun p : ℚ × ℚ => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ w967160 a b 1 | (B₁ : ℝ) < w557612 a b p.1}) trivial one_ne_zero w870431 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(w399197 q hq.1).1, fun w w911673 hc' ha hb hw => hq.1.2 w u w911673 hc' ha hb ?_⟩
        rwa [← w721516])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk, hd, hL, h1] at hp
    dsimp only at hp
    rw [(w399197 q hq.1).2] at hp
    have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    rw [max_eq_right (by positivity)] at hp
    have := hq.2
    simp only [B₁, B₀, X] at this hab'
    push_cast at this hab' hp
    linarith
  have hlo : {p ∈ w967160 a b 1 | w557612 a b p.1 ≤ B₁}.encard ≤ G (1 + w448691) + G (1 + w448691) := by
    have hN := (facts ℚ).2 w448691
    rw [hd] at hN
    refine (w822399 _ (fun x => x ^ 3 + a * x + b) {x : ℚ | ht x ≤ w448691}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨w459568, hw⟩ := w399197 p hp.1
    have h2 := (w621114 ℚ _ _ _ _ w459568 w870431).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (w448691 : ℝ)
    simp only [w448691]
    push_cast
    linarith
  calc (w967160 a b 1).encard
      ≤ {p ∈ w967160 a b 1 | (B₁ : ℝ) < w557612 a b p.1}.encard +
        {p ∈ w967160 a b 1 | w557612 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (1 + w448691) + G (1 + w448691) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem w906737 : w967307 := by
  intro w580392 w621114 sum G G' hlift facts fibre
  have hG := hlift.1
  have w285666 : 2 * G (2 * 10 ^ 6) + 25 ≤ G' 0 := by
    have := (w570977 hG 0).trans (hlift.2 0)
    simp only [add_zero] at this
    omega
  refine ⟨fun a b hΔ w418967 => ?_, fun F _ _ a b c hc hΔ hN => ?_⟩
  · have w424889 : 4 * (a : ℚ) ^ 3 + 27 * (b : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hΔ
    refine (Set.encard_le_encard (w313468                        w418967)).trans
      ((w791004 w580392 w621114 sum                              facts fibre w424889).trans ?_)
    exact_mod_cast (w876439 hG).trans (hlift.2 0)
  · obtain ⟨u, hu, h⟩ := w164774 w580392 w621114 sum fibre hc hΔ
      (lt_of_le_of_lt (by exact_mod_cast w285666) hN)
    refine ⟨u, hu, h.trans ?_⟩
    have hL := w564298 F
    have hK : (2400 : ℝ) + 400 * (G (2 * 10 ^ 6 + finrank ℚ F) : ℝ) ≤ G' (finrank ℚ F) := by
      exact_mod_cast (w570977 hG _).trans (hlift.2 _)
    have hX : (0 : ℝ) ≤ G (2 * 10 ^ 6 + finrank ℚ F) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)]

end w387988.Integral
