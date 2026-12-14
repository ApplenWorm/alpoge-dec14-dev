module
public import P.M15122
public import P.M13081
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w351061 w439130.V.w618655 w387988.w233111 w387988.w897473

def w118381 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b c : F) (H : ℕ), c ≠ 0 →
  ht c ≤ H → Real.log |(discr F : ℝ)| ≤ H → 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
    (w967160 a b c).encard ≤ G (finrank ℚ F + H)

private lemma w238895 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma w378470 {G : ℕ → ℕ} (hG : w767388 G) {x i : ℕ} (b j : ℕ) (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((w174552 G hG).2.2.2.1 i j b b hij le_rfl)

private lemma w094082 {G : ℕ → ℕ} (hG : w767388 G) (d H X B₀ B₁ w448691 : ℕ) (hX : X = G (2 * 10 ^ 6 + d))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (w954584 : w448691 = 100 * (1 + B₀ + B₁)) :
    max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 + (G (d + w448691) + G (d + w448691))) ≤ G^[99] (d + H) := by
  subst hX hB₀ hB₁ w954584
  obtain ⟨-, -, -, hmono, w252694, w004267, -⟩ := w174552 G hG
  set b := d + H
  have up : ∀ {x i : ℕ} (j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun j hx hij =>
    w378470 hG b j hx hij
  have hc : ∀ n ≤ 10 ^ 9, n ≤ G^[3] b := fun n hn => hn.trans (w004267 b)
  have hd : d ≤ G^[3] b := hmono 0 3 d b (by norm_num) (by omega)
  have hH : H ≤ G^[3] b := hmono 0 3 H b (by norm_num) (by omega)
  have s1 := (w252694 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) hd).1
  have w315688 := (w252694 4 b _ _ s1 s1).2.2.2.2.2
  have w385406 := (w252694 3 b _ _ (hc 1 (by norm_num)) hH).1
  have w694511 := (w252694 5 b _ _ (up 5 (hc 400 (by norm_num)) (by norm_num)) w315688).2.1
  have w102477 := (w252694 6 b _ _ w694511 (up 6 w385406 (by norm_num))).2.1
  have a1 := (w252694 3 b _ _ hH (hc 2400 (by norm_num))).1
  have w277002 := (w252694 7 b _ _ (up 7 a1 (by norm_num)) w102477).1
  have p2 := (w252694 5 b _ _ (up 5 (hc 2 (by norm_num)) (by norm_num)) w315688).2.1
  have w512176 := (w252694 6 b _ _ p2 (up 6 w385406 (by norm_num))).2.1
  have c1 := (w252694 8 b _ _ w277002 (up 8 hH (by norm_num))).1
  have c2 := (w252694 9 b _ _ c1 (up 9 w512176 (by norm_num))).1
  have w747348 := (w252694 10 b _ _ c2 (up 10 (hc 10 (by norm_num)) (by norm_num))).1
  have e1 := (w252694 8 b _ _ (up 8 (hc 1 (by norm_num)) (by norm_num)) w277002).1
  have e2 := (w252694 11 b _ _ (up 11 e1 (by norm_num)) w747348).1
  have hb := (w252694 12 b _ _ (up 12 (hc 100 (by norm_num)) (by norm_num)) e2).2.1
  have w117276 := (w252694 13 b _ _ (up 13 hd (by norm_num)) hb).1
  have gg := (w252694 14 b _ _ w117276 w117276).2.2.2.2.2
  have w805138 := (w252694 15 b _ _ gg gg).1
  have w763547 := (w252694 3 b _ _ (hc (2 * 10 ^ 6) (by norm_num)) (hc (2 * 10 ^ 6) (by norm_num))).2.2.2.2.2
  have w475049 := (w252694 4 b _ _ (up 4 (hc 2 (by norm_num)) (by norm_num)) w763547).2.1
  have w198026 := (w252694 5 b _ _ w475049 (up 5 (hc 20 (by norm_num)) (by norm_num))).1
  have w252336 := (w252694 5 b _ _ w475049 (up 5 (hc 25 (by norm_num)) (by norm_num))).1
  have tot := (w252694 16 b _ _ (up 16 w198026 (by norm_num)) w805138).1
  exact max_le (up 99 w252336 (by norm_num)) (up 99 tot (by norm_num))

private lemma w335558 (w580392 : w127424) (w621114 : w568987)
    (sum : w172136) {G : ℕ → ℕ} (facts : w171614 G) (fibre : w054166 G) {F : Type} [Field F]
    [NumberField F] {a b c : F} {H : ℕ} (hc : c ≠ 0) (w702812 : ht c ≤ H) (w226872 : Real.log |(discr F : ℝ)| ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) {X B₀ B₁ w448691 : ℕ} (hX : X = G (2 * 10 ^ 6 + finrank ℚ F))
    (hB₀ : B₀ = H + 2400 + 400 * X * (1 + H)) (hB₁ : B₁ = B₀ + H + 2 * X * (1 + H) + 10)
    (w954584 : w448691 = 100 * (1 + B₀ + B₁)) :
    (w967160 a b c).encard ≤ (max (2 * G (2 * 10 ^ 6) + 25) (2 * G (2 * 10 ^ 6) + 20 +
      (G (finrank ℚ F + w448691) + G (finrank ℚ F + w448691))) : ℕ) := by
  by_cases w740289 : (w967160 a b c).encard ≤ (2 * G (2 * 10 ^ 6) + 25 : ℕ)
  · exact w740289.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨u, hu, hab⟩ := w164774 w580392 w621114 sum fibre hc hΔ (not_le.1 w740289)
  rw [← hX] at hab
  set L := Real.log |(discr F : ℝ)|
  have w262360 : 0 ≤ L := w238895 F
  have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have w152520 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have w430777 : (X : ℝ) * (1 + L) ≤ X * (1 + H) := mul_le_mul_of_nonneg_left (by linarith) w966046
  have w064130 : (B₀ : ℝ) = H + 2400 + 400 * (X * (1 + H)) := by rw [hB₀]; push_cast; ring
  have w858562 : (B₁ : ℝ) = B₀ + H + 2 * (X * (1 + H)) + 10 := by rw [hB₁]; push_cast; ring
  have w095516 : (w448691 : ℝ) = 100 * (1 + B₀ + B₁) := by rw [w954584]; push_cast; ring
  have hab' : ht (u ^ 4 * a) + ht (u ^ 6 * b) ≤ (B₀ : ℝ) := by
    have e : 400 * (X : ℝ) * (1 + L) = 400 * (X * (1 + L)) := by ring
    rw [e] at hab
    linarith
  obtain ⟨w151962, -, hh⟩ := w580392
  have w721516 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  have w870431 : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 ≠ 0 := by
    rw [w721516]; exact mul_ne_zero (pow_ne_zero _ hu) hΔ
  have w399197 : ∀ p ∈ w967160 a b c, (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) +
      u ^ 6 * b ∧ w557612 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * p.1) = w557612 a b p.1 := by
    intro p hp
    have w459568 : (u ^ 3 * p.2) ^ 2 = (u ^ 2 * p.1) ^ 3 + u ^ 4 * a * (u ^ 2 * p.1) + u ^ 6 * b := by
      linear_combination u ^ 6 * hp.1
    exact ⟨w459568, (hh F a b p.1 p.2 hp.1 hΔ).2.2.1 u hu⟩
  have hsplit : w967160 a b c ⊆ {p ∈ w967160 a b c | (B₁ : ℝ) < w557612 a b p.1} ∪
      {p ∈ w967160 a b c | w557612 a b p.1 ≤ B₁} := fun p hp =>
    (lt_or_ge (B₁ : ℝ) (w557612 a b p.1)).elim (fun h => Or.inl ⟨hp, h⟩) fun h => Or.inr ⟨hp, h⟩
  have hhi : {p ∈ w967160 a b c | (B₁ : ℝ) < w557612 a b p.1}.encard ≤
      (2 * G (2 * 10 ^ 6) + 20 : ℕ) := by
    by_contra hlt
    have hinj : Set.InjOn (fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2))
        {p ∈ w967160 a b c | (B₁ : ℝ) < w557612 a b p.1} := by
      rintro ⟨x₁, y₁⟩ - ⟨x₂, y₂⟩ - h
      simp only [Prod.mk.injEq] at h
      rw [mul_left_cancel₀ (pow_ne_zero 2 hu) h.1, mul_left_cancel₀ (pow_ne_zero 3 hu) h.2]
    have hk : 10 ^ 4 * (199 + 1) = 2 * 10 ^ 6 := by norm_num
    obtain ⟨p, hpT, hp⟩ := sum G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L)) fibre 199 F
      (u ^ 4 * a) (u ^ 6 * b) c ((fun p : F × F => (u ^ 2 * p.1, u ^ 3 * p.2)) ''
        {p ∈ w967160 a b c | (B₁ : ℝ) < w557612 a b p.1}) trivial hc w870431 (by
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨(w399197 q hq.1).1, fun w w911673 hc' ha hb hw => hq.1.2 w u w911673 hc' ha hb ?_⟩
        rwa [← w721516])
      (by rw [hinj.encard_image, hk]; exact not_le.1 hlt)
    obtain ⟨q, hq, rfl⟩ := hpT
    rw [hk] at hp
    dsimp only at hp
    rw [(w399197 q hq.1).2, ← hX, max_eq_right (by positivity)] at hp
    have := hq.2
    push_cast at hp
    have w513282 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
    linarith
  have hlo : {p ∈ w967160 a b c | w557612 a b p.1 ≤ B₁}.encard ≤
      G (finrank ℚ F + w448691) + G (finrank ℚ F + w448691) := by
    have hN := (facts F).2 w448691
    refine (w822399 _ (fun x => x ^ 3 + a * x + b) {x : F | ht x ≤ w448691}
      (pow_ne_zero 2 hu) fun p hp => ⟨hp.1.1, ?_⟩).trans (add_le_add hN hN)
    obtain ⟨w459568, hw⟩ := w399197 p hp.1
    have h2 := (w621114 F _ _ _ _ w459568 w870431).1
    rw [hw] at h2
    have h3 := hp.2
    have h4 : 0 ≤ ht (u ^ 3 * p.2) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    show ht (u ^ 2 * p.1) ≤ (w448691 : ℝ)
    linarith
  calc (w967160 a b c).encard
      ≤ {p ∈ w967160 a b c | (B₁ : ℝ) < w557612 a b p.1}.encard +
        {p ∈ w967160 a b c | w557612 a b p.1 ≤ B₁}.encard :=
        (Set.encard_le_encard hsplit).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G (2 * 10 ^ 6) + 20 : ℕ) : ℕ∞) + (G (finrank ℚ F + w448691) + G (finrank ℚ F + w448691) : ℕ) := by
        gcongr
        exact_mod_cast hlo
    _ ≤ _ := by exact_mod_cast le_max_right _ _

theorem w330105 (w580392 : w127424) (w621114 : w568987) (sum : w172136)
    (G G' : ℕ → ℕ) (hL : Lift G G') (facts : w171614 G) (fibre : w054166 G) : w118381 G' := by
  intro F _ _ a b c H hc w702812 w226872 hΔ
  obtain ⟨X, hX⟩ : ∃ X, X = G (2 * 10 ^ 6 + finrank ℚ F) := ⟨_, rfl⟩
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = H + 2400 + 400 * X * (1 + H) := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁, B₁ = B₀ + H + 2 * X * (1 + H) + 10 := ⟨_, rfl⟩
  obtain ⟨w448691, w954584⟩ : ∃ w448691, w448691 = 100 * (1 + B₀ + B₁) := ⟨_, rfl⟩
  refine (w335558 w580392 w621114 sum facts fibre hc w702812 w226872 hΔ hX hB₀ hB₁ w954584).trans ?_
  exact_mod_cast (w094082 hL.1 _ H X B₀ B₁ w448691 hX hB₀ hB₁ w954584).trans (hL.2 _)

end w387988.Integral
