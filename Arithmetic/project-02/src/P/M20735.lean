import P.M22060

noncomputable section

namespace w439130.w893729.v037641

open Module

namespace v516291

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

lemma v006164 {X M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (h : ∀ η : ℝ, 0 < η → X ≤ M * (δ + η) ^ 2) : X ≤ 4 * M * δ ^ 2 := by
  rcases hδ.lt_or_eq with hδ | hδ
  · have := h δ hδ
    nlinarith
  · subst hδ
    by_contra hX
    push Not at hX
    have w966046 : 0 < X := by nlinarith
    have w458178 : 0 < min 1 (X / (M + 1)) := lt_min one_pos (div_pos w966046 (by linarith))
    have w387727 : min 1 (X / (M + 1)) ≤ 1 := min_le_left _ _
    have w527486 : min 1 (X / (M + 1)) ≤ X / (M + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at w527486
    have := h _ w458178
    nlinarith [mul_le_mul_of_nonneg_left w387727 (mul_nonneg hM w458178.le)]

lemma w440267 {ρ r1 t g d d1 δ η : ℝ} (hρ : 0 < ρ) (w846707 : 0 ≤ t) (w038255 : t ≤ r1)
    (hr1 : r1 ≤ ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : ρ * g - t * d ≤ δ)
    (h1 : δ - η ≤ ρ * d1 - r1 * d) : r1 * g ≤ t * d1 + (δ + η) := by
  have w535795 : 0 ≤ r1 := w846707.trans w038255
  have k : ρ * (r1 * g) ≤ ρ * (t * d1 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB w535795, mul_le_mul_of_nonneg_left h1 w846707,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - r1 + t) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ ρ - t) hη]
  exact le_of_mul_le_mul_left k hρ

lemma w304565 {r1 r2 u g d1 d2 δ η : ℝ} (hr1 : 0 ≤ r1) (w367731 : 0 < r2) (hu0 : 0 ≤ u)
    (hu1 : u ≤ r2) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hB : (r1 + r2) * (d1 + g) - (r1 + u) * (d1 + d2) ≤ δ)
    (h1 : δ - η ≤ (r1 + r2) * d1 - r1 * (d1 + d2)) : r2 * g ≤ u * d2 + (δ + η) := by
  have hρ : 0 < r1 + r2 := by linarith
  have k : (r1 + r2) * (r2 * g) ≤ (r1 + r2) * (u * d2 + (δ + η)) := by
    nlinarith [mul_le_mul_of_nonneg_left hB w367731.le,
      mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ r2 - u),
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + r2 - u) hδ,
      mul_nonneg (by linarith : (0:ℝ) ≤ r1 + u) hη]
  exact le_of_mul_le_mul_left k hρ

lemma v524025 {P P0 r1 r2 R C X d1 d2 w532075 E : ℝ} (hP0 : 0 < P0) (w717890 : P0 ≤ P) (hr1 : 1 ≤ r1)
    (w367731 : 1 ≤ r2) (hR : r1 + r2 ≤ R) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (w759487 : r1 * r2 * X = (r1 + r2) * r2 * d1 + (r1 + r2) * r1 * d2 + w532075)
    (h1 : P * d1 ≤ C * E) (h2 : P * d2 ≤ C * E) (h3 : P * w532075 ≤ E) :
    P0 * X ≤ (2 * R ^ 2 * C + 1) * E := by
  have w221876 : 0 ≤ R := by linarith
  have hCE : 0 ≤ C * E := mul_nonneg hC hE
  have w828179 : 0 ≤ R ^ 2 * (C * E) := mul_nonneg (sq_nonneg R) hCE
  rcases le_or_gt X 0 with hX | hX
  · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0.le, hX⟩)]
  · have hP : 0 < P := hP0.trans_le w717890
    have a1 : P0 * X ≤ P * X := mul_le_mul_of_nonneg_right w717890 hX.le
    have a2 : P * X ≤ P * (r1 * r2 * X) := by
      have h12 : 1 ≤ r1 * r2 := by nlinarith
      have : X ≤ r1 * r2 * X := by nlinarith
      exact mul_le_mul_of_nonneg_left this hP.le
    have a3 : P * (r1 * r2 * X) =
        (r1 + r2) * r2 * (P * d1) + (r1 + r2) * r1 * (P * d2) + P * w532075 := by
      rw [w759487]; ring
    have w747348 : (r1 + r2) * r2 ≤ R ^ 2 := by nlinarith
    have w583709 : (r1 + r2) * r1 ≤ R ^ 2 := by nlinarith
    have c1 : (r1 + r2) * r2 * (P * d1) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right w747348 hCE)
    have c2 : (r1 + r2) * r1 * (P * d2) ≤ R ^ 2 * (C * E) :=
      (mul_le_mul_of_nonneg_left h2 (by nlinarith)).trans (mul_le_mul_of_nonneg_right w583709 hCE)
    nlinarith

lemma w768924 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    (finrank K A : ℝ) ≤ finrank K B := by
  have := hf
  exact_mod_cast Submodule.finrank_mono h

lemma w445682 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) : 0 ≤ v857391 A B := by
  unfold v857391; linarith [w768924 hf h]

lemma w325898 (hf : Module.Finite K W) {A B C : Submodule K W} (h : B ≤ C) :
    v857391 A B ≤ v857391 A C := by
  unfold v857391; linarith [w768924 hf h]

lemma w762152 (A B C : Submodule K W) : v857391 A C = v857391 A B + v857391 B C := by
  unfold v857391; ring

lemma w424796 (hf : Module.Finite K W) {A B : Submodule K W} (h : A ≤ B) :
    ∃ n : ℕ, v857391 A B = n ∧ (n = 0 → A = B) := by
  have := hf
  have hm : finrank K A ≤ finrank K B := Submodule.finrank_mono h
  refine ⟨finrank K B - finrank K A, ?_, fun h0 => Submodule.eq_of_le_of_finrank_eq h (by omega)⟩
  unfold v857391; push_cast [hm]; ring

lemma w497174 (Z : w626514 K W N) (s : ℝ) (A B C : Submodule K W) :
    v201174 Z s A C = v201174 Z s A B + v201174 Z s B C := by
  simp only [v201174, map_sub]; ring

lemma w264658 {Z : w626514 K W N} (w512847 : Z.v602443) (a b : ℚ) (x y : N) :
    Z.B (a • x - b • y) (a • x - b • y) =
      (a : ℝ) ^ 2 * Z.B x x - 2 * a * b * Z.B x y + (b : ℝ) ^ 2 * Z.B y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  rw [w512847.symm y x]; ring

lemma w656373 (Z : w626514 K W N) (A B C : Submodule K W) (s : ℝ) (a b : ℚ) :
    Z.B Z.H (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) +
      s * Z.B Z.f (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) =
      a * v201174 Z s A B - b * v201174 Z s B C := by
  simp only [v201174, map_sub, map_smul, Rat.smul_def]; ring

lemma w636778 {Z : w626514 K W N} (w512847 : Z.v602443) (A B C : Submodule K W) (a b : ℚ)
    (ha : (a : ℝ) = v857391 B C) (hb : (b : ℝ) = v857391 A B) :
    v857391 A B * v857391 B C * w739387 Z A C = (v857391 A B + v857391 B C) * v857391 B C * w739387 Z A B +
      (v857391 A B + v857391 B C) * v857391 A B * w739387 Z B C +
      Z.B (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B))
        (a • (Z.c B - Z.c A) - b • (Z.c C - Z.c B)) := by
  rw [w264658 w512847, ha, hb]
  have hc : Z.c C - Z.c A = (Z.c B - Z.c A) + (Z.c C - Z.c B) := by abel
  have hr : v857391 A C = v857391 A B + v857391 B C := w762152 A B C
  simp only [w739387, hc, hr, map_add, LinearMap.add_apply]
  rw [w512847.symm (Z.c C - Z.c B) (Z.c B - Z.c A)]
  ring


lemma w873310 (Z : w626514 K W N) (w512847 : Z.v602443) {s : ℝ} (hs : 0 ≤ s) {A A' : Submodule K W}
    (w732227 : A ≤ A') (w264725 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      v857391 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ v857391 A A'' * Z.B Z.f (Z.c A' - Z.c A)) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * w739387 Z A A' ≤ 0 := by
  have hb := w512847.w758638 A A' w732227 w264725
  have hd : w739387 Z A A' ≤ 0 := by unfold w739387; linarith
  have hP0 : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [w512847.w455305.1, w512847.w455305.2]
  nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hP0, hd⟩)]

lemma v791119 (Z : w626514 K W N) (w512847 : Z.v602443) (he : 0 < Z.B Z.f Z.H)
    (hidx : ∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤
      (Z.B Z.H D + s * Z.B Z.f D) ^ 2)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (ih : ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' → v857391 A A' ≤ (r : ℝ) →
      (∀ A'', A ≤ A'' → A'' ≤ A' → v857391 A A' * v201174 Z s A A'' ≤ v857391 A A'' * v201174 Z s A A' + δ) →
      (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * w739387 Z A A' ≤ C * δ ^ 2)
    (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (A A' : Submodule K W) (w732227 : A ≤ A')
    (hr : v857391 A A' ≤ ((r + 1 : ℕ) : ℝ))
    (hyp : ∀ A'', A ≤ A'' → A'' ≤ A' → v857391 A A' * v201174 Z s A A'' ≤ v857391 A A'' * v201174 Z s A A' + δ) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * w739387 Z A A' ≤
      4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1) * δ ^ 2 := by
  have hf := w512847.fin
  push_cast at hr
  have hM : 0 ≤ 2 * ((r : ℝ) + 1) ^ 2 * C + 1 := by
    linarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]
  have w401770 : 0 ≤ v857391 A A' := w445682 hf w732227
  by_cases w264725 : ∀ A'', A ≤ A'' → A'' ≤ A' →
      v857391 A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ v857391 A A'' * Z.B Z.f (Z.c A' - Z.c A)
  · have := w873310 Z w512847 hs w732227 w264725
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM) (sq_nonneg δ)]
  push Not at w264725
  obtain ⟨w160042, w455118, w035723, w340674⟩ := w264725
  obtain ⟨e1, he1⟩ : ∃ e1 : Submodule K W → ℝ, ∀ B, e1 B =
      v857391 A A' * Z.B Z.f (Z.c B - Z.c A) - v857391 A B * Z.B Z.f (Z.c A' - Z.c A) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Submodule K W → ℝ, ∀ t B, x t B =
      v857391 A A' * v201174 Z t A B - v857391 A B * v201174 Z t A A' := ⟨_, fun _ _ => rfl⟩
  have w745081 : ∀ t B, x t B = x 0 B + t * e1 B := by
    intro t B; rw [hx, hx, he1]; simp only [v201174]; ring
  have w500233 : 0 < e1 w160042 := by rw [he1]; linarith
  obtain ⟨C0, w819175⟩ := w512847.bound
  obtain ⟨w686899, w266490, w222260⟩ : ∃ w686899 : ℝ, 0 ≤ w686899 ∧ ∀ B, A ≤ B → B ≤ A' → e1 B ≤ w686899 := by
    refine ⟨max (v857391 A A' * (C0 - Z.B Z.f (Z.c A)) + v857391 A A' * |Z.B Z.f (Z.c A' - Z.c A)|) 0,
      le_max_right _ _, fun B h1 h2 => ?_⟩
    refine le_trans ?_ (le_max_left _ _)
    have hsub : Z.B Z.f (Z.c B - Z.c A) = Z.B Z.f (Z.c B) - Z.B Z.f (Z.c A) := map_sub _ _ _
    have hr0 := w445682 hf h1
    have hr1 : v857391 A B ≤ v857391 A A' := w325898 hf h2
    rw [he1, hsub]
    linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right (w819175 B) (Z.B Z.f (Z.c A))) w401770,
      mul_le_mul_of_nonneg_left (neg_abs_le (Z.B Z.f (Z.c A' - Z.c A))) hr0,
      mul_le_mul_of_nonneg_right hr1 (abs_nonneg (Z.B Z.f (Z.c A' - Z.c A)))]
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, ∀ t, t ∈ S ↔ s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ :=
    ⟨{t | s ≤ t ∧ ∀ B, A ≤ B → B ≤ A' → x t B ≤ δ}, fun _ => Iff.rfl⟩
  have hsS : s ∈ S := (hS s).2 ⟨le_rfl, fun B h1 h2 => by rw [hx]; linarith [hyp B h1 h2]⟩
  have hbdd : BddAbove S := by
    refine ⟨(δ - x 0 w160042) / e1 w160042, fun t ht => ?_⟩
    have := ((hS t).1 ht).2 w160042 w455118 w035723
    rw [w745081 t w160042] at this
    rw [le_div_iff₀ w500233]; linarith
  have hs1 : s ≤ sSup S := le_csSup hbdd hsS
  have w445227 : ∀ B, A ≤ B → B ≤ A' → x (sSup S) B ≤ δ := by
    intro B h1 h2
    rcases le_or_gt (e1 B) 0 with hb | hb
    · have := ((hS s).1 hsS).2 B h1 h2
      rw [w745081 s B] at this; rw [w745081 (sSup S) B]
      linarith [mul_le_mul_of_nonpos_right hs1 hb]
    · have : sSup S ≤ (δ - x 0 B) / e1 B := by
        refine csSup_le ⟨s, hsS⟩ fun t ht => ?_
        have := ((hS t).1 ht).2 B h1 h2
        rw [w745081 t B] at this
        rw [le_div_iff₀ hb]; linarith
      rw [le_div_iff₀ hb] at this; rw [w745081 (sSup S) B]; linarith
  have w497691 : 0 ≤ sSup S := hs.trans hs1
  refine v006164 hM hδ fun η hη => ?_
  have ht : 0 < η / (w686899 + 1) := div_pos hη (by linarith)
  have w763924 : η / (w686899 + 1) * w686899 ≤ η := by
    have : η / (w686899 + 1) * (w686899 + 1) = η := div_mul_cancel₀ _ (by linarith)
    linarith
  have hnot : sSup S + η / (w686899 + 1) ∉ S := fun h => by
    have := le_csSup hbdd h; linarith
  rw [hS] at hnot
  push Not at hnot
  obtain ⟨B, hB1, w347809, w434634⟩ := hnot (by linarith)
  have hlo : δ - η ≤ x (sSup S) B := by
    rw [w745081 (sSup S) B]; rw [w745081 _ B] at w434634
    linarith [mul_le_mul_of_nonneg_left (w222260 B hB1 w347809) ht.le]
  have hhi : x (sSup S) B ≤ δ := w445227 B hB1 w347809
  obtain ⟨n1, hn1, w784579⟩ := w424796 hf hB1
  obtain ⟨w570428, hn2, w899341⟩ := w424796 hf w347809
  have hr1 : 1 ≤ v857391 A B := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · exfalso
      have hAB := w784579 h0
      subst hAB
      rw [hx] at w434634
      simp [v201174, v857391] at w434634
      linarith
    · rw [hn1]; exact_mod_cast h0
  have w367731 : 1 ≤ v857391 B A' := by
    rcases Nat.eq_zero_or_pos w570428 with h0 | h0
    · exfalso
      have hAB := w899341 h0
      subst hAB
      rw [hx, sub_self] at w434634
      linarith
    · rw [hn2]; exact_mod_cast h0
  have hsplit : v857391 A A' = v857391 A B + v857391 B A' := w762152 A B A'
  have w473643 : v201174 Z (sSup S) A A' = v201174 Z (sSup S) A B + v201174 Z (sSup S) B A' :=
    w497174 Z _ A B A'
  have w888618 := hlo
  rw [hx, hsplit, w473643] at w888618
  have w168975 := hhi
  rw [hx, hsplit, w473643] at w168975
  have ih1 := ih (sSup S) (δ + η) w497691 (by linarith) A B hB1 (by linarith)
    (fun B' h1 h2 => by
      have := w445227 B' h1 (h2.trans w347809)
      rw [hx] at this
      have hl := hlo
      rw [hx] at hl
      exact w440267 (by linarith) (w445682 hf h1) (w325898 hf h2) (by linarith) hδ hη.le
        this hl)
  have ih2 := ih (sSup S) (δ + η) w497691 (by linarith) B A' w347809 (by linarith)
    (fun B' h1 h2 => by
      have := w445227 B' (hB1.trans h1) h2
      rw [hx, hsplit, w473643, w497174 Z _ A B B', w762152 A B B'] at this
      have hu1 : v857391 B B' ≤ v857391 B A' := w325898 hf h2
      exact w304565 (by linarith) (by linarith) (w445682 hf h1) hu1 hδ hη.le this w888618)
  have ha : ((w570428 : ℚ) : ℝ) = v857391 B A' := by rw [hn2]; push_cast; rfl
  have hb : ((n1 : ℚ) : ℝ) = v857391 A B := by rw [hn1]; push_cast; rfl
  have w759487 := w636778 w512847 A B A' (w570428 : ℚ) (n1 : ℚ) ha hb
  have hxi := hidx (sSup S) w497691 ((w570428 : ℚ) • (Z.c B - Z.c A) - (n1 : ℚ) • (Z.c A' - Z.c B))
  rw [w656373 Z A B A' (sSup S) (w570428 : ℚ) (n1 : ℚ), ha, hb] at hxi
  have hsq : (v857391 B A' * v201174 Z (sSup S) A B - v857391 A B * v201174 Z (sSup S) B A') ^ 2 ≤ (δ + η) ^ 2 := by
    apply sq_le_sq' <;> linarith
  refine v524025 (P := Z.B Z.H Z.H + 2 * sSup S * Z.B Z.f Z.H)
    (by linarith [w512847.w455305.1, mul_nonneg hs he.le])
    (by linarith [mul_le_mul_of_nonneg_right hs1 he.le]) hr1 w367731 (by linarith) hC (sq_nonneg _)
    ?_ ih1 ih2 (hxi.trans hsq)
  exact w759487

end v516291

theorem v516291 : w063483 := by
  intro hI K W N _ _ _ _ _ Z w512847
  obtain ⟨he, hidx, -, -⟩ := hI K W N Z w512847
  intro r
  induction r with
  | zero =>
    refine ⟨0, le_refl _, fun s δ hs hδ A A' w732227 hr _ => ?_⟩
    have hr0 : v857391 A A' = 0 :=
      le_antisymm (by exact_mod_cast hr) (v516291.w445682 w512847.fin w732227)
    have := v516291.w873310 Z w512847 hs w732227 (fun B h1 h2 => by
      have hB : v857391 A B = 0 :=
        le_antisymm (hr0 ▸ v516291.w325898 w512847.fin h2) (v516291.w445682 w512847.fin h1)
      rw [hr0, hB]; simp)
    simpa using this
  | succ r ih =>
    obtain ⟨C, hC, w050874⟩ := ih
    refine ⟨4 * (2 * ((r : ℝ) + 1) ^ 2 * C + 1), ?_, fun s δ hs hδ A A' w732227 hr hyp =>
      v516291.v791119 Z w512847 he hidx r C hC w050874 s δ hs hδ A A' w732227 hr hyp⟩
    nlinarith [mul_nonneg (sq_nonneg ((r : ℝ) + 1)) hC]

end w439130.w893729.v037641
