import P.M39165
import P.M35996

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 NumberField Module w351061 Height w439130.V
open w439130.w966260.Core (v827334)
open w439130.V.v756704 (v943885 w787351)
open w439130.V.w618655 (w767388 v992012 w674945)

private def w664854 (g D c s m : ℕ) : ℕ := g * ((D + c + s + 3) * m * g + 2)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} {𝓜 : v827334 γ s Φ B}
    {g g' : ℕ} (h : w674945 g 𝓜) (hg : g ≤ g') : w674945 g' 𝓜 :=
  ⟨h.1.trans hg, w586498 h.2.1 hg, ⟨h.2.2.1.1.trans hg, fun k => w586498 (h.2.2.1.2 k) hg⟩,
    fun f => ⟨(h.2.2.2.1 f).1.trans hg, fun k => w586498 ((h.2.2.2.1 f).2 k) hg⟩,
    fun β => w586498 (h.2.2.2.2 β) hg⟩

private theorem v119957 {G : ℕ → ℕ} (hG : w767388 G) {b x : ℕ} (hx : x ≤ b) (i : ℕ) : x ≤ G^[i] b :=
  hx.trans (hG.w016201 i b)

private theorem w607200 {G : ℕ → ℕ} (hG : w767388 G) (i b : ℕ) : 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have := hG.w188650 (G^[i] b)
  omega

private theorem w020809 {G : ℕ → ℕ} (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.v707039 hx (hG.up hy hji)

private theorem w141145 {G : ℕ → ℕ} (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[j] b) (hy : y ≤ G^[i] b)
    (hji : j ≤ i) : x + y ≤ G^[i + 1] b :=
  hG.v707039 (hG.up hx hji) hy

private theorem w009735 {G : ℕ → ℕ} (hG : w767388 G) {g D c s m b : ℕ} (hg : g ≤ b) (w058356 : D + c ≤ G g)
    (hs : s ≤ b) (hm : m ≤ b) : w664854 g D c s m ≤ G^[7] b := by
  have h1 : D + c ≤ G^[1] b := by
    rw [Function.iterate_one]; exact w058356.trans (hG.1 hg)
  have h2 : D + c + s ≤ G^[2] b := w020809 hG h1 (v119957 hG hs 0) (by norm_num)
  have h3 : D + c + s + 3 ≤ G^[3] b := hG.v707039 h2 ((by norm_num : 3 ≤ 1000).trans (hG.w397981 b))
  have h4 : (D + c + s + 3) * m ≤ G^[4] b := hG.v904578 h3 (v119957 hG hm 3)
  have h5 : (D + c + s + 3) * m * g ≤ G^[5] b := hG.v904578 h4 (v119957 hG hg 4)
  have w911673 : (D + c + s + 3) * m * g + 2 ≤ G^[6] b := hG.v707039 h5 (w607200 hG 4 b)
  exact hG.v904578 (v119957 hG hg 6) w911673

private theorem w100960 {G : ℕ → ℕ} (hG : w767388 G) {g l b : ℕ} (hg : g ≤ b) (hl : l ≤ G^[7] b) :
    G (g + l) ≤ G^[9] b ∧ g + G (g + l) ≤ G^[10] b ∧ G (g + G (g + l)) ≤ G^[11] b := by
  have w376869 : g + l ≤ G^[8] b := w141145 hG (v119957 hG hg 0) hl (by norm_num)
  have w004267 : G (g + l) ≤ G^[9] b := hG.v073861 w376869
  have w754179 : g + G (g + l) ≤ G^[10] b := w141145 hG (v119957 hG hg 0) w004267 (by norm_num)
  exact ⟨w004267, w754179, hG.v073861 w754179⟩

private theorem w201237 {G : ℕ → ℕ} (hG : w767388 G) {g m b : ℕ} (hg : g ≤ b) (hm : m ≤ b) :
    3 * m * g + 4 ≤ G^[5] b := by
  have h2 : 3 * m ≤ G^[3] b :=
    hG.v904578 ((by norm_num : 3 ≤ 1000).trans (hG.w397981 b)) (v119957 hG hm 2)
  have h3 : 3 * m * g ≤ G^[4] b := hG.v904578 h2 (v119957 hG hg 3)
  have h4 : 4 ≤ G^[4] b := hG.up ((by norm_num : 4 ≤ 1000).trans (hG.w397981 b)) (by norm_num)
  exact hG.v707039 h3 h4

private theorem w047669 {G : ℕ → ℕ} (hG : w767388 G) {g g' m D l k W A C₁ : ℕ} (hg : g ≤ g') (hm : m ≤ g')
    (hD : D ≤ G g) (hl : l ≤ G^[7] g') (w074345 : k + W ≤ G (g + l)) (hA : A = W + 1) (hC₁ : C₁ = 3 * m * g + 4) :
    G (g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1) ≤ G^[19] g' := by
  obtain ⟨w004267, w754179, -⟩ := w100960 hG hg hl
  have hk : k ≤ G^[9] g' := le_trans (by omega) w004267
  have hW : W ≤ G^[9] g' := le_trans (by omega) w004267
  have hA' : A ≤ G^[10] g' := by
    rw [hA]
    exact hG.v707039 hW ((by norm_num : 1 ≤ 2).trans (w607200 hG 8 g'))
  have hD' : D ≤ G^[1] g' := by rw [Function.iterate_one]; exact hD.trans (hG.1 hg)
  have hC' : C₁ ≤ G^[5] g' := hC₁ ▸ w201237 hG hg hm
  have s1 : g' + (g + G (g + l)) ≤ G^[11] g' := w141145 hG (v119957 hG le_rfl 0) w754179 (by norm_num)
  have s2 : g' + (g + G (g + l)) + l ≤ G^[12] g' := w020809 hG s1 hl (by norm_num)
  have w624511 : g' + (g + G (g + l)) + l + D ≤ G^[13] g' := w020809 hG s2 hD' (by norm_num)
  have w886459 : g' + (g + G (g + l)) + l + D + (k + A) ≤ G^[14] g' :=
    w020809 hG w624511 (w141145 hG hk hA' (by norm_num)) (by norm_num)
  have w407511 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ ≤ G^[15] g' := w020809 hG w886459 hC' (by norm_num)
  have w215507 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W ≤ G^[16] g' := w020809 hG w407511 hW (by norm_num)
  have w550863 : g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 ≤ G^[17] g' :=
    hG.v707039 w215507 ((by norm_num : 1 ≤ 2).trans (w607200 hG 15 g'))
  exact hG.up (hG.v073861 w550863) (by norm_num)

private theorem w114363 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
  exact h2.trans (h1.trans (hG.2 b))

theorem w002343 : w682526 := by
  intro w189319 w209400 G G' hG w092569 w888278 γ Φ B _ _ _ s 𝓜 I g δ C hs w013541 w812065 w860498 hδ hC
  have w779249 : w767388 G := hG.1
  obtain ⟨D, c₀, w058356, w080907⟩ := w092569 γ Φ B s 𝓜 g hs w860498
  have hsg : s ≤ g := by have := w860498.1; omega
  have w482167 : Fintype.card Φ ≤ g := by have := w860498.1; omega
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w376090 : max C 0 ≤ g := max_le hC hg0
  obtain ⟨l, w004168⟩ : ∃ l, l = w664854 g D c₀ s (Fintype.card Φ) := ⟨_, rfl⟩
  have hl : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ := by positivity
    have e1 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [w004168, w664854]; push_cast; ring
    rw [e1]
    have h2 := mul_le_mul_of_nonneg_left w376090 hX
    have h3 : (0 : ℝ) ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left hδ h3
    rw [mul_one] at h4
    linarith
  obtain ⟨n, W, k, w743212, hn, w624420⟩ := w080907 l
  have w618864 : g ≤ g + G (g + l) := Nat.le_add_right _ _
  obtain ⟨e, he, hF⟩ := w888278 γ Φ B s 𝓜 I n k (g + G (g + l)) C w013541 w812065 (w984947 w860498 w618864) hn
    (by omega) (hC.trans (by exact_mod_cast w618864))
  refine ⟨e, he.trans (hG.le (w100960 w779249 le_rfl (w004168 ▸ w009735 w779249 le_rfl w058356 hsg w482167)).2.2
    (by norm_num)), fun g' r hg' hr => ?_⟩
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.mp h)
    linarith
  have w337364 : l ≤ G^[7] g' := w004168 ▸ w009735 w779249 (by omega) w058356 (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = W + 1 := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 3 * Fintype.card Φ * g + 4 := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = g' + (g + G (g + l)) + l + D + (k + A) + C₁ + W + 1 := ⟨_, rfl⟩
  have hG₂ : G g₂ ≤ G' g' :=
    hG.le (hg₂ ▸ w047669 w779249 (by omega) (by omega) (le_trans (by omega) w058356) w337364 (by omega) hA hC₁)
      (by norm_num)
  have hsize : ∀ κ ∈ {κ : v943885 Φ B s | κ.v732368 l c₀ W A}, w618655.v477383.w216022 g₂ κ := by
    intro κ hκ
    obtain ⟨w347896, hκ⟩ := hκ
    refine ⟨fun i => (w347896 i).trans (by omega), ?_⟩
    rcases hκ with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := min_le_right (l + c₀ + ∑ i, (κ.e i).natAbs) W
      omega
    · omega
  have hmax : max k A ≤ k + A := max_le (by omega) (by omega)
  have w480049 : (g' : ℝ) ≤ g₂ := by exact_mod_cast (show g' ≤ g₂ by omega)
  obtain ⟨ρ', w694965, w951404⟩ := hF {κ | κ.v732368 l c₀ W A} l D (max k A) g₂ (C₁ : ℝ) r (by omega)
    (by exact_mod_cast (show C₁ ≤ g₂ by omega))
    (by have := mul_le_mul_of_nonneg_right w480049 hr0.le; linarith) hsize (w624420 A I w013541)
  have w953708 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.mp h)
    linarith
  have w546108 : (0 : ℝ) < 3 * W + 1 := by positivity
  have w541321 : (3 * W + 1 : ℝ) ≤ G' g' := by
    have := w114363 w779249 g₂
    exact_mod_cast (show 3 * W + 1 ≤ G' g' by omega)
  have w633919 : (G g₂ : ℝ) ≤ G' g' := by exact_mod_cast hG₂
  have w732275 : 1 ≤ G' g' := by have := w779249.v269580 g₂; omega
  refine ⟨min ρ' (1 / (3 * W + 1 : ℝ)), ?_, ?_⟩
  · rcases min_cases ρ' (1 / (3 * W + 1 : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · have := mul_le_mul_of_nonneg_right w633919 w953708.le
      linarith
    · rw [mul_one_div, le_div_iff₀ w546108]; linarith
  intro F _ _ J c t ϑ v w840653 w535621 hc w370961 w573381 w785565 hW w076789 a b w105017
  have w328260 : IsUnit (w021680 c t 𝓜.dl) := isUnit_iff_ne_zero.2 w785565
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (w013541 F c t ϑ v w535621 w328260 hW w076789).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', w230038⟩ :=
    w209400 γ Φ B s 𝓜 l D c₀ W A (by omega) F v a b hInv
  have w110546 : (1 : ℝ) ≤ finrank ℚ F := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    exact_mod_cast this
  obtain ⟨w776787, w197474⟩ := w189319 F
  have hm0 : 0 < min ρ' (1 / (3 * W + 1 : ℝ)) := lt_min w953708 (by positivity)
  have w209920 : min ρ' (1 / (3 * W + 1 : ℝ)) ≤ 1 / (3 * W + 1 : ℝ) := min_le_right _ _
  have w537358 : 1 / (3 * W + 1 : ℝ) ≤ 1 := by
    rw [div_le_one w546108]
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    linarith
  have w430291 : 1 ≤ min ρ' (1 / (3 * W + 1 : ℝ)) * J := ((w197474 _).1).trans w840653
  have w632629 : 0 < J := by
    rcases le_or_gt J 0 with w632629 | w632629
    · linarith [mul_nonpos_of_nonneg_of_nonpos hm0.le w632629]
    · exact w632629
  have w481994 : (3 * W + 1 : ℝ) ≤ J := by
    have h1 : 1 ≤ 1 / (3 * W + 1 : ℝ) * J := w430291.trans (mul_le_mul_of_nonneg_right w209920 w632629.le)
    rw [one_div_mul_eq_div, le_div_iff₀ w546108, one_mul] at h1
    exact h1
  have w542088 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ J := by
    have := mul_le_mul_of_nonneg_right (w209920.trans w537358) w632629.le
    linarith
  have w906088 : min ρ' (1 / (3 * W + 1 : ℝ)) * J ≤ ρ' * J := mul_le_mul_of_nonneg_right (min_le_left _ _) w632629.le
  have hFE : w697787 F ≤ J := by
    rw [← w776787]
    exact (((w197474 1).2.2 _ w732275).trans w840653).trans w542088
  have w579870 : (0 : ℝ) < finrank ℚ F := by linarith
  have w119855 : ∀ f, logHeight₁ (v f) ≤ finrank ℚ F * max C 0 * J := by
    intro f
    have h := w573381 f
    simp only [w351061.ht] at h
    rw [div_le_iff₀ w579870] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg w632629.le w579870.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * finrank ℚ F * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (finrank ℚ F : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => w119855 f
      _ = Fintype.card Φ * finrank ℚ F * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w497699 : ∑ f, ht (v f) ≤ Fintype.card Φ * g * J := by
    calc ∑ f, ht (v f) ≤ ∑ _f : Φ, (g : ℝ) * J :=
          Finset.sum_le_sum fun f _ => (w573381 f).trans (mul_le_mul_of_nonneg_right hC w632629.le)
      _ = Fintype.card Φ * g * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w447083 : (A : ℝ) = W + 1 := by rw [hA]; push_cast; ring
  have w921895 : (0 : ℝ) < A := by rw [w447083]; positivity
  have w190203 : (0 : ℝ) ≤ (W : ℝ) / (A : ℝ) := by positivity
  have w094685 : (W : ℝ) / (A : ℝ) ≤ 1 := by
    rw [div_le_one w921895, w447083]; linarith
  have w857782 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) ≤
      3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := by
    have e1 : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) / (A : ℝ))
        ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * ((W : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) w190203
      _ ≤ 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) * 1 := mul_le_mul_of_nonneg_left w094685 (by positivity)
      _ = 3 * (Fintype.card Φ * finrank ℚ F * max C 0 * J) := mul_one _
  have w944431 : (W : ℝ) * (3 * finrank ℚ F) ≤ finrank ℚ F * J := by
    have := mul_le_mul_of_nonneg_left w481994 w579870.le
    linarith
  have w213934 : (0 : ℝ) ≤ finrank ℚ F * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left w105017 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl w213934
  have w578794 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine w951404 F J c t ϑ v u a' b' (((w197474 _).2.2 _ hG₂).trans (w840653.trans w906088)) w535621
    (fun g => (hc g).trans w906088) w370961 w573381 ?_ w785565 hW w076789
    (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · intro j
    refine (hu j).trans ?_
    have w081201 : (C₁ : ℝ) = 3 * Fintype.card Φ * g + 4 := by rw [hC₁]; push_cast; ring
    rw [w081201]
    linarith
  · have hsplit : (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ) + 3 * finrank ℚ F) =
        (W : ℝ) * (3 * (∑ f, logHeight₁ (v f)) / (A : ℝ)) + (W : ℝ) * (3 * finrank ℚ F) := by ring
    rw [hsplit] at w230038
    linarith

end w439130.w906888.w487073.w451509
