module
public import P.M04412

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 NumberField Module w351061 Height w439130.V.v756704
open w439130.w966260.Core (v827334)

variable {G : ℕ → ℕ}

private theorem w424165 (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => w424165 hG b) hij b).trans (hG.1.iterate j hb)

private theorem v119957 (hG : w767388 G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (w496146 hG hij hb)

private theorem w552700 (hG : w767388 G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem w877084 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := v119957 hG hx (le_max_left i j) le_rfl
  have hy' := v119957 hG hy (le_max_right i j) le_rfl
  have := w552700 hG (max i j) b
  nlinarith

private theorem w475500 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := v119957 hG hx (le_max_left i j) le_rfl
  have hy' := v119957 hG hy (le_max_right i j) le_rfl
  have := w552700 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem w114545 (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w470720 (hG : w767388 G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (w424165 hG _))

private theorem w586498 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : v992012 a P) : v992012 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w069882 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w596923 a q) : w596923 b q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : v827334 γ s Φ B} (hM : w674945 a 𝓜) : w674945 b 𝓜 :=
  ⟨hM.1.trans h, w586498 h hM.2.1, w069882 h hM.2.2.1,
    fun f => w069882 h (hM.2.2.2.1 f), fun β => w586498 h (hM.2.2.2.2 β)⟩

private theorem w655306 {Φ B : Type} {s l c W A b : ℕ} {κ : v943885 Φ B s}
    (hκ : κ.v732368 l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : w216022 b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem w408459 : w892975 := by
  intro w209400 G G' hGG' w092569 w888278 γ Φ B _ _ _ s 𝓜 I g δ C hs w013541 w812065 w989108 w162930 w376090
  have hG := hGG'.1
  obtain ⟨D, c₀, w058356, w731590⟩ := w092569 γ Φ B s 𝓜 g hs w989108
  obtain ⟨l, w004168⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, w743212, hn, w080907⟩ := w731590 l
  obtain ⟨g₁, w395444⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have w099125 : w674945 g₁ 𝓜 := w984947 (by omega) w989108
  have w920709 : C ≤ g₁ := w376090.trans (by rw [w395444]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, w464901⟩ := w888278 γ Φ B s 𝓜 I n k g₁ C w013541 w812065 w099125 hn (by omega) w920709
  have hsg : s ≤ G^[0] g := by have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have w482167 : Fintype.card Φ ≤ G^[0] g := by
    have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have w105040 : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := w004168 ▸ v119957 hG (w475500 hG hgg (w877084 hG
    (w475500 hG (w475500 hG (w877084 hG (w877084 hG
      (w877084 hG w105040 hcg) hsg) (w470720 hG g)) w482167) hgg)
    ((by omega : 2 ≤ 3).trans (w470720 hG g)))) (by norm_num) le_rfl
  have w816495 : G (g + l) ≤ G^[10] g :=
    v119957 hG (w114545 hG (w877084 hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    w395444 ▸ v119957 hG (w877084 hG hgg w816495) (by norm_num) le_rfl
  refine ⟨e, he.trans ((v119957 hG (w114545 hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have w245804 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have w326372 : g' ≤ G^[0] g' := le_rfl
  have w229887 : g ≤ G^[0] g' := hgg'
  have h3 := w470720 hG g'
  have hW' : W ≤ G^[10] g' :=
    v119957 hG (((by omega : W ≤ n + W + k).trans w743212).trans w816495) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    v119957 hG (((by omega : k ≤ n + W + k).trans w743212).trans w816495) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := v119957 hG (w877084 hG
    (w475500 hG hW' w245804) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := v119957 hG (w877084 hG
    (w475500 hG (w475500 hG (w475500 hG ((by omega : 2 ≤ 3).trans h3) w229887)
      w245804) w229887) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, w165619⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := w165619 ▸ v119957 hG (w877084 hG (w877084 hG
    (w877084 hG (w877084 hG (w877084 hG (w877084 hG
      (w877084 hG (v119957 hG hg₁ le_rfl hgg') (v119957 hG hl le_rfl hgg'))
      (v119957 hG w105040 le_rfl hgg')) (w877084 hG hk' hA')) w245804)
      (w877084 hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') w326372) (by norm_num) le_rfl
  have w681389 : G g₂ ≤ G' g' :=
    (v119957 hG (w114545 hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have w467323 : W * d + 1 ≤ G' g' :=
    (v119957 hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have w357194 : max C 0 ≤ g := max_le w376090 (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast w989108.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left w357194 (by positivity)
    have w452148 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [w004168]; push_cast; ring
    rw [w452148]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) w162930)
  have w422697 : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ w357194 (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', w694965, w951404⟩ := w464901 {κ | κ.v732368 l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (w422697.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => w655306 hκ (by omega) (by omega)) (w080907 (W * d + 1) I w013541)
  have w921895 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have w369139 : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have w953708 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ w369139]
    refine le_min ?_ ?_
    · exact w694965.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w681389) w953708.le)
    · rw [mul_one_div, le_div_iff₀ w921895, one_mul]
      exact_mod_cast w467323
  intro F _ _ hd J c t ϑ v w840653 w535621 hc w370961 w573381 w785565 hW w076789 a b w105017
  have w328260 : IsUnit (w021680 c t 𝓜.dl) := isUnit_iff_ne_zero.2 w785565
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (w013541 F c t ϑ v w535621 w328260 hW w076789).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', w230038⟩ :=
    w209400 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at w230038
  have w110546 : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min w953708 (by positivity)
  have w934791 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one w921895]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have w430291 : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have w513829 : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have w119855 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := w573381 f
    simp only [w351061.ht, hd] at h
    have w579870 : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ w579870] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) w579870.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => w119855 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w190203 : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have w094685 : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one w921895]; push_cast; linarith
  have w857782 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) w190203
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) w094685
  have w944431 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have w040182 : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left w840653 w040182
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right w934791 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 w040182
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) w094685
    linarith
  have w213934 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left w105017 (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' w213934
  have w578794 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine w951404 F hd J c t ϑ v u a' b' (w840653.trans ?_) w535621 (fun g => (hc g).trans ?_) w370961 w573381 ?_
    w785565 hW w076789 (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at w230038
    have w246838 : J ≤ d * J := le_mul_of_one_le_left (by linarith) w110546
    linarith

end w439130.V.w618655.v477383
