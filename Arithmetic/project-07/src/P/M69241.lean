module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w351061 w439130.V.w618655 w387988.w233111

namespace w981062

private theorem w552000 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem w488754 {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ v319926 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _

private theorem w724234 {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), w887255 P t y ∧ w027929 P n) :
    ∃ (P : F[X][X]) (t y : K), w887255 P t y ∧ w027929 P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), w887255 P' t' y' → w027929 P' n →
        v319926 P ≤ max 0 (v319926 P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), w887255 P t y ∧ w027929 P n ∧
      v319926 P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (v319926 P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ v319926 P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem w564298 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem w833966 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (w833966 hG b).le hij

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (w496146 hG hij)

private theorem w877084 {G : ℕ → ℕ} (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem w475500 {G : ℕ → ℕ} (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem w114545 {G : ℕ → ℕ} (hG : w767388 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w579961 {G : ℕ → ℕ} (hG : w767388 G) {g : ℕ} (hg : 2 ≤ g) :
    w110500 g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem w276117 {G : ℕ → ℕ} (hG : w767388 G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := w114545 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact w877084 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := w877084 hG (w016201 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := w114545 hG h4
  have w911673 : G (G (n + 2 * G n)) ≤ G^[6] b := w114545 hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    w877084 hG (w016201 hG h4 (by norm_num)) w911673
  have w376869 : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := w114545 hG h7
  have w977972 : G (G n) ≤ G^[3] b := w114545 hG h2
  have w110434 : n + G (G n) ≤ G^[4] b := w877084 hG (w016201 hG h1 (by norm_num)) w977972
  have w095809 : G (n + G (G n)) ≤ G^[5] b := w114545 hG w110434
  exact w016201 hG (w877084 hG (w016201 hG w095809 (by norm_num)) w376869) (by norm_num)

private theorem v159485 {G : ℕ → ℕ} (hG : w767388 G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := w114545 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact w877084 hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := w877084 hG (w016201 hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := w114545 hG h4
  have w911673 : G (n + 2 * G n) + d ≤ G^[6] b :=
    w877084 hG h5 (w016201 hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := w114545 hG w911673
  have w376869 : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    w475500 hG (w016201 hG h2 (by norm_num)) h7
  have w004267 : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact w877084 hG w376869 w376869
  have w977972 : G n + d ≤ G^[3] b := w877084 hG h2 (w016201 hG h0 (by norm_num))
  have w110434 : G (G n + d) ≤ G^[4] b := w114545 hG w977972
  have w095809 : 2 + G (G n + d) ≤ G^[5] b :=
    w877084 hG (w016201 hG (show 2 ≤ G^[0] b from hb) (by norm_num)) w110434
  have w458281 : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact w877084 hG h5 h5
  have w754179 := w877084 hG (w016201 hG w095809 (by norm_num)) w004267
  exact w016201 hG (w877084 hG w754179 (w016201 hG w458281 (by norm_num))) (by norm_num)

end w981062

open w981062 in
theorem w831048 : w981062 := by
  intro w601432 G G' w922230 hL hK hF F _ _ K _ _ w459568 hg2 hN
  obtain ⟨hG, hGG'⟩ := w922230
  have w262360 := w564298 F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := w601432 F K w459568 hg2
  obtain ⟨P, t, y, hm, hdP, w159613⟩ := w724234 (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := w488754 P
  set n := w110500 (w236986 F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with w842274
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have w373821 := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) w459568 hg2 hm hdP le_rfl trivial
  set w940399 : ℝ := (G n : ℝ) * (1 + v319926 P + e₁) with w119781
  set T : Set (v566686 F K) := {O | ht (v080867 O t) ≤ w940399} with hT
  have w810971 : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (w236986 F K) :=
    (w276117 hG (w579961 hG hg2)).trans (hGG' _)
  have w725415 : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (v566686 F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + v319926 P + e₁) < ht (v080867 O t) + ht (v080867 O y)} := by
      intro O _
      by_cases hO : ht (v080867 O t) ≤ w940399
      · exact Or.inl hO
      · right
        have := w552000 (v080867 O y)
        change (G n : ℝ) * (1 + v319926 P + e₁) < ht (v080867 O t) + ht (v080867 O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (v566686 F K)).encard = (v566686 F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (v566686 F K).encard ≤ (G' (w236986 F K) : ℕ∞) := by
      calc (v566686 F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle w373821
        _ ≤ (G' (w236986 F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (w236986 F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have w875819 : (1 : ℝ) ≤ G n := by
    have := w833966 hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have w446405 : 0 ≤ e₁ := le_max_left _ _
  have w761161 : v319926 P ≤ w940399 := by rw [w119781]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) w940399 _ T
    w459568 hg2 hm hdP w761161 (fun O hO => hO) le_rfl trivial w725415 le_rfl
  have w928189 := w488754 P'
  have hmn : v319926 P ≤ v319926 P' + 1 :=
    (w159613 P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have w244023 : n ≤ G' (w236986 F K) :=
    (w579961 hG hg2).trans ((w496146 hG (b := w236986 F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (v159485 hG ((w579961 hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (w236986 F K)) (by omega)).trans (hGG' _)
  have w050874 : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (w236986 F K + d) := by exact_mod_cast hC
  obtain ⟨w142853, w912659⟩ := hd'
  refine ⟨P', t', y', hm', ⟨w142853.trans w244023, fun i => (w912659 i).trans w244023⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have w681563 : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have w157548 : w940399 / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + v319926 P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), w119781]
    push_cast
    nlinarith
  have w036682 : v319926 P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [w681563] at w157548
    linarith
  calc v319926 P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ w262360, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) w262360]
    _ ≤ G' (w236986 F K + d) * (1 + L) := mul_le_mul_of_nonneg_right w050874 (by linarith)

end w387988.w897473
