module
public import P.M20624

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w571622

open Height MvPolynomial Module NumberField w439130.V.w618655

theorem w584262 {g n D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    4 * g ^ 4 + 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ w368497 g n ∧
      2 * (n + 1) * D ≤ w368497 g n + 1 := by
  have hg3 : g ^ 3 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have w504046 : g ^ 4 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 4).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have w578508 : g ^ 7 ≤ (g + 1) ^ 8 :=
    (Nat.pow_le_pow_left (Nat.le_succ g) 7).trans (Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num))
  have e1 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ 2 * (n + 1) * (8 * g ^ 4 + 1) * (2 * g ^ 3) :=
    Nat.mul_le_mul_left _ hD
  have e2 : 2 * (n + 1) * D ≤ 2 * (n + 1) * (2 * g ^ 3) := Nat.mul_le_mul_left _ hD
  have w207706 := Nat.mul_le_mul_left (n + 1) hg3
  have w816711 := Nat.mul_le_mul_left (n + 1) w504046
  have w544219 := Nat.mul_le_mul_left (n + 1) w578508
  unfold w368497
  constructor
  · nlinarith
  · nlinarith

theorem w692684 {G : ℕ → ℕ} (hG : w767388 G) {g n M D : ℕ} (hD : D ≤ 2 * g ^ 3) :
    (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + w368497 g n + M) +
      w336478 g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[99] (g + n + M) := by
  set b := g + n + M with hb
  have hk : 1000 ≤ G^[2] b := hG.w397981 b
  have c : ∀ k, k ≤ 1000 → ∀ i, 2 ≤ i → k ≤ G^[i] b := fun k hk' i hi => hG.up (hk'.trans hk) hi
  have hgb : g ≤ G^[2] b := le_trans (by omega) (hG.w016201 2 b)
  have hMb : M ≤ G^[2] b := le_trans (by omega) (hG.w016201 2 b)
  have hn1 : n + 1 ≤ G^[2] b := le_trans (by omega) (hG.w877084 2 b)
  have w969539 : g ^ 4 ≤ G^[3] b := hG.v049081 hgb (c 4 (by norm_num) 2 le_rfl)
  have w731638 : g ^ 3 ≤ G^[3] b := hG.v049081 hgb (c 3 (by norm_num) 2 le_rfl)
  have w886459 : 4 * g ^ 4 ≤ G^[4] b := hG.v904578 (c 4 (by norm_num) 3 (by norm_num)) w969539
  have w384949 : D ≤ G^[4] b := hD.trans (hG.v904578 (c 2 (by norm_num) 3 (by norm_num)) w731638)
  have w799655 : D + 1 ≤ G^[5] b := hG.v707039 w384949 (c 1 (by norm_num) 4 (by norm_num))
  have w734877 : 8 * g ^ 4 ≤ G^[4] b := hG.v904578 (c 8 (by norm_num) 3 (by norm_num)) w969539
  have w089285 : 8 * g ^ 4 + 1 ≤ G^[5] b := hG.v707039 w734877 (c 1 (by norm_num) 4 (by norm_num))
  have w074350 : 2 * (n + 1) ≤ G^[3] b := hG.v904578 (c 2 (by norm_num) 2 le_rfl) hn1
  have w399601 : 2 * (n + 1) * (8 * g ^ 4 + 1) ≤ G^[6] b := hG.v904578 (hG.up w074350 (by norm_num)) w089285
  have w461296 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D ≤ G^[7] b := hG.v904578 w399601 (hG.up w384949 (by norm_num))
  have w629983 : 2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1 ≤ G^[8] b := hG.v707039 w461296 (c 1 (by norm_num) 7 (by norm_num))
  have g1 : g + 1 ≤ G^[3] b := hG.v707039 hgb (c 1 (by norm_num) 2 le_rfl)
  have w817409 : (g + 1) ^ 8 ≤ G^[4] b := hG.v049081 g1 (c 8 (by norm_num) 3 (by norm_num))
  have w715732 : 100 * (g + 1) ^ 8 ≤ G^[5] b := hG.v904578 (c 100 (by norm_num) 4 (by norm_num)) w817409
  have hn' : w368497 g n ≤ G^[6] b := hG.v904578 w715732 (hG.up hn1 (by norm_num))
  have hb' : g + w368497 g n + M ≤ G^[8] b :=
    hG.v707039 (hG.v707039 (hG.up hgb (by norm_num)) hn') (hG.up hMb (by norm_num))
  have t1 : (2 * (n + 1) * (8 * g ^ 4 + 1) * D + 1) * G (g + w368497 g n + M) ≤ G^[10] b :=
    hG.v904578 (hG.up w629983 (by norm_num)) (hG.v073861 hb')
  have w245350 : ∀ {α β : Type} {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α × β) ≤ G^[i + 1] b := fun ha hb => (Nat.card_prod _ _).le.trans (hG.v904578 ha hb)
  have w621005 : ∀ {α β : Type} [Finite α] {i : ℕ}, Nat.card α ≤ G^[i] b → Nat.card β ≤ G^[i] b →
      Nat.card (α → β) ≤ G^[i + 1] b := fun ha hb => Nat.card_fun.le.trans (hG.v049081 hb ha)
  have w162210 : ∀ {k i : ℕ}, k ≤ G^[i] b → Nat.card (Fin k) ≤ G^[i] b := fun h => by simpa using h
  have w646213 : Nat.card (Fin g → Fin M) ≤ G^[3] b := w621005 (w162210 hgb) (w162210 hMb)
  have w151962 : Nat.card (w935068 g M) ≤ G^[4] b := w245350 w646213 w646213
  have w777157 : Nat.card (w246527 g M) ≤ G^[4] b := (Finite.card_subtype_le _).trans w151962
  have T1 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1)) → Fin (4 * g ^ 4) × w246527 g M →
      Fin (D + 1)) ≤ G^[7] b :=
    w621005 (w162210 (hG.up w399601 le_rfl)) (w621005 (w245350 (w162210 w886459) w777157) (w162210 w799655))
  have w074002 : Nat.card (Fin (4 * g ^ 4) → w935068 g M × w935068 g M) ≤ G^[6] b :=
    w621005 (w162210 (hG.up w886459 (by norm_num))) (w245350 w151962 w151962)
  have w561525 : Nat.card (Fin (2 * (n + 1) * (8 * g ^ 4 + 1) * D) → Fin (4 * g ^ 4) ×
      (Fin g → w246527 g M) ×
      Fin g) ≤ G^[8] b :=
    w621005 (w162210 w461296) (w245350 (w162210 (hG.up w886459 (by norm_num)))
      (w245350 (w621005 (w162210 (hG.up hgb (by norm_num))) w777157) (w162210 (hG.up hgb (by norm_num)))))
  have hS : w336478 g M D (2 * (n + 1) * (8 * g ^ 4 + 1)) ≤ G^[10] b :=
    w245350 (hG.up T1 (by norm_num)) (w245350 (hG.up w074002 (by norm_num)) w561525)
  exact hG.up (hG.v707039 t1 hS) (by norm_num)

theorem w193670 (hL : w198948) (hS : w844363) (hP : w650849)
    (hC : w024956) : w571622 := by
  intro M₁ G G' hGG' hsep w774704 w169087 g n hg
  obtain ⟨hpos, w974988⟩ := hsep g (w368497 g n) hg
  refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy H Λ w564680 D hD Ψ hΨ hhom => ?_⟩
  obtain ⟨w717103, w413458⟩ := w584262 (n := n) hD
  have hconst := w692684 hGG'.1 hD (n := n) (M := M)
  set m := 2 * (n + 1) * (8 * g ^ 4 + 1) with hm
  obtain ⟨hD0, w731111⟩ := (w169087 g (w368497 g n) hg).2 M hM hdvd τ hτ L i y hy
  have w359813 := w058695 hL hS hP hC (n' := w368497 g n) (m := m) hτ i H Λ
    w564680 hD0 Ψ hΨ hhom (by omega)
    (w974988 M hM hdvd τ hτ L i y hy)
    ((w774704 g (w368497 g n) hg).2 M hM hdvd τ hτ L i y hy (4 * g ^ 4) (m * D) (by omega))
  have w031074 : w046480 i (fun E : Fin g → w246527 g M =>
      w652013 M τ (Subtype.val ∘ E)) (fun E => (Matrix.of fun a l => H (E a) l).det) :=
    ⟨Λ.det, funext fun E => by simp [w944563 i w564680 E]⟩
  have w800715 := w731111 _ w031074
  have w767044 : 0 ≤ logHeight y := logHeight_nonneg _
  have w718289 : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < m := by positivity
    exact Nat.one_le_cast.mpr this
  have hε : (m * D : ℝ) * (1 / (w368497 g n + 1)) ≤ 8 * g ^ 4 + 1 := by
    have h1 : m * D ≤ (8 * g ^ 4 + 1) * (w368497 g n + 1) := by
      have h2 : m * D = (8 * g ^ 4 + 1) * (2 * (n + 1) * D) := by rw [hm]; ring
      rw [h2]
      exact Nat.mul_le_mul_left _ w413458
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hmn : (m : ℝ) * (1 / (n + 1)) * logHeight y = 2 * (8 * g ^ 4 + 1) * logHeight y := by
    rw [hm]
    push_cast
    field_simp
  have w702144 : Real.log (w336478 g M D m) ≤ w336478 g M D m := Real.log_le_self (Nat.cast_nonneg _)
  have w466646 : ((m * D + 1 : ℕ) : ℝ) * G (g + w368497 g n + M) + w336478 g M D m ≤
      G' (g + n + M) := by
    exact_mod_cast hconst.trans (hGG'.2 _)
  have A1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr w800715) (by positivity : (0 : ℝ) ≤ m * D)
  have A2 := mul_le_mul_of_nonneg_right hε w767044
  have w800264 := mul_le_mul_of_nonneg_right (by linarith [w466646, w702144] :
    ((m * D + 1 : ℕ) : ℝ) * G (g + w368497        g n + M) + Real.log (w336478 g M D m) ≤ G' (g + n + M)) w718289
  have w029086 : (G' (g + n + M) : ℝ) * finrank ℚ L ≤ m * (G' (g + n + M) * finrank ℚ L) :=
    le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) w718289) hm1
  push_cast at w359813 w800264
  have w771673 : (m : ℝ) * ((D - 1 / (n + 1)) * logHeight y - G' (g + n + M) * finrank ℚ L) ≤
      m * w913095 (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × w246527 g M) L) := by
    linarith
  exact le_of_mul_le_mul_left w771673 (by linarith)

end w439130.w611278.w960669.w571622
