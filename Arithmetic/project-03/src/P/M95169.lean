module
public import P.M35595

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111

section Bounds
variable {G : ℕ → ℕ}

private theorem w268666 (hB : w648276) (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem w480100 (hB : w648276) (hG : w767388 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (w268666 hB hG hij le_rfl)

private theorem w685294 (hB : w648276) (hG : w767388 G) (i b : ℕ) : b ≤ G^[i] b :=
  w268666 hB hG (Nat.zero_le i) le_rfl

private theorem w078446 (hB : w648276) (hG : w767388 G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  w480100 hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem w839535 (hB : w648276) (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem w970069 (hB : w648276) (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem w465714 (hB : w648276) (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem w696071 (hB : w648276) (hG : w767388 G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact w268666 hB hG le_rfl hx

private theorem w326674 (hB : w648276) (hG : w767388 G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  w839535 hB hG (w078446 hB hG b (by norm_num) hi) hx

private theorem w814638 (hB : w648276) (hG : w767388 G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem w645314 {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem w817567 {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem w405602 {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem w141505 {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (w966046 : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section w991617
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w645148 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : v208099 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : v208099 F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, w259668, w539986, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, w259668.trans hg,
    fun i j => (w539986 i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem w628979 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : v208099 F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [w351061.ht, hH]
    · simp [w351061.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [w351061.ht, hH]

end w991617

private theorem w694040 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : w027929 P g)
    (hg : g ≤ g') : w027929 P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem w058819 : w644885 := by
  intro w840653 w820612 w415832 w001086 w991390 w951566 w388331 hRS hB hRE w039027 G hG w333706 F K _ _ _ _ t y P e g H
    hK hM w295639 w795580 w774704 he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have w592256 : Transcendental F t := hM.transcendental
  have w846707 : t ≠ 0 := fun h => w592256 (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := w645314 hH
  obtain ⟨hΔ, w779334, w357333, r, w452095, w775723, w939362, w881467⟩ :=
    w840653 G G^[99] hlift F K P t y (G^[3] g) _ hM w295639 w795580 w774704
  have w298515 : aeval t P.discr ≠ 0 := fun h0 => w592256 ⟨P.discr, hΔ, h0⟩
  obtain ⟨w283157, w721085, -, -⟩ := hRE F K hK t w592256
  have w378312 : w283157.D t = 1 := w721085 ▸ w283157.w308399
  have w114902 := w820612 w039027
  have hInt := w415832 w114902 F K P t y r w283157.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM w295639 w378312 w452095 w939362 le_rfl
  have w144644 := w001086 w114902 F K P t y r w283157.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM w295639 w378312 w452095 w939362 le_rfl
  have hn : P.natDegree ≤ G^[3] g := w795580.1
  have hδ : P.discr.natDegree ≤ G^[5] g := w779334.trans
    (w970069 hB hG (w078446 hB hG g (by norm_num) (by norm_num))
      (w465714 hB hG le_rfl (w078446 hB hG g (by norm_num) le_rfl)))
  have w051294 : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    w970069 hB hG (w480100 hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd w775723 hΔ
  have w859713 : G^[3] g ≤ G^[6] g := w268666 hB hG (by norm_num) le_rfl
  have w022138 : G^[5] g ≤ G^[6] g := w268666 hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at w357333 w881467
  have w580359 : 0 ≤ H₂ := hH₂ ▸ w645314 hH₁
  have w781634 : v319926 P ≤ H₂ := hH₂ ▸ w774704.trans (w817567 (w814638 hB hG _ (by norm_num)) hH₁)
  have w489504 := w991390 G hG w333706 F K P t y r w283157.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    w378312 (w694040 w795580 w859713) w781634 w580359 hΔ (hδ.trans w022138) (hr.trans (hδ.trans w022138)) w051294 w357333 w881467
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at w489504
  have w491204 : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have w554747 : a ≤ G^[9] g := ha ▸ w839535 hB hG
    (w465714 hB hG
      (w839535 hB hG le_rfl (w078446 hB hG g (by norm_num) (by norm_num)))
      (w078446 hB hG g (by norm_num) (by norm_num)))
    (w078446 hB hG g (by norm_num) (by norm_num))
  have w629007 : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have w777322 : G^[7] g ≤ g₃ := w491204 ▸ w268666 hB hG w629007 le_rfl
  obtain ⟨H₃, w374471⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← w374471] at w489504
  have w953119 : 0 ≤ H₃ := w374471 ▸ w645314 w580359
  have w099273 : 1 ≤ g₃ := (w814638 hB hG g (by norm_num : 0 < 7)).trans w777322
  have w724287 : v319926 P ≤ H₃ := w374471 ▸ w781634.trans (w817567 w099273 w580359)
  have w467013 : G^[3] g ≤ g₃ := (w268666 hB hG (by norm_num) le_rfl).trans w777322
  have hSp := w951566 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => w950323 w283157.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM w295639 (w694040 w795580 w467013) w724287
    (he.trans w467013) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (w970069 hB hG (w480100 hB hG hn (by norm_num))
        (w970069 hB hG (w078446 hB hG g (by norm_num) (by norm_num)) hδ)).trans w777322)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ w298515, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), w489504 _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := w144644 x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have w462571 : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, w136988, hint, w994796, hdl, w038838, w405068⟩ :=
    w388331 hRE F K P t y (e * P.natDegree) s hK hM w295639 w462571
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst w136988
  have w296089 : e * P.natDegree ≤ G^[4] g :=
    w970069 hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have w326894 : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ w685294 hB hG _ _
  obtain ⟨H₄, w526372⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have w443423 : 0 ≤ H₄ := w526372 ▸ w645314 w953119
  have w677704 : 1 ≤ g₄ := w099273.trans (le_of_add_le_left w326894)
  have w402482 : v319926 P ≤ H₄ := w526372 ▸ w724287.trans (w817567 w677704 w953119)
  have w945960 : G^[3] g ≤ g₄ := w467013.trans (le_of_add_le_left w326894)
  have w302397 := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM w295639 (w694040 w795580 w945960) w402482
    (fun l => (hdl l).trans (le_of_add_le_right w326894))).1
  obtain ⟨w715606, w698821⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨w914293, w973371⟩ : ∃ X : ℝ, X = (w715606 : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← w698821, ← w973371] at w302397
  have w798745 : g₄ ≤ w715606 := w698821 ▸ w685294 hB hG _ _
  have w775711 : 0 ≤ w914293 := w973371 ▸ w645314 w443423
  have w054872 : 1 ≤ w715606 := w677704.trans w798745
  have w788932 : v319926 P ≤ w914293 := w973371 ▸ w402482.trans (w817567 w054872 w443423)
  have w013099 : ∀ l, v208099 F 𝓑.t y w715606 w914293 (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, w038838]
      exact w628979 w775711
    · obtain ⟨b, hb, heq⟩ := w405068 l hl
      rw [heq]
      have w053551 : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ w268666 hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact w302397 b (w645148 ((hs _).2.1 b hb).2 w053551 (w526372 ▸ w141505 w053551 le_rfl w953119))
  have w963477 := (hRS G G^[99] hlift F K 𝓑 P y w715606 w914293 hK hM w295639
    (w694040 w795580 (w945960.trans w798745)) w788932
    (fun l => ((hdl l).trans (le_of_add_le_right w326894)).trans w798745)).2 w013099
  obtain ⟨w614427, w403719⟩ : ∃ x, x = G^[99] w715606 := ⟨_, rfl⟩
  obtain ⟨w143460, w505845⟩ : ∃ X : ℝ, X = (w614427 : ℝ) * (1 + w914293) := ⟨_, rfl⟩
  rw [← w403719, ← w505845] at w963477
  have w365999 : w715606 ≤ w614427 := w403719 ▸ w685294 hB hG _ _
  have w023466 : w914293 ≤ w143460 := w505845 ▸ w817567 (w054872.trans w365999) w775711
  have w513829 : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ w126701 G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := w078446 hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      w480100 hB hG (w839535 hB hG w554747 hk') (by norm_num)
    exact hx.trans (w268666 hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := w268666 hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    w970069 hB hG (w480100 hB hG (w696071 hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (w480100 hB hG (w326674 hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    w970069 hB hG (w480100 hB hG w491204.le (by omega))
      (w326674 hB hG hc₂ (by omega))
  have w858549 : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine w480100 hB hG (w696071 hB hG 99 (w839535 hB hG w491204.le
      (w480100 hB hG w296089 (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    w970069 hB hG w858549 (w480100 hB hG (w326674 hB hG hc₃ (by omega)) (by omega))
  have w945160 : w715606 ≤ G^[a + 206] g := by
    rw [w698821]
    exact w480100 hB hG (w696071 hB hG 99 w858549) (by omega)
  have w462591 : w715606 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    w970069 hB hG w945160 (w480100 hB hG (w326674 hB hG hc₄ (by omega)) (by omega))
  have w038171 : w614427 ≤ G^[a + 306] g := by
    rw [w403719]
    exact w480100 hB hG (w696071 hB hG 99 w945160) (by omega)
  have w857313 : w614427 * (1 + w715606 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    w970069 hB hG w038171 (w480100 hB hG (w326674 hB hG w462591 (by omega)) (by omega))
  have w069535 : w143460 ≤ ((w614427 * (1 + w715606 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [w505845]; refine w405602 hH ?_
    rw [w973371]; refine w405602 hH ?_
    rw [w526372]; refine w405602 hH ?_
    rw [w374471]; refine w405602 hH ?_
    rw [hH₂]; exact w405602 hH le_rfl
  have w983587 : w143460 ≤ (w126701 G g : ℝ) * (1 + H) :=
    w069535.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w513829 _ _ w857313 le_rfl) (by linarith))
  have w564648 : w614427 ≤ w126701 G g := w513829 _ _ w038171 (by norm_num)
  have hcard : Fintype.card 𝓑.v185394 ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, w994796, hcard.trans (w513829 _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (w513829 _ 0 (w480100 hB hG w296089 (by omega)) (by norm_num)),
    fun l => ⟨w645148 (w013099 l) ((w365999.trans w564648)) (w023466.trans w983587),
      w645148 (w963477.1 l) w564648 w983587⟩, fun l l' b j => (w963477.2 l l' b j).trans w983587⟩
  exact w480100 hB hG
    (w970069 hB hG (w480100 hB hG hn (by norm_num)) w296089) (by omega)

end w387988.w897473
