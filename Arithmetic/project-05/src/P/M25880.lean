module
public import P.M96912

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w805659
open w351061 NumberField Height MvPolynomial Module

private theorem w586498 {σ : Type} {P : MvPolynomial σ ℤ} {a b : ℕ} (h : v992012 a P)
    (hab : a ≤ b) : v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem w211533 {σ F : Type} [CommRing F] {t : σ → F} {a b : ℕ}
    (h : w536890 a t) (hab : a ≤ b) : w536890 b t :=
  let ⟨H, hH, hb, ht⟩ := h
  ⟨H, hH, w586498 hb hab, ht⟩

private theorem w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {a b : ℕ}
    (h : w913216 a w x) (hab : a ≤ b) : w913216 b w x :=
  let ⟨u, v, hu, w573381, w713276, he⟩ := h
  ⟨u, v, w586498 hu hab, w586498 w573381 hab, w713276, he⟩

private theorem w864752 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {a b : ℕ}
    (h : w260337 a P T) (hab : a ≤ b) : w260337 b P T :=
  ⟨h.1.trans hab, h.2.1, fun i => w211533 (h.2.2.1 i) hab,
    fun j => w586498 (h.2.2.2 j) hab⟩

private theorem w125946 {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : w874488.v748001 P m k f} {a b : ℕ} (h : w855163 a 𝒞) (hab : a ≤ b) : w855163 b 𝒞 :=
  ⟨h.1.trans hab, fun t => ⟨w586498 (h.2.1 t).1 hab, w586498 (h.2.1 t).2 hab⟩,
    fun t i c => w586498 (h.2.2.1 t i c) hab,
    fun t c l i => w326829 (h.2.2.2 t c l i) hab⟩

private theorem w337037 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.w372658 y := by
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_)
    (Nat.cast_nonneg _)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem w775478 : w782317 := by
  intro G G' hGG' hS hV g P T m f 𝒞 hP h𝒞 hf hq F _ _ y hy
  have hG := hGG'.1
  obtain ⟨p, q, hp, hH⟩ := hS g P T f hP hf hq
  have hgg : g ≤ 2 * G g + g := Nat.le_add_left g _
  have hV' := hV (2 * G g + g) P T m 0 (P.n + 1) f 𝒞 p q (w864752 hP hgg)
    (w125946 h𝒞 hgg) (fun i => w586498 (hp i).1 (by omega)) (fun i => (hp i).2)
    F y hy
  have h2 : G g + G g ≤ G^[2] g := hG.v707039 (i := 1) le_rfl le_rfl
  have h3 : 2 * G g + g ≤ G^[3] g := by
    rw [two_mul]; exact hG.v707039 h2 (hG.w016201 2 g)
  rcases hH F y hy with hE | w114966
  · exact Or.inl (w211533 hE (hGG'.le (i := 1) le_rfl (by norm_num)))
  rcases hV' with hE | w678463
  · exact Or.inl (w211533 hE (hGG'.le (hG.v073861 h3) (by norm_num)))
  right
  set d := finrank ℚ F
  set b := g + d
  have hm : m ≤ G^[2] g := hG.up ((h𝒞.1.trans' (by omega)).trans (hG.w016201 0 g)) (by norm_num)
  have hA : 2 * G g * m ≤ G' g := hGG'.le (hG.v904578 (by omega) hm) (by norm_num)
  have hb2 : G g + G g ≤ G^[2] b := h2.trans (hG.w324033 le_rfl (by omega))
  have hR : G (2 * G g + g + d) ≤ G^[4] b := by
    refine hG.v073861 ?_
    rw [two_mul, add_assoc]; exact hG.v707039 hb2 (hG.w016201 2 b)
  have hB : 2 * G g + 2 * G g * G (2 * G g + g + d) ≤ G' b := by
    have h4 : 2 * G g ≤ G^[4] b := hG.up (i := 2) (by omega) (by norm_num)
    have := hG.v707039 (hG.up h4 (by norm_num : 4 ≤ 5)) (hG.v904578 h4 hR)
    exact hGG'.le this (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have htc := w337037 P y
  have hA' : (2 * G g * m : ℝ) ≤ G' g := by exact_mod_cast hA
  have hB' : (2 * G g + 2 * G g * G (2 * G g + g + d) : ℝ) ≤ G' b := by exact_mod_cast hB
  simp only [w300917, Nat.cast_zero, zero_add] at w678463 ⊢
  push_cast at w678463 ⊢
  set h := logHeight y / d
  set L := logHeight (fun i => aeval y (p i)) / d
  set R : ℝ := ↑(G (2 * G g + g + d))
  set D := 1 + Real.log |(discr F : ℝ)|
  have h0 : 0 ≤ h := div_nonneg (logHeight_nonneg _) hd.le
  have w948515 : h ≤ G g * (1 + L) := by
    rw [div_le_iff₀ hd]
    calc logHeight y ≤ G g * (d + logHeight fun i => aeval y (p i)) := w114966
      _ = G g * (1 + L) * d := by simp only [L]; field_simp
  have hε : (G g : ℝ) * (1 / (2 * G g + g + 1)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have w048693 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hl : h ≤ 2 * G g + 2 * G g * m * P.w372658 y + 2 * G g * R * D := by
    nlinarith [mul_le_mul_of_nonneg_left w678463 w048693, mul_le_mul_of_nonneg_right hε h0]
  nlinarith [mul_le_mul_of_nonneg_right hA' htc,
    mul_le_mul_of_nonneg_right hB' (by linarith : (0 : ℝ) ≤ D),
    mul_nonneg w048693 (by linarith : (0 : ℝ) ≤ D - 1)]

end w439130.V.w618655.w805659
