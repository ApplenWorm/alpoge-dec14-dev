module
public import P.M56867

public section

namespace w439130.v262029.w374723.w410618

open w351061 NumberField Height Module w439130.V.w618655 MvPolynomial

namespace w364185

theorem w586498 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, w586498 h hb, hz⟩

theorem w326829 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, heq⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, heq⟩

theorem w864752 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w211533 h (hP.2.2.1 b), fun j => w586498 h (hP.2.2.2 j)⟩

theorem w125946 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : w439130.V.w874488.v748001 P m k f} (h𝒞 : w855163 g 𝒞) : w855163 g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨w586498 h (h𝒞.2.1 t).1, w586498 h (h𝒞.2.1 t).2⟩,
    fun t i a => w586498 h (h𝒞.2.2.1 t i a), fun t a l i => w326829 h (h𝒞.2.2.2 t a l i)⟩

theorem w382962 {X Y A t ε m B E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (w120135 : 2 * A * ε ≤ 1)
    (hm : 0 ≤ m) (hB : 0 ≤ B) (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + ε * X + B) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C := by
  have w076856 : 0 ≤ E := le_trans (by positivity) hE
  have w819175 : 0 ≤ C := le_trans (by positivity) hC
  rcases lt_or_ge X 0 with hX | hX
  · have : 0 ≤ E * t := mul_nonneg w076856 ht
    linarith
  have h3 : A * Y ≤ A * (m * t) + (A * ε) * X + A * B := by nlinarith
  have h4 : (2 * A * ε) * X ≤ X := by nlinarith
  have h5 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem w337037 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.w372658 y := by
  unfold Pair.w372658
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

end w364185

open w364185 in
theorem w191724 : w364185 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  set d := finrank ℚ F
  set c := g + d
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  have w344235 : c ≤ G c := hG.w016201 1 c
  have w783857 : G g ≤ G c := hG.1 (by omega)
  have w417284 : G g ≤ G^[1] c := w783857
  have w632790 : 2 * G c ≤ G^[2] c := hG.v904578 (i := 1) (by have := hG.w188650 c; simp; omega) le_rfl
  have w688265 : G (2 * G c) ≤ G^[3] c := hG.v073861 w632790
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (w211533 (hL.le w417284 (by norm_num)) hE)
  rcases hV (2 * G c) P T m 0 (P.n + 1) f 𝒞 p q (w864752 (by omega) hP)
      (w125946 (by omega) h𝒞) (fun i => w586498 (by omega) (hpq i).1) (fun i => (hpq i).2)
      F (by omega) y hy with hE | hV1
  · exact Or.inl (w211533 (hL.le w688265 (by norm_num)) hE)
  right
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := hG.w188650 g; exact_mod_cast (show 0 < G g by omega)
  simp only [Nat.cast_zero, zero_add] at hV1
  refine w382962 hA (by have := w337037 P y; have := w564298 F; positivity)
    ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_ hV1 ?_ ?_
  · rw [mul_one_div, div_le_one (by positivity)]
    have : (G g : ℝ) ≤ G c := by exact_mod_cast w783857
    push_cast
    linarith
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((d : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / d) * d := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.v904578 (i := 1) (by have := hG.w188650 g; simp; omega) le_rfl
    have w304552 : m ≤ G^[2] g := by have := hG.w016201 2 g; omega
    have h3 : 2 * G g * m ≤ G' g := hL.le (hG.v904578 h2 w304552) (by norm_num)
    exact_mod_cast h3
  · have h4 : 1 + G (2 * G c) ≤ G^[4] c := hG.v707039 (hG.up (show 1 ≤ G^[3] c by
      have := hG.w016201 3 c; have := hG.w188650 c; have := hG.w324033 (i := 1) (j := 3) (b := c) (by norm_num) le_rfl; simp at *; omega) le_rfl) w688265
    have h5 : 2 * G g ≤ G^[5] c := hG.v904578 (hG.up (show 2 ≤ G^[1] c by have := hG.w188650 c; simp; omega)
      (by norm_num)) (hG.up w417284 (by norm_num))
    have w911673 : 2 * G g * (1 + G (2 * G c)) ≤ G' c := hL.le (hG.v904578 h5 (hG.up h4 (by norm_num))) (by norm_num)
    exact_mod_cast w911673

end w439130.v262029.w374723.w410618
