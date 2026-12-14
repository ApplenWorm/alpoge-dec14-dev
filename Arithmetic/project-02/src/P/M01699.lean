module

public import P.M94356

public section

namespace w439130.V.v992012.w451509

open w351061 NumberField Height Module w439130.V.w618655 MvPolynomial

private theorem w586498 {g g' : ℕ} (h : g ≤ g') {σ : Type} {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, w586498 h hb, hz⟩

private theorem w326829 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, heq⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, w713276, heq⟩

private theorem w864752 {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w211533 h (hP.2.2.1 b), fun j => w586498 h (hP.2.2.2 j)⟩

private theorem w125946 {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {𝒞 : w874488.v748001 P m k f} (h𝒞 : w855163 g 𝒞) : w855163 g' 𝒞 :=
  ⟨h𝒞.1.trans h, fun t => ⟨w586498 h (h𝒞.2.1 t).1, w586498 h (h𝒞.2.1 t).2⟩,
    fun t i a => w586498 h (h𝒞.2.2.1 t i a), fun t a l i => w326829 h (h𝒞.2.2.2 t a l i)⟩

private theorem w768556 (x : ℕ) : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  rw [h2]
  nlinarith

private theorem w910676 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x :=
  (w768556 x).trans (hG.2 x)

private theorem w501507 {G : ℕ → ℕ} (hG : w767388 G) (x : ℕ) : 3 * x ≤ G x := by
  have := w910676 hG x
  nlinarith

private theorem v312080 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hb : ∀ k, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((w501507 hG _).trans' (by omega))
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb k)

private theorem w616064 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) : G^[k] b ≤ G' b :=
  (v312080 hL.1 hk b).trans (hL.2 b)

private theorem w382962 {X Y A t B L m E C : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h1 : X ≤ A * (1 + Y)) (h2 : Y ≤ m * t + 1 / (2 * A) * X + B * (1 + L)) (hE : 2 * A * m ≤ E)
    (hC : 2 * A * (1 + B) ≤ C) : X ≤ E * t + C * (1 + L) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * B * (1 + L) := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + B * (1 + L)) = A * (m * t) + X / 2 + A * B * (1 + L) := by
      field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  have h5 : 2 * A * (1 + B) * (1 + L) ≤ C * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

private theorem w337037 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.w372658 y := by
  unfold Pair.w372658
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w775478 : w782317 := by
  intro G G' hL hS hV g P T m f 𝒞 hP h𝒞 hind hq F _ _ y hy
  have hG := hL.1
  obtain ⟨p, q, hpq, hyS⟩ := hS g P T f hP hind hq
  obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = 2 * G g := ⟨2 * G g - 1, by have := w910676 hG g; omega⟩
  have w839725 : g ≤ G g := (w501507 hG g).trans' (by omega)
  have w905030 : G g ≤ g' := by have := w910676 hG g; omega
  rcases hyS F y hy with hE | hS1
  · exact Or.inl (w211533 (w616064 hL (k := 1) (by norm_num) g) hE)
  rcases hV g' P T m 0 (P.n + 1) f 𝒞 p q (w864752 (w839725.trans w905030) hP)
      (w125946 (w839725.trans w905030) h𝒞) (fun i => w586498 w905030 (hpq i).1) (fun i => (hpq i).2)
      F y hy with hE | hV1
  · refine Or.inl (w211533 ?_ hE)
    have h1 : g' ≤ G (G g) := by have := w501507 hG (G g); omega
    exact (hG.1 h1).trans (w616064 hL (k := 3) (by norm_num) g)
  right
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hA : (0 : ℝ) < G g := by have := w910676 hG g; exact_mod_cast (show 0 < G g by omega)
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G g : ℝ) := by exact_mod_cast hg'
  simp only [w300917, Nat.cast_zero, zero_add, hc] at hV1 ⊢
  refine w382962 hA (w337037 P y) (w564298 F) ?_ hV1 ?_ ?_
  · rw [div_le_iff₀ hd]
    calc logHeight y ≤ (G g : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := hS1
      _ = (G g : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
        field_simp
  · have hm : m ≤ g := by have := h𝒞.1; omega
    have h1 : 2 * G g * m ≤ G (G g) := by have := w910676 hG (G g); nlinarith
    have h2 := w616064     hL (k := 2) (by norm_num) g
    exact_mod_cast (show 2 * G g * m ≤ G' g from h1.trans h2)
  · set c := g + finrank ℚ F
    set x := G^[3] c
    have hx3 : x = G (G (G c)) := rfl
    have w783857 : G g ≤ G c := hG.1 (by omega)
    have hcx : c ≤ G c := (w501507 hG c).trans' (by omega)
    have hB : G (g' + finrank ℚ F) ≤ x := by
      have : g' + finrank ℚ F ≤ G (G c) := by have := w501507 hG (G c); omega
      exact hx3 ▸ hG.1 this
    have hx : 2 * G g * (1 + G (g' + finrank ℚ F)) ≤ G x := by
      have := w910676 hG x
      have : G g ≤ x := by
        have := w501507 hG (G c)
        have := w501507 hG (G (G c))
        omega
      nlinarith
    have h5 : G x ≤ G' c := w616064 hL (k := 4) (by norm_num) c
    exact_mod_cast hx.trans h5

end w439130.V.v992012.w451509
