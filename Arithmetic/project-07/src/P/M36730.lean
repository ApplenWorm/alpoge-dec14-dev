module
public import P.M51891

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061 Finset w387988.w897473.w466848

section w991617
variable {G : ℕ → ℕ}

private def w163110 (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def w388972 (g : ℕ) : ℕ := g * (g + 5) + 4

private def w026800 (g : ℕ) : ℕ := (g + 1) ^ 2 * (w163110 g + 6)

private def w848730 (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (w026800 g * w388972 g) ^ (4 ^ (2 * D))

private def w609567 (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (w848730 g D + 3)) ^ D + 1) + 1

private lemma w405602 (g X : ℕ) (hX : w026800 g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (w163110 g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold w026800 at hX
  generalize hS : w163110 g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have w284504 : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [w284504]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have w694113 : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have w033666 : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma w768091 (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma w413145 (hG : w767388 G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact w768091 hG _

private lemma w361395 (hG : w767388 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w413145 hG b hij)

private lemma w887821 (hG : w767388 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma w251419 (hG : w767388 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma w120968 (hG : w767388 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma w950200 (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact w120968 hG hx hy

private lemma w406497 (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact w251419 hG hx hy

private lemma w905695 (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact w887821 hG hx hy

private lemma w642868 (hG : w767388 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (w887821 hG hx hx)

private lemma w847530 (hG : w767388 G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma w531990 (hG : w767388 G) (g D : ℕ) :
    w609567 g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := w847530 hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := w847530 hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := w847530 hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := w847530 hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using w950200 hG h4 h1
  have w911673 : 6 ≤ G^[2] b := by simpa using w950200 hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := w950200 hG (w361395 hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := w950200 hG (w361395 hG hg (by norm_num)) h3
  have w322409 : g * (g + 3) ≤ G^[3] b := w406497 hG (w361395 hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := w950200 hG w322409 (w361395 hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := w642868 hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      w406497 hG (w361395 hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    w950200 hG hB (w361395 hG h1 (by norm_num))
  have hInv : w163110 g ≤ G^[7] b := w406497 hG (w361395 hG h3 (by norm_num)) hC
  have w395738 : w163110 g + 6 ≤ G^[8] b := w950200 hG hInv (w361395 hG w911673 (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := w905695 hG hg1 (w361395 hG h2 (by norm_num))
  have w045178 : w026800 g ≤ G^[9] b := w406497 hG (w361395 hG hsq (by norm_num)) w395738
  have w199096 : g + 5 ≤ G^[3] b := w950200 hG (w361395 hG hg (by norm_num)) h5
  have w652314 : g * (g + 5) ≤ G^[4] b := w406497 hG (w361395 hG hg (by norm_num)) w199096
  have w415848 : w388972 g ≤ G^[5] b := w950200 hG w652314 (w361395 hG h4 (by norm_num))
  have w598609 : w026800 g * w388972 g ≤ G^[10] b :=
      w406497 hG w045178 (w361395 hG w415848 (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact w950200 hG hD hD
  have w781365 : 4 ^ (2 * D) ≤ G^[2] b := w905695 hG h4 h2D
  have hX : (w026800 g * w388972 g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    w905695 hG w598609 (w361395 hG w781365 (by norm_num))
  have w162464 : (2 * D).factorial ≤ G^[2] b := w642868 hG h2D
  have w891080 : (2 * D).factorial + 1 ≤ G^[3] b := w950200 hG w162464 (w361395 hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      w406497 hG (w361395 hG h2 (by norm_num)) w891080
  have hE : w848730 g D ≤ G^[12] b := w950200 hG (w361395 hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := w905695 hG hg1 (w361395 hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := w950200 hG hS (w361395 hG h1 (by norm_num))
  have w303042 : w848730 g D + 3 ≤ G^[13] b := w950200 hG hE (w361395 hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (w848730 g D + 3) ≤ G^[14] b :=
    w406497 hG (w361395 hG hS1 (by norm_num)) w303042
  have w682920 : (((g + 1) ^ (2 * D) + 1) * (w848730 g D + 3)) ^ D ≤ G^[15] b :=
    w905695 hG hM (w361395 hG hD (by norm_num))
  have w889174 : 2 * (((g + 1) ^ (2 * D) + 1) * (w848730 g D + 3)) ^ D ≤ G^[16] b :=
    w406497 hG (w361395 hG h2 (by norm_num)) w682920
  have w688201 : 2 * (((g + 1) ^ (2 * D) + 1) * (w848730 g D + 3)) ^ D + 1 ≤ G^[17] b :=
    w950200 hG w889174 (w361395 hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := w642868 hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (w848730 g D + 3)) ^ D + 1) ≤
      G^[18] b := w406497 hG (w361395 hG hDf (by norm_num)) w688201
  have w928473 : w609567 g D ≤ G^[19] b := w950200 hG hH (w361395 hG h1 (by norm_num))
  have w003901 : g + 2 * D ≤ G^[2] b := w950200 hG (w361395 hG hg (by norm_num)) h2D
  have w048693 : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 w003901
  have w857782 : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    w950200 hG w048693 (w361395 hG w162464 (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    w950200 hG w857782 (w361395 hG h1 (by norm_num))
  exact w361395 hG (w406497 hG w928473 (w361395 hG hT (by norm_num))) (by norm_num)

end w991617

section Main
variable {F L : Type} [Field F] [Field L]

private lemma w722807 (z : v294081 L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have w557112 : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [w557112]
  change z.val ((A'.det : z.A) : L) = _
  rw [w557432 (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [w557432 (h i j)]



end Main

public theorem w290589 : w696252 := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : w767388 G := hL.1
  have hcard : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  have hH : 0 ≤ H := (w324144 _).trans (hS.table 0 0 0 0)
  have w356543 : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have w686547 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have w290170 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold v354052.s
    exact mul_mem (pow_mem (w686547 j) _) (w356543 j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = v080867 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have w417284 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have w919611 : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (w686547 j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have w573381 := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast w417284 _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (w356543 j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := v080867 (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have w573381 : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [w573381]
        exact (w060849 _ _).trans (add_le_add hT' (w229109 _))
      have w723505 : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right w723505 (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, w997197 z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.w981607]
      split_ifs
      · rw [𝓑.w308399, map_one]; exact w095129 le_rfl
      · exact w243352 (by omega)
    · rw [P.w981607]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (w997197.gen this).mono le_rfl (by omega)
      · exact w243352 (by omega)
  let M : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun j b => v821038 P (.inl j) b
  have w262441 : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, v821038, v354052.s, map_mul, map_pow]
  have w216201 : ∀ j, w997197 z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => w997197.gen (Or.inl ⟨j, rfl⟩)
  have w650399 : ∀ j l, w997197 z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => w997197.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.v185394, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.w119525 b.1
    omega
  have w860498 : ∀ j b, w997197 z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [w262441]
    exact (w997197.mul (w833611 (w216201 j) (hb2 b)) (w650399 j b.1)).mono le_rfl (by omega)
  have w251433 : w997197 z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := w987459 M w860498 hcard
  have w091560 : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (w290170 j b)).1
  have w552294 : z.val M.det ≠ 0 := by
    rw [w722807 z M w091560]
    have : M.map z.val = Matrix.of fun j b => v080867 (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (w290170 j b)).2
    rw [this]
    exact hN.2.2
  have w729375 : ∀ a j, w997197 z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine w987459 _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact w095129 (by omega)
      · exact w243352 (by omega)
    · exact w860498 i b
  have w925080 : ∀ a j, w997197 z gen 0 (w163110 g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (w997197.mul (w997197.inv w251433 w552294) (w729375 a j)).mono le_rfl
      (le_of_eq (by unfold w163110; ring))
  have w018517 : 1 ≤ w163110 g := by unfold w163110; omega
  have w293243 : ∀ a k n x, w997197 z gen k n x →
      w997197 z gen (k + 1) ((g + 1) * (w163110 g + 2 * n ^ 3 + 1) + 1) (v239065 P a x) := by
    intro a k n x hx
    have happ : v239065 P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [v239065, M]
    rw [happ]
    refine w121132 _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact w997197.mul ((w925080 a j).mono (by omega) le_rfl) (w997197.v187407 (P.pd (.inl j)) (hd j) hx)
  have w424931 : ∀ k n s (p : MvPolynomial 𝓑.v185394 P.L), w695386 z gen k n s p →
      w695386 z gen (k + 1) ((g + 1) * ((g + 1) * (w163110 g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (w181392 P p) := by
    intro k n s p hp
    unfold w181392
    refine w854232 _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.v046020 (v239065 P a) (map_zero _) (fun x hx => w293243 a k n x hx)).v626329 a
  let f := v597120 P e / v597120 P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (w686547 j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : w997197 z gen 0 (w388972 g) f := by
    have h1 : v597120 P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [v597120, sub_eq_add_neg]
    have h2 : (v597120 P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [v597120]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := w006859 (N := g) Finset.univ _ (fun j _ =>
      (w997197.add (w997197.nat 0 e) (w997197.neg (w216201 j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := w006859 (N := g) Finset.univ _ (fun j _ =>
      w997197.neg (w997197.inv (w216201 j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := w997197.mul hA hB
    change w997197 z gen 0 (w388972 g) (v597120 P e / v597120 P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold w388972; ring))
  have hΛ : 0 < w026800 g * w388972 g := by unfold w026800 w388972; positivity
  have w453616 : w026800 g ≤ w026800 g * w388972 g :=
    Nat.le_mul_of_pos_right _ (by unfold w388972; omega)
  have hTm : ∀ m, w695386 z gen m ((w026800 g * w388972 g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((w181392 P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change w695386 z gen 0 ((w026800 g * w388972 g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (w542585 hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold w026800; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : w026800 g ≤ (w026800 g * w388972 g) ^ (4 ^ m) :=
        w453616.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (w424931 _ _ _ _ ih).mono le_rfl ((w405602 g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have w132392 : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have w023342 : ∀ m ≤ 2 * D, w695386 z gen (2 * D) (w848730 g D) ((g + 1) ^ (2 * D))
      (w593185 P f m) := by
    intro m hm
    unfold w593185
    have := w695386.smul (w997197.inv (w997197.nat m m.factorial) (w132392 m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold w848730
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (w026800 g * w388972 g) ^ (4 ^ m) ≤
        (w026800 g * w388972 g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have w252779 : w695386 z gen (2 * D) (w609567 g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (w470916 P e D) := by
    unfold w470916 w167561
    refine w930649 _ (fun i j => w023342 _ ?_) (by unfold w848730; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [w402710]
  have hc0 := (w252779.2 β).v319926 w919611 hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((w609567 g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (w531990 hG g D).trans (hL.2 _)
  have w029106 : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (w609567 g D : ℝ) * c
      ≤ (w609567 g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end w387988.w897473
