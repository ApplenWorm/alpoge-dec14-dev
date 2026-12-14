import P.M74400
import P.M83930
import P.M95116
import P.M15128
import P.M11404
import P.M61971
import P.M58325
import P.M13607

noncomputable section

namespace w439130.v917244

open w351061 NumberField Height MvPolynomial Module Matrix w439130.V w439130.V.w618655 w439130.V.w214750 w439130.v262029.w374723
open w439130.v262029.w374723.Field.v155653
open w439130.V.w214750.v879065.w990610 (w171812 w785812 w130613 w642609 w195268)
open w439130.V.w214750.v879065.w830295 (w666759 w081309 w865084 w968506)
open Fintype (card)

theorem w655794 : w518291 := by
  classical
  intro w696391 w120795 w169809 G G' hL sz w161593 w756927 hLE w261986 w137398 X g J ι F _ _ _ x α hX hι hd hx0 hα
  have hG : w767388 G := hL.1
  obtain ⟨hXs, -, g', hg', w472424, w358325⟩ := id hX
  have w513829 : (G' g' : ℝ) ≤ J := w472424.1
  have w713276 : ¬ w536890 (G' g) (X.z.val ∘ X.y) := fun h => w358325 (Or.inl h)
  have w845670 : ∀ k g₀, k ≤ 96 → g ≤ g₀ → g₀ ≤ G^[k] g → X.w262278 G g₀ J := fun k g₀ hk h1 h2 =>
    w696391 G G' X g g₀ k J hG h1 h2 (fun b _ => (hG.w324033 (by omega) le_rfl).trans (hL.2 b)) hX
  have h0 : g ≤ G^[0] g := le_rfl
  have w239942 : G g ≤ G^[1] g := hG.v073861 h0
  have w667311 : G (G g) ≤ G^[2] g := hG.v073861 w239942
  have w491648 : G (G (G g)) ≤ G^[3] g := hG.v073861 w667311
  have w040100 : G (G (G (G g))) ≤ G^[4] g := hG.v073861 w491648
  have w839725 : ∀ b, b ≤ G b := fun b => (hG.v269580 b).le
  have h2g : 2 * g + 2 ≤ G g := by
    have h := hG.2 g
    have h' : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have w417284 := w839725 (G g)
  have w688451 := w839725 (G (G g))
  obtain ⟨A, w502759, w703352, w214820⟩ := w120795 X g hXs
  set Y : w289150 := A.w667821
  have w240261 : ∀ e f, w854558 e Y.y f ↔ w854558 e X.y f := fun e f => by
    simpa using (w214820 X.K id e).2 f
  have w855695 : ∀ e, w536890 e (X.z.val ∘ Y.y) ↔ w536890 e (X.z.val ∘ X.y) := fun e => (w214820 ℚ X.z.val e).1
  have hms : X.m + X.s ≤ 2 * g := by
    have h := w502759.card_le
    change _ + _ + _ + (X.m + X.s) ≤ 2 * g at h
    omega
  have w774199 : ∀ e, 2 * g ≤ e → Y.v074912 e := fun e he => w666759 w502759 he
  let f : ι → MvPolynomial (Y.ι ⊕ Unit) ℤ := fun l => w171812 (finrank ℚ F + 1) fun k => Sum.inr (α l k)
  have w795580 : ∀ l, (minpoly ℚ (x l)).natDegree < finrank ℚ F + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx : ∀ l (t : F), aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (f l) =
        Polynomial.aeval t (minpoly ℚ (x l)) ∧
      aeval (Sum.elim (fun k => ((X.z.val (Y.w k) : ℚ) : F)) fun _ => t) (pderiv (.inr ()) (f l)) =
        Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) := fun l t =>
    w130613 (minpoly ℚ (x l)) (finrank ℚ F + 1) (w795580 l) (fun k => Sum.inr (α l k)) _ (fun k => by
      change ((X.z.val (X.w (α l k)) : ℚ) : F) = _
      rw [hα]) t
  have hsep : ∀ l (t : F), Polynomial.aeval t (minpoly ℚ (x l)) = 0 →
      Polynomial.aeval t (Polynomial.derivative (minpoly ℚ (x l))) ≠ 0 := fun l t h =>
    Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l)) h
  obtain ⟨K₁, _, _, _, 𝒯, x', z, w257393, hD, hx', w107972, hgen⟩ := w756927 Y (G g) ι F x f (w774199 _ (by omega))
    (fun l => w195268 (by omega) (w785812 _ _))
    (fun l => ⟨(hfx l (x l)).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l (x l)).2]
      exact hsep l _ (minpoly.aeval ℚ (x l))⟩) (by omega)
  have w940882 : ∀ e, G g ≤ e → e ≤ G^[97] g → w845992 e (algebraMap Y.K K₁ ∘ Y.y) z := fun e h1 h2 =>
    (hgen e h1).resolve_left fun h =>
      w713276 (w374404.w211533 ((w855695 _).1 h) (hL.le (hG.v073861 h2) (by norm_num)))
  have w380773 : AlgebraicIndependent ℚ (algebraMap Y.K K₁ ∘ Y.y) :=
    w502759.indep.map' (f := (algebraMap Y.K K₁).toRatAlgHom) (algebraMap Y.K K₁).injective
  let E₁ : w198150 := ⟨K₁, Fin 0 ⊕ Fin (X.m + X.s), algebraMap Y.K K₁ ∘ Y.y, w380773⟩
  have w333139 : w845992 (G^[4] g) E₁.y z :=
    w940882 _ (hG.up w239942 (by norm_num)) (hG.w324033 (by norm_num) le_rfl)
  have w511185 : ∀ p e, e ≤ G^[4] g → w854558 e E₁.y p → p ∈ z.A := fun p e he hp =>
    w333139 p (w968506 hp he)
  have hxA : ∀ l, x' l ∈ z.A := fun l => w511185 _ _ (hG.up w667311 (by norm_num)) (hx' l).1
  have w711106 : w845992 (G^[7] g) X.y X.z :=
    ((w161593 X (G^[7] g) J).1 (w845670 7 _ (by norm_num) (hG.w016201 7 g) le_rfl)).2.2.2
  have w956671 : ∀ p e, e ≤ G^[7] g → w854558 e Y.y p → p ∈ X.z.A := fun p e he hp =>
    w711106 p (w968506 ((w240261 e p).1 hp) he)
  have w295358 : ∀ j, w854558 (G g) Y.y (Y.w j) := fun j => w968506 (w502759.size.2.1 j) (by omega)
  have w976226 : ∀ b j, Y.D b (Y.w j) ∈ X.z.A := fun b j =>
    w956671 _ _ (hG.up w491648 (by norm_num)) (w081309 sz hG (w774199 _ (by omega)) b (w295358 j))
  obtain ⟨Φ, N, w595136, w729679, w614938, w120671, w354342⟩ := hLE Y (G (G g)) K₁ 𝒯 (w774199 _ (by omega)) w257393
  have w908651 : N ≤ G^[3] g := w729679.trans w491648
  have w937643 : Φ.card ≤ G^[3] g := w614938.1.trans w491648
  have w180632 : ∀ φ : Φ, w854558 (G^[3] g) X.y φ := fun φ =>
    w968506 ((w240261 _ _).1 (w614938.2 φ φ.2)) w491648
  have w454955 : ∀ φ : Φ, (φ : X.K) ∈ X.z.A := fun φ =>
    w711106 φ (w968506 (w180632 φ) (hG.w324033 (by norm_num) le_rfl))
  have w757268 : ∀ (φ : Φ) a, Y.D a φ / φ ∈ X.z.A := fun φ a =>
    w956671 _ _ (hG.w907279 4 w491648) (w865084 sz hG (w774199 _ (by omega)) a (w614938.2 φ φ.2))
  have w262821 : X.w131981 (G^[3] g) (G (G^[3] g)) J :=
    w374404.w289150.w534579 X w696391 w161593 hG (hG.w016201 3 g) le_rfl
      (fun b _ => (hG.w324033 (by norm_num) le_rfl).trans (hL.2 b)) hX
  have hfq : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ => ((w161593 X (G^[3] g) J).2 w262821 φ (w180632 φ)).1 (w120671 φ φ.2)
  set E : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime
  obtain ⟨e, w557112, w937357⟩ := w261986 X A E Φ (G^[3] g) J (w845670 3 _ (by norm_num) (hG.w016201 3 g) le_rfl)
    ⟨w937643, fun φ hφ => w180632 ⟨φ, hφ⟩⟩ w120671
  have hv1 : ∀ φ : Φ, z.val (algebraMap Y.K K₁ φ) = ((X.z.val φ : ℚ) : F) := fun φ => (w107972 _ (w454955 φ)).2
  have w291978 : ∀ (φ : Φ) a, z.val (𝒯.D a (algebraMap Y.K K₁ φ) / algebraMap Y.K K₁ φ) =
      ((X.row A.w107538 φ a : ℚ) : F) := by
    intro φ a
    rw [hD, ← map_div₀]
    exact (w107972 _ (w757268 φ a)).2
  have w510037 : ∀ l, w564828.v879065.w011663 N (x l) (fun a => z.val (𝒯.D a (x' l) / x' l))
      (fun φ : Φ => ((X.z.val φ : ℚ) : F)) fun φ a => ((X.row A.w107538 φ a : ℚ) : F) := fun l => by
    have h := w354342 F z (w940882 _ (w417284.trans w688451) (hG.up w491648 (by norm_num))) (x' l) (hx' l).1
    rw [(hx' l).2] at h
    simpa only [hv1, w291978] using h
  have w740289 := w169809 F ι Φ (Fin (X.m + X.s)) N E (v296260 E + J / (G^[3] g + 1)) x
    (fun l a => z.val (𝒯.D a (x' l) / x' l)) (fun φ : Φ => X.z.val φ) (fun φ : Φ => X.row A.w107538 φ) e
    w595136 hx0 hfq (fun q hq => Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd w595136 hq))))
    w937357 w510037
  haveI := 𝒯.w363672
  haveI : FaithfulSMul Y.K K₁ :=
    (faithfulSMul_iff_algebraMap_injective Y.K K₁).2 (algebraMap Y.K K₁).injective
  have w347879 : IsTranscendenceBasis ℚ Y.y := by
    refine (isTranscendenceBasis_equiv' ((Equiv.emptySum (Fin 0) (Fin (X.m + X.s))).trans finSumFinEquiv.symm)
      ?_).2 w703352
    funext i
    rcases i with k | b
    · exact k.elim0
    · rfl
  have w466110 : IsTranscendenceBasis ℚ E₁.y := w347879.algebraMap_comp
  let D' : E₁.τ → Derivation ℚ E₁.K E₁.K := Sum.elim (fun k => k.elim0) 𝒯.D
  have w637352 : ∀ i j, D' i (E₁.y j) = if i = j then 1 else 0 := by
    rintro (i | a) (j | b)
    · exact i.elim0
    · exact i.elim0
    · exact j.elim0
    · have h := 𝒯.dual a b
      rw [w257393.2] at h
      simpa [D', E₁, w289150.y] using h
  have w346044 : card E₁.τ ≤ G (G g) := by
    change card (Fin 0 ⊕ Fin (X.m + X.s)) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨w463900, htan, w477261⟩ := w137398 E₁ (G (G g)) ι F x' D' z w466110 w637352
    ⟨w346044, by omega, fun l => (hx' l).1⟩ (w940882 _ (w417284.trans w688451) (hG.up w491648 (by norm_num)))
  have hzx : z.val ∘ x' = x := funext fun l => (hx' l).2
  rw [hzx] at htan w477261
  have w179149 : ∀ b l, 𝒯.D b (x' l) ∈ z.A := by
    intro b l
    have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ G (G g) → w854558 (G (G (G g))) E₁.y (m : K₁) := fun m hm =>
      (sz.1 E₁ (G (G g)) (x' l) (x' l) (hx' l).1 (hx' l).1).2.2.2.2.2 m hm
    have w887369 : E₁.w889322 (G (G (G g))) fun i => 𝒯.D b (E₁.y i) := by
      refine ⟨w346044.trans w688451, w346044.trans w688451, fun i => ?_⟩
      show w854558 _ E₁.y (𝒯.D b (E₁.y i))
      have h := w637352 (.inr b) i
      change 𝒯.D b (E₁.y i) = _ at h
      rw [h]
      split_ifs
      · exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])
      · exact_mod_cast hint 0 (by simp)
    exact w511185 _ _ w040100 (sz.2.2.2.2.2.2.2.1 E₁ _ (𝒯.D b) (x' l) w887369 (w968506 (hx' l).1 w688451))
  have hrel : ∀ b l l'', minpoly ℚ (x l'') = minpoly ℚ (x l) →
      ∑ j, aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inl j) (f l)) *
          ((X.z.val (Y.D b (Y.w j)) : ℚ) : F) +
        aeval (Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l'') (pderiv (.inr ()) (f l)) *
          z.val (𝒯.D b (x' l'')) = 0 := by
    intro b l l'' w159613
    set w514042 : Y.ι ⊕ Unit → F := Sum.elim (fun j => ((X.z.val (Y.w j) : ℚ) : F)) fun _ => x l''
    let t₁ : Y.ι ⊕ Unit → K₁ := Sum.elim (fun j => algebraMap Y.K K₁ (Y.w j)) fun _ => x' l''
    have ht₁ : ∀ i, t₁ i ∈ z.A ∧ z.val (t₁ i) = w514042 i := by
      rintro (j | u)
      · exact w107972 _ (Y.mem.2.1 j)
      · exact ⟨hxA l'', (hx' l'').2⟩
    have w082701 : ∀ i, w854558 (G (G g)) E₁.y (t₁ i) := by
      rintro (j | u)
      · exact w003485.w803655 (algebraMap Y.K K₁) (w968506 (w295358 j) (w839725 _))
      · exact (hx' l'').1
    have hP : w854558 (G (G (G g))) E₁.y (aeval t₁ (f l)) :=
      (sz.2.1 E₁ (G (G g)) (Y.ι ⊕ Unit)).1 t₁ _ w082701
        ⟨f l, 1, w195268 (by omega) (w785812 _ _), w003485.w002415 _, by simp, by simp⟩
    have hPi := (sz.1 E₁ _ _ _ hP hP).2.2.2.1
    have w961853 := w206751.w958761 z t₁ w514042 ht₁ (f l)
    have w579418 : aeval t₁ (f l) = 0 :=
      w642609 z w961853.1 (w511185 _ _ w040100 hPi) (by
        rw [w961853.2, (hfx l (x l'')).1, ← w159613]
        exact minpoly.aeval ℚ (x l''))
    have w197245 := w003485.w936188 (𝒯.D b) t₁ (f l)
    rw [w579418, map_zero] at w197245
    have w143579 : ∀ i, 𝒯.D b (t₁ i) ∈ z.A ∧ z.val (𝒯.D b (t₁ i)) =
        Sum.elim (fun j => ((X.z.val (Y.D b (Y.w j)) : ℚ) : F)) (fun _ => z.val (𝒯.D b (x' l''))) i := by
      rintro (j | u)
      · change 𝒯.D b (algebraMap Y.K K₁ (Y.w j)) ∈ z.A ∧ z.val (𝒯.D b (algebraMap Y.K K₁ (Y.w j))) = _
        rw [hD]
        exact w107972 _ (w976226 b j)
      · exact ⟨w179149 b l'', rfl⟩
    have h0 : z.val (∑ i, aeval t₁ (pderiv i (f l)) * 𝒯.D b (t₁ i)) =
        ∑ i, z.val (aeval t₁ (pderiv i (f l))) * z.val (𝒯.D b (t₁ i)) :=
      w003485.w629212 z _ _ (fun i => (w206751.w958761 z t₁ w514042 ht₁ _).1) fun i => (w143579 i).1
    rw [← w197245, w214750.v879065.w990610.v767216] at h0
    simp only [fun i => (w206751.w958761 z t₁ w514042 ht₁ (pderiv i (f l))).2, fun i => (w143579 i).2,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, PUnit.default_eq_unit] at h0
    linear_combination -h0
  have w573381 : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (z.val (𝒯.D b (x' l))) = z.val (𝒯.D b (x' l')) := by
    intro φ l l' h b
    have w159613 : minpoly ℚ (x l') = minpoly ℚ (x l) := by
      rw [← h]
      exact minpoly.algHom_eq φ.toRatAlgHom φ.injective (x l)
    refine w003485.w059107 φ (f l) (fun j => X.z.val (Y.w j)) (fun j => X.z.val (Y.D b (Y.w j))) h
      (hrel b l l rfl) (hrel b l l' w159613) ?_
    rw [(hfx l (x l')).2]
    exact hsep l _ (by rw [← w159613]; exact minpoly.aeval ℚ (x l'))
  have hℓ : ∀ l b, x l * z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) := by
    intro l b
    have h := w463900 (.inr b) l
    change z.val (𝒯.D b (x' l) / x' l) = z.val (𝒯.D b (x' l)) / z.val (x' l) at h
    rw [h, (hx' l).2]
    field_simp [hx0 l]
  have hu : (fun a l => (N : F) * ∑ b, (e a b : F) * (x l * z.val (𝒯.D b (x' l) / x' l))) =
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    funext a l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hℓ]
    push_cast
    ring
  have w395151 : v721114 (v296260 E + J / (G^[3] g + 1) + 2 * N + card Φ) x
      fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)) := by
    rw [← hu]
    exact w740289
  have hM : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)).det ≠ 0 := by
    have h : (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) = (Rat.castHom F).mapMatrix ((N : ℚ) • e) := by
      ext a b
      simp
    rw [h, ← RingHom.map_det, Matrix.det_smul]
    simp [w557112, w595136.ne']
  have w277938 : card Φ ≤ G^[3] g := by rw [Fintype.card_coe]; exact w937643
  have w083233 := w003485.v339440 hL hg' w908651 w277938
  have hA : ((g + 1) * (g + 2) : ℝ) * ((N + 1) * N + 2 * N + card Φ) ≤ J := by
    have h : (((g + 1) * (g + 2) * ((N + 1) * N + 2 * N + card Φ) : ℕ) : ℝ) ≤ G' g' := by exact_mod_cast w083233
    push_cast at h
    linarith
  have w080981 := w003485.w258353 (J := J) (A := (N + 1) * N + 2 * N + card Φ) (g₂ := G^[3] g)
    (by have := hG.w877084 3 g; omega) (by positivity) hA
  have w749115 : v296260 E ≤ (N + 1) * N := w003485.w120621 N
  refine ⟨X.m + X.s, hL.le (i := 1) (by simp only [Function.iterate_one]; omega) (by norm_num),
    fun a l => ∑ b, (((N : ℚ) * e a b : ℚ) : F) * z.val (𝒯.D b (x' l)), fun a => ?_, ?_, ?_, ?_⟩
  · exact w003485.w920057 _ fun b => w003485.w945469 (htan (.inr b)) (by omega)
  · have h := w003485.w492709 (g := g) (e := G' g) (Matrix.of fun a b => (((N : ℚ) * e a b : ℚ) : F)) hM w477261
      (by omega) (hL.le w491648 (by norm_num))
    simpa only [Matrix.of_apply, D', Sum.elim_inr] using h
  · exact w003485.w710331 (fun a b => (N : ℚ) * e a b) w573381
  · exact w003485.w920146 w395151 (by linarith)

end w439130.v917244
