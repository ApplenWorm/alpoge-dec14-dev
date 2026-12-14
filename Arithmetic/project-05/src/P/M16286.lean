module
public import P.M29544

@[expose] public section

noncomputable section
namespace w387988.w430892.w304008
open MvPolynomial w439130.V.w618655

variable {K K₀ ι : Type} [Field K] [Field K₀]

section Values
variable (z : w439130.V.v294081 K K₀) {x y : K}

private lemma w557432 (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  unfold w439130.V.v294081.val
  rw [dif_pos hx]

private lemma v854966 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma v939105 (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma v286949 (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  rw [w557432 z (neg_mem hx), w557432 z hx]
  exact map_neg z.φ ⟨x, hx⟩

private lemma v767216 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma v511997 : z.val 1 = 1 := by
  rw [w557432 z (one_mem z.A)]
  exact map_one z.φ

private lemma v245946 (n : ℤ) : z.val (n : K) = n := by
  rw [w557432 z (intCast_mem z.A n),
    show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from Subtype.ext (by simp)]
  exact map_intCast z.φ n

private lemma v122144 (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (w573381 : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact w573381 (v767216 z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← v939105 z hx hi, mul_inv_cancel₀ hx0, v511997 z]

end Values

section Compatible
variable [CharZero K] [CharZero K₀]

private def v414766 (z : w439130.V.v294081 K K₀) (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀) (x : K) : Prop :=
  x ∈ z.A ∧ D x ∈ z.A ∧ z.val (D x) = D₀ (z.val x)

variable {z : w439130.V.v294081 K K₀} {D : Derivation ℚ K K} {D₀ : Derivation ℚ K₀ K₀} {x y : K}

private lemma v414766.add (hx : v414766 z D D₀ x) (hy : v414766 z D D₀ y) :
    v414766 z D D₀ (x + y) := by
  refine ⟨add_mem hx.1 hy.1, ?_, ?_⟩
  · rw [map_add]
    exact add_mem hx.2.1 hy.2.1
  · rw [map_add, v854966 z hx.2.1 hy.2.1, v854966 z hx.1 hy.1, map_add, hx.2.2, hy.2.2]

private lemma v414766.mul (hx : v414766 z D D₀ x) (hy : v414766 z D D₀ y) :
    v414766 z D D₀ (x * y) := by
  refine ⟨mul_mem hx.1 hy.1, ?_, ?_⟩
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1)
  · rw [D.leibniz, smul_eq_mul, smul_eq_mul, v854966 z (mul_mem hx.1 hy.2.1) (mul_mem hy.1 hx.2.1),
      v939105 z hx.1 hy.2.1, v939105 z hy.1 hx.2.1, v939105 z hx.1 hy.1, D₀.leibniz, smul_eq_mul, smul_eq_mul,
      hx.2.2, hy.2.2]

private lemma w223603 (n : ℤ) : v414766 z D D₀ (n : K) := by
  refine ⟨intCast_mem z.A n, ?_, ?_⟩
  · rw [D.map_intCast]
    exact zero_mem z.A
  · rw [D.map_intCast, v767216 z, v245946 z, D₀.map_intCast]

private lemma v414766.v308409 (hx : v414766 z D D₀ x) (hi : x⁻¹ ∈ z.A) (w573381 : z.val x ≠ 0) :
    v414766 z D D₀ x⁻¹ := by
  have hD : D x⁻¹ = -(x⁻¹ * x⁻¹ * D x) := by rw [D.leibniz_inv, smul_eq_mul, sq, neg_mul]
  have hm : x⁻¹ * x⁻¹ * D x ∈ z.A := mul_mem (mul_mem hi hi) hx.2.1
  refine ⟨hi, ?_, ?_⟩
  · rw [hD]
    exact neg_mem hm
  · rw [hD, v286949 z hm, v939105 z (mul_mem hi hi) hx.2.1, v939105 z hi hi, v122144 z hx.1 hi w573381, hx.2.2,
      D₀.leibniz_inv, smul_eq_mul, sq, neg_mul]

private lemma w033088 (W : ι → K) (hW : ∀ i, v414766 z D D₀ (W i)) (p : MvPolynomial ι ℤ) :
    v414766 z D D₀ (aeval W p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact w223603 c
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact hp.mul (hW i)

end Compatible

section w026274
variable (W : ι → K) (w : ι → K₀) (h : w440010 W w)

include h in
private lemma w765690 {q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) : aeval W q ≠ 0 :=
  fun h0 => hq (h q h0)

include h in
private lemma w109935 {p q p' q' : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0)
    (hq' : aeval w q' ≠ 0) (he : aeval W p / aeval W q = aeval W p' / aeval W q') :
    aeval w p / aeval w q = aeval w p' / aeval w q' := by
  rw [div_eq_div_iff (w765690 W w h hq) (w765690 W w h hq')] at he
  rw [div_eq_div_iff hq hq']
  have h0 : aeval W (p * q' - p' * q) = 0 := by rw [map_sub, map_mul, map_mul, he, sub_self]
  have h1 := h _ h0
  rwa [map_sub, map_mul, map_mul, sub_eq_zero] at h1

private def w293213 : Subring K where
  carrier := {x | ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [div_add_div _ _ (w765690 W w h hq) (w765690 W w h hq'), map_add, map_mul, map_mul,
        map_mul]⟩
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div]⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
private def w348207 (x : K) : K₀ :=
  if hx : ∃ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 ∧ x = aeval W p / aeval W q then
    aeval w hx.choose / aeval w hx.choose_spec.choose else 0

include h in
private lemma w860955 {p q : MvPolynomial ι ℤ} (hq : aeval w q ≠ 0) :
    w348207 W w (aeval W p / aeval W q) = aeval w p / aeval w q := by
  have hx : ∃ p' q' : MvPolynomial ι ℤ, aeval w q' ≠ 0 ∧ aeval W p / aeval W q = aeval W p' / aeval W q' :=
    ⟨p, q, hq, rfl⟩
  rw [w348207, dif_pos hx]
  exact w109935 W w h hx.choose_spec.choose_spec.1 hq hx.choose_spec.choose_spec.2.symm

private lemma w081339 (p : MvPolynomial ι ℤ) : aeval W p ∈ w293213 W w h :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

private def w015800 : w293213 W w h →+* K₀ where
  toFun x := w348207 W w x
  map_one' := by
    have := w860955 W w h (p := 1) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_zero' := by
    have := w860955 W w h (p := 0) (q := 1) (by rw [map_one]; exact one_ne_zero)
    simpa using this
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show w348207 W w (aeval W p / aeval W q * (aeval W p' / aeval W q')) =
      w348207 W w (aeval W p / aeval W q) * w348207 W w (aeval W p' / aeval W q')
    rw [div_mul_div_comm, ← map_mul (aeval W) p p', ← map_mul (aeval W) q q', w860955 W w h hm,
      w860955 W w h hq, w860955 W w h hq', map_mul, map_mul, div_mul_div_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hm : aeval w (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    show w348207 W w (aeval W p / aeval W q + aeval W p' / aeval W q') =
      w348207 W w (aeval W p / aeval W q) + w348207 W w (aeval W p' / aeval W q')
    rw [div_add_div _ _ (w765690 W w h hq) (w765690 W w h hq'), ← map_mul (aeval W) p q',
      ← map_mul (aeval W) q p', ← map_add (aeval W) (p * q') (q * p'), ← map_mul (aeval W) q q',
      w860955 W w h hm, w860955 W w h hq, w860955 W w h hq',
      div_add_div _ _ hq hq', map_add, map_mul, map_mul, map_mul]

private def w561405 : w439130.V.v294081 K K₀ := ⟨w293213 W w h, w015800 W w h⟩

private lemma w572828 {x : K} (hx : x ∈ w293213 W w h) :
    (w561405 W w h).val x = w348207 W w x :=
  w557432 (w561405 W w h) (x := x) hx

private lemma w953540 (p : MvPolynomial ι ℤ) :
    (w561405 W w h).val (aeval W p) = aeval w p := by
  rw [w572828 W w h (w081339 W w h p)]
  simpa using w860955 W w h (p := p) (q := 1) (by rw [map_one]; exact one_ne_zero)

end w026274

theorem v950857 {K K₀ ι : Type} [Field K] [CharZero K] [Field K₀] [CharZero K₀] [Fintype ι] (W : ι → K)
    (w : ι → K₀) (h : w440010 W w) :
    ∃ z : w439130.V.v294081 K K₀,
      (∀ p q : MvPolynomial ι ℤ, aeval w q ≠ 0 →
        aeval W p / aeval W q ∈ z.A ∧ z.val (aeval W p / aeval W q) = aeval w p / aeval w q) ∧
      ∀ (D : Derivation ℚ K K) (D₀ : Derivation ℚ K₀ K₀), (∀ i, D (W i) ∈ z.A ∧ z.val (D (W i)) = D₀ (w i)) →
        ∀ a ∈ z.A, D a ∈ z.A ∧ z.val (D a) = D₀ (z.val a) := by
  refine ⟨w561405 W w h, fun p q hq => ⟨⟨p, q, hq, rfl⟩, ?_⟩, fun D D₀ hD a ha => ?_⟩
  · rw [w572828 W w h ⟨p, q, hq, rfl⟩]
    exact w860955 W w h hq
  · have w603770 : ∀ i, W i ∈ (w561405 W w h).A ∧ (w561405 W w h).val (W i) = w i := by
      intro i
      have h1 := w081339 W w h (X i)
      have h2 := w953540 W w h (X i)
      simp only [aeval_X] at h1 h2
      exact ⟨h1, h2⟩
    have hW : ∀ i, v414766 (w561405 W w h) D D₀ (W i) := fun i =>
      ⟨(w603770 i).1, (hD i).1, by rw [(hD i).2, (w603770 i).2]⟩
    obtain ⟨p, q, hq, rfl⟩ := ha
    have hi : (aeval W q)⁻¹ ∈ (w561405 W w h).A := ⟨1, q, hq, by rw [map_one, one_div]⟩
    have w573381 : (w561405 W w h).val (aeval W q) ≠ 0 := by
      rw [w953540 W w h q]
      exact hq
    have hc := (w033088 W hW p).mul ((w033088 W hW q).v308409 hi w573381)
    rw [← div_eq_mul_inv] at hc
    exact hc.2

end w387988.w430892.w304008

