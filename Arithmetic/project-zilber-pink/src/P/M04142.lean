import Mathlib
import P.M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I

open scoped MatrixGroups

noncomputable section

namespace w051935

theorem w195781 (x : ℚ) (t : ℕ) (h : x.den ∣ t) : ∃ m : ℤ, (m : ℚ) = (t : ℚ) * x := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨x.num * s, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num x]
  ring

theorem w086442 (q : Matrix (Fin 2) (Fin 2) ℚ) :
    ∃ (D : ℚ) (g : Matrix (Fin 2) (Fin 2) ℤ), 0 < D ∧ ∀ r s, (g r s : ℚ) = D * q r s := by
  have ht : 0 < ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den :=
    Finset.prod_pos fun p _ => (q p.1 p.2).den_pos
  have hd : ∀ r s, (q r s).den ∣ ∏ p : Fin 2 × Fin 2, (q p.1 p.2).den := fun r s =>
    Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 => (q p.1 p.2).den) (Finset.mem_univ (r, s))
  choose m hm using fun r s => w195781 (q r s) _ (hd r s)
  exact ⟨_, m, by exact_mod_cast ht, hm⟩

theorem w151815 (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (z w : ℂ) (h : w389865 θ z w = 0) :
    w760293 θ z w = 0 := by
  unfold w389865 at h
  have hz : w988920 z ≠ 0 := ModularForm.discriminant_ne_zero _
  have hw : w988920 w ≠ 0 := ModularForm.discriminant_ne_zero _
  exact (pow_eq_zero_iff (n := 6) (by norm_num)).1
    ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hw)).resolve_right hz)

theorem w583318 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (b s : Fin 3 → ℚ) (hb : b ≠ 0) (e : ℚ)
    (he : 0 < e) (t : ℕ) (h : (t : ℚ) • s = θ (e • b)) :
    0 < (t : ℚ) / e ∧ θ b = ((t : ℚ) / e) • s := by
  have h2 : θ b = ((t : ℚ) / e) • s := by
    rw [map_smul] at h
    have : θ b = e⁻¹ • (e • θ b) := by rw [smul_smul, inv_mul_cancel₀ he.ne', one_smul]
    rw [this, ← h, smul_smul, div_eq_inv_mul]
  refine ⟨lt_of_le_of_ne (div_nonneg (Nat.cast_nonneg _) he.le) (fun h0 => hb ?_), h2⟩
  rw [← h0, zero_smul] at h2
  exact θ.injective (h2.trans θ.map_zero.symm)

theorem w901739 (w041676 : w815353) (w632523 : w151036) (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (lam mu a c a' c' : ℚ) (w751357 : ∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) (hl : 0 < lam)
    (hm : 0 < mu) (h1 : θ ![1, 0, 0] = lam • v728589 a c) (h2 : θ ![0, 0, 1] = mu • v728589 a' c') :
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ∀ z w : ℂ, w389865 θ z w = 0 → w626052 g w z := by
  have w537358 := (w041676 θ lam mu a c a' c' w751357 hl hm h1 h2).1
  have w547309 : c * a' - a * c' ≠ 0 := by
    intro h0
    rw [h0] at w537358
    norm_num at w537358
  have hL : lam * (c * a' - a * c') ≠ 0 := mul_ne_zero hl.ne' w547309
  obtain ⟨D, g, hD, hg⟩ := w086442 !![-c', a'; -(lam * (c * a' - a * c')) * c,
    (lam * (c * a' - a * c')) * a]
  refine ⟨g, fun z w hz => ?_⟩
  have w593669 := w151815 θ z w hz
  rw [w632523 θ lam mu a c a' c' w751357 hl hm h1 h2 z w] at w593669
  have w448414 : (lam : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have w660186 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 ((mul_eq_zero.1 w593669).resolve_left w448414)
  have w274997 : (((lam * (c * a' - a * c') : ℚ)) : ℂ) ≠ 0 := by exact_mod_cast hL
  have key := (div_eq_iff w274997).1 (sub_eq_zero.1 w660186)
  have w783857 : ∀ r s, ((g r s : ℤ) : ℂ) = ((D * (!![-c', a'; -(lam * (c * a' - a * c')) * c,
      (lam * (c * a' - a * c')) * a] : Matrix (Fin 2) (Fin 2) ℚ) r s : ℚ) : ℂ) := fun r s => by
    rw [← hg r s, Rat.cast_intCast]
  refine ⟨?_, ?_⟩
  · have w557112 : ((g.det : ℤ) : ℚ) = D ^ 2 * (lam * (c * a' - a * c') ^ 2) := by
      rw [Matrix.det_fin_two]
      push_cast
      rw [hg, hg, hg, hg]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      ring
    have hpos : (0 : ℚ) < D ^ 2 * (lam * (c * a' - a * c') ^ 2) :=
      mul_pos (pow_pos hD 2)
        (mul_pos hl (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 w547309))))
    rw [← w557112] at hpos
    exact_mod_cast hpos
  · rw [w783857, w783857, w783857, w783857]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast at key ⊢
    linear_combination (D : ℂ) * key

theorem w924255 (e : ℚ) : (![e, 0, 0] : Fin 3 → ℚ) = e • ![1, 0, 0] := by
  ext j; fin_cases j <;> simp

theorem w601585 (e : ℚ) : (![0, 0, e] : Fin 3 → ℚ) = e • ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

end w051935

open w051935

theorem w037662 (w233372 : w318190) (w300559 : w124080) (w658379 : w932197) {n : ℕ} (X : v232698 n) : w480686 X := by
  intro i hi p
  obtain ⟨⟨w674276, w047994, w122121, hg1, e1, he1, hx1⟩, ⟨w780643, w260135, w687105, hg2, e2, w441559, hx2⟩⟩ := w658379 n X i hi
  have m1 := w300559 n X w674276 w047994 w122121 hg1
  have w066881 := w300559 n X w780643 w260135 w687105 hg2
  obtain ⟨-, w081924, w239453, w751357⟩ := w233372 n X.α0 X.S0
  refine ⟨(p 0 / e1) • w162896 w674276 w047994 X.S0 + ((p 1 / (2 * e1 * e2)) •
      w415667 (w162896 w674276 w047994 X.S0) (w162896 w780643 w260135 X.S0) + (p 2 / e2) • w162896 w780643 w260135 X.S0),
    w081924 _ (w239453 _ _ m1) _ (w081924 _ (w239453 _ _ (w751357 _ m1 _ w066881)) _ (w239453 _ _ w066881)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, w415667, hx1, hx2]
  have h1 := he1.ne'
  have h2 := w441559.ne'
  ext j; fin_cases j <;> simp [w059037] <;> field_simp

theorem w637448 (w233372 : w318190) (w300559 : w124080) (w658379 : w932197) : w835492 :=
  fun _ X => w037662 w233372 w300559 w658379 X

theorem w223928 (w233372 : w318190) (w300559 : w124080) (w658379 : w932197) (w040426 : w539731) (w718466 : w691054) (w041676 : w815353)
    (w632523 : w151036) (w911673 : w176746) : w468798 := by
  intro n C α0 S0 w330382 w713276 hsub
  let X : v232698 n := ⟨C, α0, S0, w330382, w713276, hsub⟩
  have w572634 : w480686 X := w037662 w233372 w300559 w658379 X
  by_cases w264725 : ∀ (i : Fin n) (hi : i ∈ X.S0) (k : Fin n) (hk : k ∈ X.S0), i ≠ k →
      ∃ ξ ∈ w028683 X.α0 X.S0, ξ ⟨i, hi⟩ = 0 ∧ ξ ⟨k, hk⟩ ≠ 0
  · exact Or.inl (w040426 n X w572634 w264725)
  right
  push Not at w264725
  obtain ⟨i, hi, k, hk, hik, hz⟩ := w264725
  obtain ⟨θ, w007571, hθ⟩ := w718466 n X w572634 i hi k hk hik hz
  refine ⟨i, hi, k, hk, hik, ?_⟩
  obtain ⟨⟨w674276, w047994, w122121, hg1, e1, he1, hx1⟩, ⟨w780643, w260135, w687105, hg2, e2, w441559, hx2⟩⟩ := w658379 n X i hi
  have t1 : ((w047994.e k : ℕ) : ℚ) • v728589 (w674276 k 0 0 : ℚ) (w674276 k 1 0 : ℚ) = θ (e1 • ![1, 0, 0]) := by
    have := hθ _ (w300559 n X w674276 w047994 w122121 hg1)
    rw [hx1, w924255] at this
    exact this
  have t2 : ((w260135.e k : ℕ) : ℚ) • v728589 (w780643 k 0 0 : ℚ) (w780643 k 1 0 : ℚ) = θ (e2 • ![0, 0, 1]) := by
    have := hθ _ (w300559 n X w780643 w260135 w687105 hg2)
    rw [hx2, w601585] at this
    exact this
  obtain ⟨hl, h1⟩ := w583318 θ ![1, 0, 0] _ (by
    intro h; have := congrFun h 0; simp at this) e1 he1 _ t1
  obtain ⟨hm, h2⟩ := w583318 θ ![0, 0, 1] _ (by
    intro h; have := congrFun h 2; simp at this) e2 w441559 _ t2
  obtain ⟨g, hg⟩ := w901739 w041676 w632523 θ _ _ _ _ _ _ w007571 hl hm h1 h2
  exact ⟨g, fun u hu => hg _ _ (w911673 n X i hi k hk hik θ w007571 hθ u hu)⟩

theorem w771104 (w233372 : w318190) (w300559 : w124080) (w658379 : w932197) (w040426 : w539731) (w718466 : w691054) (w041676 : w815353)
    (w632523 : w151036) (w911673 : w176746) : w247500 :=
  w223928 w233372 w300559 w658379 w040426 w718466 w041676 w632523 w911673

theorem w536870 (w984677 : w102945) (h1b : w375763) (w932243 : w974180) (w477685 : w837648) (w310858 : w432922) (h2 : w932084)
    (h3a : w356825) (w233372 : w318190) (w300559 : w124080) (w658379 : w932197) (w799314 : w310180) (w040426 : w539731) (w718466 : w691054)
    (w041676 : w815353) (w632523 : w151036) (w363163 : w503236) (w378989 : w689812) (w316117 : w318365) (w911673 : w176746) : w979170 :=
  ⟨⟨w984677, h1b, w932243, w477685, w310858⟩, h2, ⟨h3a, w233372, w300559, w658379, w637448 w233372 w300559 w658379⟩, ⟨w799314, w040426, w718466⟩,
    ⟨w041676, w632523, w363163, w378989, w316117⟩, w911673, w771104 w233372 w300559 w658379 w040426 w718466 w041676 w632523 w911673⟩

end

end w099071.I
