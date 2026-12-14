import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial NumberField Module w439130.V.w618655 w374723

section Algebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem w271338 (D : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    w927390 D u = v511422 D u * ∏ l, (u l)⁻¹ := by
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.transpose (Matrix.of fun i j => D j (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [w927390, v511422, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

private theorem w936188 (D : Derivation ℚ K K) (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) :
    D (aeval u p) = ∑ j, aeval u (pderiv j p) * D (u j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Finset.mul_sum, Pi.single_apply,
      mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval u), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc]

private theorem w880652 (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) : aeval u p ∈ gen u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem w011883 (hF : w739132) (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (i : Fin n)
    (r : MvPolynomial (Fin n) ℤ) (hu : w927390 D u ≠ 0) (hq : aeval u (pderiv i r) ≠ 0) :
    u i ≠ 0 ∧ aeval u r ≠ 0 ∧
      w927390 D u = aeval u r / (u i * aeval u (pderiv i r)) * w927390 D (Function.update u i (aeval u r)) ∧
      w927390 D (Function.update u i (aeval u r)) ≠ 0 := by
  classical
  set y := aeval u r with hy
  set q := aeval u (pderiv i r) with w072005
  have w513829 := w271338 D u
  have w728137 : ∏ l, (u l)⁻¹ ≠ 0 := by rw [w513829] at hu; exact right_ne_zero_of_mul hu
  have w083319 : v511422 D u ≠ 0 := by rw [w513829] at hu; exact left_ne_zero_of_mul hu
  have hui : u i ≠ 0 := fun h => w728137 (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  obtain ⟨-, D', hD', hmul⟩ := (hF K n D u).2 w083319
  have w215061 : D' i y = q := by
    rw [hy, w936188, Finset.sum_eq_single i]
    · rw [hD' i i]
      simp [w072005]
    · intro j _ hj
      rw [hD' i j]
      simp [Ne.symm hj]
    · simp
  have hy0 : y ≠ 0 := by
    intro h
    apply hq
    rw [← w215061, h, map_zero]
  have w500772 : v511422 D (Function.update u i y) = q * v511422 D u := by
    rw [hmul, (hF K n D' u).1 hD' i y, w215061]
  have w689457 : ∏ l, (Function.update u i y l)⁻¹ = (∏ l, (u l)⁻¹) * u i * y⁻¹ := by
    have h1 : (fun l => (Function.update u i y l)⁻¹) = Function.update (fun l => (u l)⁻¹) i y⁻¹ := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun l => (u l)⁻¹)]
    field_simp
  have hV : w927390 D (Function.update u i y) = q * v511422 D u * ((∏ l, (u l)⁻¹) * u i * y⁻¹) := by
    rw [w271338, w500772, w689457]
  refine ⟨hui, hy0, ?_, ?_⟩
  · rw [hV, w513829]
    field_simp
  · rw [hV]
    exact mul_ne_zero (mul_ne_zero hq w083319) (mul_ne_zero (mul_ne_zero w728137 hui) (inv_ne_zero hy0))

end Algebra

section w877358
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private theorem w573633 (m : ℤ) : v (m : E) ≤ 1 := by
  have w083233 : ∀ k : ℕ, v (k : E) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact w083233 _
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact w083233 _

private theorem w041540 {ι : Type} (w : ι → E) (hw : ∀ j, v (w j) ≤ 1) (p : MvPolynomial ι ℤ) :
    v (aeval w p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using w573633 v a
  | add p q hp hq => rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, aeval_X, map_mul]; exact (mul_le_mul hp (hw j) (apply_nonneg v _) zero_le_one).trans (le_of_eq (one_mul 1))

private theorem w594858 {N : ℕ} (hN : v (N.factorial : E) = 1) (m : ℤ) (hm : m ≠ 0) (hle : m.natAbs ≤ N) :
    v (m : E) = 1 := by
  have w083233 : ∀ k : ℕ, v (k : E) ≤ 1 := fun k => by exact_mod_cast w573633 v k
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hle
  have w728137 : v (m.natAbs : E) * v (t : E) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, ← ht]; exact hN
  have h1 : v (m.natAbs : E) = 1 := by
    have ha := w083233 m.natAbs
    have hb := w083233 t
    have ha0 := apply_nonneg v (m.natAbs : E)
    by_contra w713276
    have : v (m.natAbs : E) < 1 := lt_of_le_of_ne ha w713276
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact h1

private theorem w220428 {n : ℕ} (W : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin n → E)
    (hw : ∀ j, v (w j) ≤ 1) (x : E) (hx : 1 < v x) (h0 : W.eval₂ (aeval w).toRingHom x = 0) :
    v (aeval w W.leadingCoeff) < 1 := by
  have hx0 : 0 < v x := by linarith
  have key : ∀ m, v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k) * v x ≤ v x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : v (aeval w (W.coeff m) * x ^ m) ≤ v x ^ m := by
        rw [map_mul, map_pow]
        calc v (aeval w (W.coeff m)) * v x ^ m ≤ 1 * v x ^ m :=
              mul_le_mul_of_nonneg_right (w041540 v w hw _) (pow_nonneg hx0.le _)
          _ = v x ^ m := one_mul _
      have hxm : v x ^ m ≤ v x ^ (m + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ m)
      calc v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k + aeval w (W.coeff m) * x ^ m) * v x
          ≤ max (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k)) (v (aeval w (W.coeff m) * x ^ m)) * v x :=
            mul_le_mul_of_nonneg_right (FinitePlace.add_le v _ _) hx0.le
        _ ≤ v x ^ (m + 1) := by
            rcases le_total (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k))
              (v (aeval w (W.coeff m) * x ^ m)) with hle | hle
            · rw [max_eq_right hle, pow_succ]
              exact mul_le_mul_of_nonneg_right hm hx0.le
            · rw [max_eq_left hle]; exact ih.trans hxm
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
  have hd : aeval w W.leadingCoeff * x ^ W.natDegree =
      -∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k := eq_neg_of_add_eq_zero_right h0
  have w573381 : v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x ≤ v x ^ W.natDegree := by
    have h := key W.natDegree
    have hd' : ∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k =
        -(aeval w W.leadingCoeff * x ^ W.natDegree) := by rw [hd, neg_neg]
    rwa [hd', map_neg_eq_map, map_mul, map_pow] at h
  have hpos : 0 < v x ^ W.natDegree := pow_pos hx0 _
  have hc0 := apply_nonneg v (aeval w W.leadingCoeff)
  have h2 : v (aeval w W.leadingCoeff) * v x ≤ 1 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : v x ^ W.natDegree < v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x := by nlinarith
    linarith
  nlinarith

private theorem w416635 {n : ℕ} {r : MvPolynomial (Fin n) ℤ} (hd : r.totalDegree ≠ 0) :
    ∃ i, pderiv i r ≠ 0 := by
  obtain ⟨m, hm, j, hj⟩ : ∃ m ∈ r.support, ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hd ((totalDegree_eq_zero_iff (p := r)).mpr fun m hm j => by_contra fun hj => hc ⟨m, hm, j, hj⟩)
  refine ⟨j, fun h => ?_⟩
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single j 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial (Fin n) ℤ).coeff (m - Finsupp.single j 1) = 0 := by simp
  rw [h0] at h1
  have h2 : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) h2 h1

private theorem w585398 {n : ℕ} (r : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    (pderiv i r).totalDegree + 1 ≤ r.totalDegree ∨ pderiv i r = 0 := by
  by_cases h : pderiv i r = 0
  · exact Or.inr h
  left
  have key : ∀ m ∈ (pderiv i r).support, (m.sum fun _ e => e) + 1 ≤ r.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ r.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i r).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  have h1 := key m hm
  have h2 : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := Finset.sup_le fun m hm => by
    have := key m hm
    omega
  omega

private theorem w806215 {n : ℕ} (w : Fin n → E) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) {b : ℕ} {r : MvPolynomial (Fin n) ℤ}
    (hb : v992012 b r) (w774095 : b ≤ M) (hr : r ≠ 0) (hd : r.totalDegree = 0) : v (aeval w r) = 1 := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  have h0 : r.coeff 0 ≠ 0 := by
    intro h
    apply hr
    rw [hd, h, C_0]
  rw [hd, aeval_C, algebraMap_int_eq, eq_intCast]
  apply hM _ h0
  have h1 : (r.coeff 0).natAbs ≤ 2 ^ b :=
    le_trans (Finset.single_le_sum (f := fun a => (r.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h0)) hb.2
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) w774095)

private theorem w789336 {n : ℕ} (w : Fin n → E) (hw : ∀ j, v (w j) ≤ 1) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) :
    ∀ (k b : ℕ) (r : MvPolynomial (Fin n) ℤ), r.totalDegree ≤ k → 2 ^ k * b ≤ M → v992012 b r → r ≠ 0 →
      v (aeval w r) < 1 → ∃ (r' : MvPolynomial (Fin n) ℤ) (i : Fin n), v992012 (2 ^ k * b) r' ∧
        v (aeval w r') < 1 ∧ v (aeval w (pderiv i r')) = 1 := by
  intro k
  induction k with
  | zero =>
    intro b r hd w777486 hb hr0 hlt
    have := w806215 v w M hM hb (by simpa using w777486) hr0 (by omega)
    linarith
  | succ k ih =>
    intro b r hd w777486 hb hr0 hlt
    have w051119 : b ≤ 2 ^ (k + 1) * b := Nat.le_mul_of_pos_left b (by positivity)
    by_cases w579870 : r.totalDegree = 0
    · have := w806215 v w M hM hb (w051119.trans w777486) hr0 w579870
      linarith
    obtain ⟨i, hi⟩ := w416635 w579870
    by_cases h1 : v (aeval w (pderiv i r)) = 1
    · exact ⟨r, i, (w951798 (Fin n) (Fin n) b _ r r).1 w051119 hb, hlt, h1⟩
    · have hlt' : v (aeval w (pderiv i r)) < 1 := lt_of_le_of_ne (w041540 v w hw _) h1
      have w795580 : (pderiv i r).totalDegree ≤ k := by
        rcases w585398 r i with h | h
        · omega
        · exact absurd h hi
      have w131320 : 2 ^ k * (2 * b) ≤ M := by rw [← mul_assoc, ← pow_succ]; exact w777486
      obtain ⟨r', i', w860464, h2', w977972⟩ :=
        ih (2 * b) (pderiv i r) w795580 w131320 ((w951798 (Fin n) (Fin n) b b r r).2.2.2.2.2.2.2.2.1 hb i) hi hlt'
      exact ⟨r', i', by rwa [pow_succ, mul_assoc], h2', w977972⟩

end w877358

section w991617

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have h := (w951798 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem w954167 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (2 * g) (pderiv i P) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem w983349 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (i : σ) :
    v992012 (1 + g) (X i * P) :=
  (w951798 σ σ 1 g (X i) P).2.2.2.2.2.2.1 ((w951798 σ σ 1 g (X i) P).2.2.1 i) hP

private theorem w670129 {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : v992012 g P) :
    w596923 g (optionEquivLeft ℤ σ P) :=
  (w951798 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498 h hb, he⟩

private theorem w175912 {n : ℕ} {X : w523590 n} {E : Type} [Field E] {z : w267866 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.w597018 z e) : X.w597018 z e' :=
  fun f hf => hz f (w968506 h hf)

private theorem w555006 {K E : Type} [Field K] [Field E] (z : w267866 K E) : z.val 0 = 0 := by
  unfold w267866.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem w657288 {σ R : Type} [CommRing R] (P : MvPolynomial (Option σ) ℤ) (y : R) (w : σ → R) :
    aeval (fun o : Option σ => o.elim y w) P = (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y := by
  have h : ((Polynomial.eval₂RingHom (aeval w).toRingHom y).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim y w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact (RingHom.congr_fun h P).symm

end w991617

theorem w619362 : w289137 := by
  intro hF G G' hL hS hV s n X E _ _ z v u x w217862 hgen hfac hframe hunit hx hxv
  obtain ⟨-, w890316, w531083, -⟩ := hS
  have hG := hL.1
  have hns : n ≤ s := w217862.2.1
  let B : w198150 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hind : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x u) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_option, Cardinal.mk_fin] at h1
    have h2 : n + 1 ≤ n := by exact_mod_cast h1
    omega
  obtain ⟨H, w152520, w954584, w708344⟩ := w531083 B (s + 1) (Option (Fin n)) (fun o => o.elim x u)
    ⟨by simp [B]; omega, by simp; omega, fun o => by
      cases o with
      | none => exact w968506 (by omega) hx
      | some l => exact w968506 (by omega) (hframe.1 l)⟩ hind
  set W := optionEquivLeft ℤ (Fin n) H with hW
  have w703229 : w596923 (G (s + 1)) W := w670129 w954584
  have w547309 : W ≠ 0 := fun h => w152520 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  set w858269 := G (s + 1) with hB0
  set w971503 := 2 ^ w858269 * w858269 * 2 with hB1
  set g := s + w971503 + 1 with hg
  have hp2 : ∀ b, 2 ^ (b + 2) ≤ G b := fun b => (Nat.pow_le_pow_left (by omega) _).trans (hG.2 b)
  have hlt : ∀ b, b < G b := fun b => by have := hp2 b; have := Nat.lt_two_pow_self (n := b + 2); omega
  have w059894 : Monotone (fun k => G^[k] s) := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hL' : ∀ {x : ℕ}, x ≤ G (G (G (G (G (G s))))) → x ≤ G' s := fun hx =>
    (hx.trans (w059894 (show 6 ≤ 99 by norm_num))).trans (hL.2 s)
  have e2 : w858269 ≤ G (G s) := hG.1 (hlt s)
  have w694113 : w971503 ≤ G (G (G s)) := by
    refine le_trans ?_ ((hG.2 w858269).trans (hG.1 e2))
    calc 2 ^ w858269 * w858269 * 2 ≤ (w858269 + 2) ^ w858269 * (w858269 + 2) * (w858269 + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) w858269) (by omega)) (by omega)
      _ = (w858269 + 2) ^ (w858269 + 2) := by ring
  have w033666 : G w971503 ≤ G (G (G (G s))) := hG.1 w694113
  have hsB : s ≤ w971503 := by
    have h1 := hlt (s + 1)
    have h2 : w858269 ≤ w971503 := by rw [hB1]; have := Nat.one_le_two_pow (n := w858269); nlinarith
    omega
  have eg : g ≤ G w971503 := by
    have h1 := hp2 w971503
    have h2 := Nat.lt_two_pow_self (n := w971503)
    have h3 : 2 ^ (w971503 + 2) = 4 * 2 ^ w971503 := by ring
    omega
  have hb1 : 2 ^ w971503 ≤ G' s := hL' (((Nat.pow_le_pow_right (by norm_num) (by omega : w971503 ≤ w971503 + 2)).trans
    (hp2 w971503)).trans (w033666.trans ((hlt _).le.trans (hlt _).le)))
  have hb2 : G g ≤ G' s := hL' ((hG.1 (eg.trans w033666)).trans (hlt _).le)
  have w924906 : G (G g) ≤ G' s := hL' (hG.1 (hG.1 (eg.trans w033666)))
  have hsg : s ≤ g := by omega
  have w839725 : g ≤ G g := (hlt g).le
  obtain ⟨-, hinv, w107972⟩ := hV (G g) n X E z (by omega) (w175912 w924906 hgen)
  have hu' : ∀ l, w854558 (G g) X.τ (u l) := fun l => w968506 (by omega) (hframe.1 l)
  set w := z.val ∘ u with hw
  have hw1 : ∀ j, v (w j) ≤ 1 := fun j => (hunit j).le
  have hrel : W.eval₂ (aeval w).toRingHom (z.val x) = 0 := by
    have h := ((w107972 (Option (Fin n)) (fun o => o.elim x u) (fun o => by
      cases o with
      | none => exact w968506 (by omega) hx
      | some l => exact hu' l)).1 H).1
    rw [w708344, w555006] at h
    have h' : (z.val ∘ fun o : Option (Fin n) => o.elim x u) = fun o => o.elim (z.val x) w := by
      funext o; cases o <;> rfl
    rw [h', w657288] at h
    exact h.symm
  have hlead := w220428 v W w hw1 (z.val x) hxv hrel
  have hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ w971503 → v (m : E) = 1 :=
    fun m hm hle => w594858 v hfac m hm (hle.trans hb1)
  obtain ⟨r, i, w877478, w581739, hdr⟩ := w789336 v w hw1 w971503 hM w858269 w858269 W.leadingCoeff (w703229.2 _).1
    (by rw [hB1]; omega) (w703229.2 _) (Polynomial.leadingCoeff_ne_zero.mpr w547309) hlead
  have w349395 : z.val (aeval u (pderiv i r)) = aeval w (pderiv i r) := ((w107972 (Fin n) u hu').1 _).1
  have w190203 : aeval u (pderiv i r) ≠ 0 := by
    intro h
    rw [h, w555006] at w349395
    rw [← w349395, map_zero] at hdr
    exact zero_ne_one hdr
  obtain ⟨hui, hy0, heq, w713276⟩ := w011883 hF X.D u i r hframe.2 w190203
  have w840286 : v992012 g r := w586498 (by omega) w877478
  have hbg : v992012 g (MvPolynomial.X i * pderiv i r) := w586498 (by omega) (w983349 (w954167 w877478 i) i)
  have hQ : ∀ (a b : MvPolynomial (Fin n) ℤ) (y : X.K), v992012 g a → v992012 g b → aeval u b ≠ 0 →
      aeval u b * y = aeval u a → w854558 (G g) X.τ y := fun a b y ha hb w055743 hy =>
    (w890316 B g (Fin n)).1 u y (fun l => w968506 hsg (hframe.1 l)) ⟨a, b, ha, hb, w055743, hy⟩
  have hbu : aeval u (MvPolynomial.X i * pderiv i r) = u i * aeval u (pderiv i r) := by simp
  have w846707 : u i * aeval u (pderiv i r) ≠ 0 := mul_ne_zero hui w190203
  have hy : w854558 (G g) X.τ (aeval u r) := hQ r 1 _ w840286 (w002415 g) (by simp) (by simp)
  have ht : w854558 (G g) X.τ (u i * aeval u (pderiv i r)) :=
    hQ (MvPolynomial.X i * pderiv i r) 1 _ hbg (w002415 g) (by simp) (by rw [hbu]; simp)
  have w132991 : w854558 (G g) X.τ (u i * aeval u (pderiv i r))⁻¹ :=
    hQ 1 (MvPolynomial.X i * pderiv i r) _ (w002415 g) hbg (by rwa [hbu]) (by rw [hbu, mul_inv_cancel₀ w846707, map_one])
  have hc : w854558 (G g) X.τ (aeval u r / (u i * aeval u (pderiv i r))) :=
    hQ r (MvPolynomial.X i * pderiv i r) _ w840286 hbg (by rwa [hbu]) (by rw [hbu, mul_div_cancel₀ _ w846707])
  refine ⟨Function.update u i (aeval u r), aeval u r / (u i * aeval u (pderiv i r)), ⟨fun l => ?_, w713276⟩, ?_,
    w968506 hb2 hc, heq, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]; exact w968506 hb2 hy
    · rw [Function.update_of_ne h]; exact w968506 (by omega) (hframe.1 l)
  · exact div_mem (w880652 u r)
      (mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (w880652 u _))
  ·
    obtain ⟨-, htv⟩ := hinv _ w846707 ht
    have w623760 : aeval u r / (u i * aeval u (pderiv i r)) =
        aeval (fun o : Option (Fin n) => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (MvPolynomial.X none * rename some r) := by
      rw [map_mul, aeval_X, aeval_rename]
      simp only [Option.elim, div_eq_mul_inv]
      rw [mul_comm]
      rfl
    have w144612 := ((w107972 (Option (Fin n)) (fun o => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (fun o => by
      cases o with
      | none => exact w132991
      | some l => exact hu' l)).1 (MvPolynomial.X none * rename some r)).1
    have w277177 : z.val (u i * aeval u (pderiv i r)) = w i * aeval w (pderiv i r) := by
      rw [← hbu, ((w107972 (Fin n) u hu').1 _).1]; simp [hw]
    rw [← w623760, map_mul, aeval_X, aeval_rename] at w144612
    simp only [Function.comp_apply, Option.elim] at w144612
    rw [w144612, htv, w277177, map_mul, map_inv₀, map_mul, hdr]
    change (v (w i) * 1)⁻¹ * v (aeval w r) < 1
    rw [show v (w i) = 1 from hunit i]
    simpa using w581739

end w439130.w705092.Cone
