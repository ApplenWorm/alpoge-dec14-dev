module
public import P.M60519
public import P.M25435

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {d e n : ℕ} {u v G : R[X][Y]}

theorem w096936 (A : v126896 d → R) : w856334 d (w548488 A) := by
  intro i j hij
  by_contra hlt
  exact hij (w316789 A (by omega))

theorem w201554 (A : v126896 n → R) : w856334 n (w332808 A) := by
  intro i j hij
  by_contra hlt
  exact hij (w264274 A (by omega))

theorem w514267 (a : Fin (n + 1) × Fin (n - 1)) : w856334 (2 * n) (w460232 R n a) := by
  intro i j hij
  rw [w460232, coeff_monomial] at hij
  split_ifs at hij with hj
  · rw [coeff_monomial] at hij
    split_ifs at hij with hi
    · have := a.1.isLt
      have := a.2.isLt
      omega
    · exact absurd rfl hij
  · exact absurd (coeff_zero i) hij

theorem w856334.smul (h : w856334 d u) (c : R) : w856334 d (c • u) := by
  intro i j hij
  simp only [coeff_smul, smul_eq_mul] at hij
  exact h i j (right_ne_zero_of_mul hij)

theorem w856334.w295056 (h : w856334 d u) : w856334 (d - 1) (w295056 u) := by
  intro i j hij
  rw [w612616, coeff_derivative] at hij
  have := h (i + 1) j (left_ne_zero_of_mul hij)
  omega

theorem w856334.w076590 (hG : w856334 n G) (h : w856334 d u) : w856334 (n + d - 1) (w076590 G u) := by
  exact ((hG.v367928.mul h.w295056).v121055 (hG.w295056.mul h.v367928)).mono (by omega)

theorem w856334.w134753 (hG : w856334 n G) (h : w856334 d u) (h' : w856334 e v) :
    w856334 (n + d + e) (w134753 G u v) := by
  exact ((h.mul (hG.w076590 h')).mono (by omega)).v121055 ((h'.mul (hG.w076590 h)).mono (by omega))

private theorem w502221 (hm : G.Monic) (hG : w856334 G.natDegree G) :
    ∀ (k : ℕ) (u : R[X][Y]), u.natDegree < k → w856334 d u → w856334 d (u %ₘ G) := by
  intro k
  induction k with
  | zero => intro u hk; omega
  | succ k ih =>
    intro u hk h
    cases subsingleton_or_nontrivial R with
    | inl hR => exact fun i j hij => absurd (Subsingleton.elim _ _) hij
    | inr hR =>
    rcases eq_or_ne u 0 with rfl | hu0
    · rwa [zero_modByMonic]
    by_cases hlt : u.degree < G.degree
    · rwa [(modByMonic_eq_self_iff hm).2 hlt]
    have hle : G.degree ≤ u.degree := not_lt.1 hlt
    have hN : G.natDegree ≤ u.natDegree := natDegree_le_natDegree hle
    have hud := h.v951357
    set t : R[X][Y] := C u.leadingCoeff * Y ^ (u.natDegree - G.natDegree) with ht
    have w795580 := div_wf_lemma ⟨hle, hu0⟩ hm
    have key : u %ₘ G = (u - G * t) %ₘ G := by
      rw [sub_modByMonic, self_mul_modByMonic hm, sub_zero]
    have w446516 : w856334 d (u - G * t) := by
      refine h.v121055 ((hG.mul ((w030161 (h.w568967 u.natDegree)).mul
        (w914944.pow (u.natDegree - G.natDegree)))).mono ?_)
      omega
    rw [key]
    rcases eq_or_ne (u - G * t) 0 with h0 | h0
    · rw [h0, zero_modByMonic]
      exact fun i j hij => by simp at hij
    exact ih _ ((natDegree_lt_natDegree h0 w795580).trans_le (Nat.lt_succ_iff.1 hk)) w446516

theorem w856334.v439107 (hm : G.Monic) (hG : w856334 G.natDegree G) (h : w856334 d u) :
    w856334 d (u %ₘ G) := by
  exact w502221 hm hG (u.natDegree + 1) u (Nat.lt_succ_self _) h

theorem w856334.w853463 {a b c : R[X][Y]} (ha : w856334 e a) (hb : w856334 e b) (hc : w856334 e c) (d : ℕ)
    (q : R[X][Y]) : w856334 (d * e) (w853463 d q a b c) := by
  refine w856334.v078602 _ fun j hj => w856334.v078602 _ fun i hi => ?_
  rw [Finset.mem_range] at hi hj
  have h0 : w856334 0 (algebraMap R R[X][Y] ((q.coeff j).coeff i)) := by
    rw [Polynomial.algebraMap_apply]
    exact w030161 (by simp)
  refine (((h0.mul (hb.pow i)).mul (hc.pow j)).mul (ha.pow (d - i - j))).mono (le_of_eq ?_)
  have hd : i + j + (d - i - j) = d := by omega
  calc 0 + i * e + j * e + (d - i - j) * e = (i + j + (d - i - j)) * e := by ring
    _ = d * e := by rw [hd]

theorem w270250 [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (d : ℕ) (q : R[X][Y]) (a b c : S) :
    f (w853463 d q a b c) = w853463 d q (f a) (f b) (f c) := by
  simp only [w853463, map_sum, map_mul, map_pow, AlgHom.commutes]

theorem w944670 (f : R →+* S) (d : ℕ) (q a b c : R[X][Y]) :
    w853463 d (q.map (mapRingHom f)) (a.map (mapRingHom f)) (b.map (mapRingHom f)) (c.map (mapRingHom f)) =
      (w853463 d q a b c).map (mapRingHom f) := by
  simp [w853463, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

theorem w074764 [Algebra R S] {α : Type} (s : Finset α) (d : ℕ) (t : α → R) (q : α → R[X][Y])
    (a b c : S) : w853463 d (∑ l ∈ s, t l • q l) a b c = ∑ l ∈ s, t l • w853463 d (q l) a b c := by
  simp only [w853463, finsetSum_coeff, coeff_smul, smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def]
  ring

theorem w856334.w113752 [Algebra R S] (h : w856334 d u) (w a b : S) :
    w439130.w250134.w853463 d u w (a * w) (b * w) = w ^ d * aevalAeval a b u := by
  rw [h.w365804, ← w167107, mul_one, mul_comm a, mul_comm b]

theorem w818322.w853463 {ι : Type} {E A B C : w244453 ι} (hE : w818322 E) (hA : w818322 A) (hB : w818322 B)
    (hC : w818322 C) (d : ℕ) : w818322 fun R _ x => w439130.w250134.w853463 d (E R x) (A R x) (B R x) (C R x) := by
  intro R S _ _ f x
  simp only [hE R S f x, hA R S f x, hB R S f x, hC R S f x]
  exact w944670 f d _ _ _ _

end w439130.w250134
