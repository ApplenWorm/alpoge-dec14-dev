module

public import P.M50631

@[expose] public section

namespace w357961.v810778.w152346
open Finset Classical
open Fintype (card)
noncomputable section

def v040221 (i k : ℕ) : w213904 →+ (Fin i → ZMod k) where
  toFun e j := (e j : ℤ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def box (i d : ℕ) : Set w213904 := {e | (∀ j ∈ e.support, j < i) ∧ v725453 e ≤ d}

lemma w273054 (e : w213904) (j : ℕ) : (e j).natAbs ≤ v725453 e := by
  by_cases hj : j ∈ e.support
  · exact single_le_sum (f := fun k => (e k).natAbs) (fun _ _ => Nat.zero_le _) hj
  · simp [Finsupp.notMem_support_iff.1 hj]

lemma w959255 (i d : ℕ) : Set.InjOn (v040221 i (2 * d + 1)) (box i d) := by
  intro e he e' w681963 h
  ext j
  by_cases hj : j < i
  · have hdvd : ((2 * d + 1 : ℕ) : ℤ) ∣ e' j - e j :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h ⟨j, hj⟩)
    have h1 := (w273054 e j).trans he.2
    have h2 := (w273054 e' j).trans w681963.2
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
    omega
  · rw [Finsupp.notMem_support_iff.1 fun k => hj (he.1 j k), Finsupp.notMem_support_iff.1 fun k => hj (w681963.1 j k)]

lemma w591109 (i d : ℕ) (P : w213904 → Prop) :
    ∃ φ : AddMonoidAlgebra ℤ (Fin i → ZMod (2 * d + 1)) →+ ℚ, ∀ w : w654877, (∀ e ∈ w.coeff.support, e ∈ box i d) →
      w310899 P w = φ (AddMonoidAlgebra.mapDomainRingHom ℤ (v040221 i (2 * d + 1)) w) := by
  let s := Function.invFunOn (v040221 i (2 * d + 1)) (box i d)
  refine ⟨AddMonoidHom.mk' (fun v => w310899 P (AddMonoidAlgebra.mapDomain s v)) fun v v' => ?_, fun w hw => ?_⟩
  · rw [AddMonoidAlgebra.mapDomain_add, w202668]
  · refine congrArg (w310899 P) (AddMonoidAlgebra.coeff_injective ?_)
    change w.coeff = Finsupp.mapDomain s (Finsupp.mapDomain (v040221 i (2 * d + 1)) w.coeff)
    rw [← Finsupp.mapDomain_comp, Finsupp.mapDomain_congr (g := id), Finsupp.mapDomain_id]
    exact fun e he => (w959255 i d).leftInvOn_invFunOn (hw e he)

lemma w006271 {G : Type} [Fintype G] [AddMonoid G] (φ : AddMonoidAlgebra ℤ G →+ ℚ)
    (a b : AddMonoidAlgebra ℤ G) : φ (a * b) = ∑ g, a.coeff g * φ (.single g 1 * b) := by
  have ha : a = ∑ g, a.coeff g • AddMonoidAlgebra.single g 1 := by
    ext g
    simp
  conv_lhs => rw [ha, sum_mul, map_sum]
  exact sum_congr rfl fun g _ => by rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul]

theorem w703483 {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M] {i d : ℕ} (P : w213904 → Prop) (T : X → Y → w654877)
    (A : M → X → w654877) (B : M → Y → w654877) (hT : ∀ x y, T x y = ∑ m, A m x * B m y)
    (w046396 : ∀ x y, ∀ e ∈ (T x y).coeff.support, e ∈ box i d) :
    (Matrix.of fun x y => w310899 P (T x y)).rank ≤ (2 * d + 1) ^ i * card M := by
  obtain ⟨φ, hφ⟩ := w591109 i d P
  set π := AddMonoidAlgebra.mapDomainRingHom ℤ (v040221 i (2 * d + 1))
  let A' : Matrix X ((Fin i → ZMod (2 * d + 1)) × M) ℚ := Matrix.of fun x k => (π (A k.2 x)).coeff k.1
  let B' : Matrix ((Fin i → ZMod (2 * d + 1)) × M) Y ℚ := Matrix.of fun k y => φ (.single k.1 1 * π (B k.2 y))
  have hAB : (Matrix.of fun x y => w310899 P (T x y)) = A' * B' := by
    ext x y
    rw [Matrix.of_apply, hφ _ (w046396 x y), hT, map_sum, map_sum, Matrix.mul_apply, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun m _ => by rw [map_mul, w006271]; rfl
  rw [hAB]
  refine (Matrix.rank_mul_le_left _ _).trans (A'.rank_le_card_width.trans_eq ?_)
  simp

variable {X : Type} [Fintype X]

lemma w337850 (A : Matrix X X ℚ) (r : X → ℚ) (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [← Matrix.det_transpose, Matrix.det_apply', ← Fintype.card_perm, ← nsmul_eq_mul, ← card_univ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  have hs : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
  rw [abs_mul, hs, one_mul, abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => h x _

def w392675 (S : Finset X) (A E : Matrix X X ℚ) : Matrix X X ℚ := Matrix.of fun x y => if x ∈ S then A x y else E x y

lemma w141190 (A E : Matrix X X ℚ) (S : Finset X) (h : (w392675 S A E).det ≠ 0) :
    #S ≤ A.rank := by
  have h1 := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp (fun x : S => x.1) Subtype.val_injective
  have h2 : LinearIndependent ℚ fun x : S => A.row x := by
    convert h1 using 1
    ext x y
    simp [Matrix.row, w392675]
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card h2]
  exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩))

lemma w214486 (A E : Matrix X X ℚ) {a ε : ℚ} (hε : 0 < ε) (w613749 : ε ≤ a) (hA : ∀ x y, |A x y| ≤ a)
    (hE : ∀ x y, |E x y| ≤ ε) :
    |(A + E).det| ≤ 2 ^ card X * ((card X).factorial * (ε ^ card X * (a / ε) ^ A.rank)) := by
  have w354342 : (A + E).det = ∑ S : Finset X, (w392675 S A E).det := by
    refine ((Matrix.detRowAlternating (n := X) (R := ℚ)).map_add_univ A E).trans (sum_congr rfl fun S _ => ?_)
    refine congrArg Matrix.det (Matrix.ext fun x y => ?_)
    by_cases hx : x ∈ S
    · exact (congrFun (S.piecewise_eq_of_mem A E hx) y).trans (ite_eq_left hx).symm
    · exact (congrFun (S.piecewise_eq_of_notMem A E hx) y).trans (ite_eq_right hx).symm
  have hcard : (2 : ℚ) ^ card X = card (Finset X) := by simp
  have h1 : 1 ≤ a / ε := (one_le_div hε).2 w613749
  rw [w354342, hcard, ← nsmul_eq_mul, ← card_univ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun S _ => ?_)
  by_cases h0 : (w392675 S A E).det = 0
  · rw [h0, abs_zero]; positivity
  refine (w337850 _ (fun x => ε * if x ∈ S then a / ε else 1) fun x y => ?_).trans ?_
  · by_cases hx : x ∈ S
    · simpa [w392675, hx, mul_div_cancel₀ _ hε.ne'] using hA x y
    · simpa [w392675, hx] using hE x y
  · rw [prod_mul_distrib, prod_const, card_univ, prod_ite_mem, univ_inter, prod_const]
    have := w141190 A E S h0
    gcongr

lemma w761184 (Z : Matrix X X ℤ) : 1 ≤ |(1 - 2 • Z).det| := by
  refine Int.one_le_abs fun h0 => ?_
  have h := (Int.castRingHom (ZMod 2)).map_det (1 - 2 • Z)
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix (2 • Z) = 0 := by
    rw [map_nsmul]
    ext x y
    rw [Matrix.smul_apply, two_nsmul, CharTwo.add_self_eq_zero, Matrix.zero_apply]
  rw [h0, map_zero, map_sub, map_one, h2, sub_zero, Matrix.det_one] at h
  exact zero_ne_one h

lemma w142693 (A : Matrix X X ℚ) {h : ℕ} (hN : 0 < card X) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, w217070 (1 / (16 * card X)) (v777704 (x = y) / 2) (A x y)) :
    (4 : ℚ) ^ card X ≤ (2 ^ h * (16 * card X)) ^ A.rank := by
  choose z hz using hc
  set N := card X
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  let E : Matrix X X ℚ := Matrix.of fun x y => v777704 (x = y) / 2 - z x y - A x y
  have hE : ∀ x y, |E x y| ≤ 1 / (16 * N) := fun x y => by
    simpa only [E, Matrix.of_apply, sub_right_comm] using hz x y
  have hodd : 1 ≤ 2 ^ N * |(A + E).det| := by
    have hM : (Int.castRingHom ℚ).mapMatrix (1 - 2 • Matrix.of z) = (2 : ℚ) • (A + E) := by
      ext x y
      simp only [E, Matrix.one_apply, w077934, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply]
      split_ifs
      · simp; ring
      · simp
    have h1 : (1 : ℚ) ≤ |(((1 - 2 • Matrix.of z).det : ℤ) : ℚ)| := by exact_mod_cast w761184 (Matrix.of z)
    rwa [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det, hM, Matrix.det_smul, abs_mul, abs_pow, abs_two] at h1
  have hle : (1 : ℚ) / (16 * N) ≤ 2 ^ h :=
    (div_le_one (by positivity)).2 (by linarith) |>.trans (one_le_pow₀ one_le_two)
  have w557112 := w214486 A E (by positivity) hle hA hE
  have hfac : (N.factorial : ℚ) ≤ N ^ N := by exact_mod_cast N.factorial_le_pow
  rw [div_div_eq_mul_div, div_one] at w557112
  generalize ((2 : ℚ) ^ h * (16 * N)) ^ A.rank = R at w557112 ⊢
  have hR : 0 ≤ R := by
    by_contra hneg
    have : (2 : ℚ) ^ N * (N.factorial * ((1 / (16 * N)) ^ N * R)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity)
        (mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)))
    exact (abs_nonneg _).not_gt (w557112.trans_lt this)
  calc (4 : ℚ) ^ N = 4 ^ N * 1 := (mul_one _).symm
    _ ≤ 4 ^ N * (2 ^ N * (2 ^ N * (N ^ N * ((1 / (16 * N)) ^ N * R)))) := by
        refine mul_le_mul_of_nonneg_left (hodd.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left (w557112.trans ?_) (by positivity)
        gcongr
    _ = (4 * 2 * 2 * N * (1 / (16 * N))) ^ N * R := by simp only [mul_pow]; ring
    _ = R := by rw [show (4 * 2 * 2 * N * (1 / (16 * N)) : ℚ) = 1 by field_simp; norm_num, one_pow, one_mul]

theorem w056803 (A : Matrix X X ℚ) {h : ℕ} (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, w217070 (1 / (16 * card X)) (v777704 (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := by
  rcases (card X).eq_zero_or_pos with h0 | hN
  · omega
  have h1 : 4 ^ card X ≤ (2 ^ h * (16 * card X)) ^ A.rank := by exact_mod_cast w142693 A hN hA hc
  have h2 : 2 ^ h * (16 * card X) ≤ 2 ^ (h + Nat.log 2 (card X) + 8) := by
    have := Nat.lt_pow_succ_log_self one_lt_two (card X)
    rw [add_assoc, pow_add, pow_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h3 : 2 ^ card X ≤ (2 ^ (h + Nat.log 2 (card X) + 8)) ^ A.rank :=
    ((Nat.pow_le_pow_left (by norm_num) _).trans h1).trans (Nat.pow_le_pow_left h2 _)
  rwa [← pow_mul, Nat.pow_le_pow_iff_right one_lt_two, mul_comm] at h3

end
end w357961.v810778.w152346
