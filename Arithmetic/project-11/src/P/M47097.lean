import P.M33178

section

noncomputable section
namespace w403962.w820376.w552837
namespace w885250
open Polynomial

section w239966
variable {A : Type*} [CommRing A]

theorem w077075 (p : A[X]) (a : A) (k : ℕ) : (p.comp (C a * X)).coeff k =
    p.coeff k * a ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def v746314 (p : A[X]) (m c c' : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))

theorem v837753 (p : A[X]) (m c c' k : ℕ) : (v746314 p m c c').coeff k =
    if k ≤ m then (if k = m then 1 else p.coeff k * ((c ^ (m - 1 - k) * c' ^ (m - k) : ℕ) : A))
        else 0 := by
  simp only [v746314, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) k]
  simp [Finset.mem_range]

theorem w154584 (p : A[X]) (m c c' : ℕ) : (v746314 p m c c').natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by rw [v837753, ite_eq_right (by omega)]

theorem w622649 (p : A[X]) (m c c' : ℕ) : (v746314 p m c c').Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (w154584 p m c c') (by simp [v837753])

theorem w158157 (p : A[X]) {m c c' : ℕ} (hm : 1 ≤ m) (hc : p.coeff m = c)
    (hp : p.natDegree ≤ m) :
    (v746314 p m c c').comp (C ((c * c' : ℕ) : A) * X) =
        C ((c ^ (m - 1) * c' ^ m : ℕ) : A) * p := by
  ext k
  rw [w077075, v837753, coeff_C_mul]
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨j, rfl⟩ : ∃ j, m = k + 1 + j := ⟨m - k - 1, by omega⟩
    rw [ite_eq_left h.le, ite_eq_right h.ne, show k + 1 + j - 1 - k =
        j by omega, show k + 1 + j - k = j + 1 by omega,
      show k + 1 + j - 1 = k + j by omega]
    push_cast; ring
  · simp only [le_refl, ite_true, hc]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; push_cast; ring
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)]; simp

end w239966

section Order
variable {K : Type*} [Field K]

def w134569 (g : K[X]) (z : K) : ℕ := (taylor z g).natTrailingDegree

theorem w127968 {g : K[X]} {z : K} (hg : g ≠ 0) (hz : g.eval z = 0) : 1 ≤
    w134569 g z := by
  by_contra h
  have h0 : w134569 g z = 0 := by omega
  have : (taylor z g).trailingCoeff = 0 := by
    rw [trailingCoeff, ← w134569, h0, taylor_coeff_zero, hz]
  exact hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 this))

theorem w025154 (g : K[X]) (z : K) : w134569 g z ≤ g.natDegree :=
  (natTrailingDegree_le_natDegree _).trans (natDegree_taylor g z).le

theorem w288330 (g : K[X]) (z : K) (hg : g ≠ 0) (hz : g.eval z = 0) :
    (hasseDeriv (w134569 g z - 1) g).eval z = 0 := by
  rw [← taylor_coeff]
  exact coeff_eq_zero_of_lt_natTrailingDegree
      (by have := w127968 hg hz; unfold w134569 at this ⊢; omega)

theorem w986884 [CharZero K] (g : K[X]) (z : K) (hg : g ≠ 0)
    (hz : g.eval z = 0) :
    (derivative (hasseDeriv (w134569 g z - 1) g)).eval z ≠ 0 := by
  have h1 := w127968 hg hz
  have hcomp := congrArg (fun L => L g) (hasseDeriv_comp (R := K) 1 (w134569 g z - 1))
  simp only [LinearMap.comp_apply, hasseDeriv_one, LinearMap.smul_apply] at hcomp
  rw [hcomp, show 1 + (w134569 g z - 1) = w134569 g z by omega, Nat.choose_one_right, eval_smul,
    ← taylor_coeff, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_
  have : (taylor z g).trailingCoeff ≠ 0 :=
      fun h => hg ((taylor_eq_zero z g).1 (trailingCoeff_eq_zero.1 h))
  exact this

end Order

section w991617
variable {σ : Type}

theorem w346360 (n : ℤ) (P : MvPolynomial σ ℤ) : w403962.w526300 (MvPolynomial.C n * P) ≤
    n.natAbs * w403962.w526300 P := by
  unfold w403962.w526300
  rw [Finset.mul_sum]
  calc ∑ u ∈ (MvPolynomial.C n * P).support, ((MvPolynomial.C n * P).coeff u).natAbs
      ≤ ∑ u ∈ P.support, ((MvPolynomial.C n * P).coeff u).natAbs := by
        refine Finset.sum_le_sum_of_subset fun u hu => ?_
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hu
        exact MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hu)
    _ = _ := Finset.sum_congr rfl fun u _ => by rw [MvPolynomial.coeff_C_mul, Int.natAbs_mul]

theorem w800896 {X b B : ℕ} (n : ℤ) (P : MvPolynomial σ ℤ) (hP : w759676.v721114 X b P) (hb : b
    ≤ B)
    (hn : n.natAbs * X ^ b ≤ X ^ B) : w759676.v721114 X B (MvPolynomial.C n * P) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hP.1.trans hb),
    (w346360 n P).trans ((Nat.mul_le_mul_left _ hP.2).trans hn)⟩

theorem w590418 {X B : ℕ} (hX : 1 ≤ X) : w759676.v721114 X B (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [w759676.w526300] using Nat.one_le_pow _ _ hX⟩

theorem v281080 {X B : ℕ} : w759676.v721114 X B (0 : MvPolynomial σ ℤ) :=
    ⟨by simp, by simp [w759676.w526300]⟩

end w991617

section State
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a)

def w546473 (i : Fin r) : ℚ[X] := (S.eqn i).map (MvPolynomial.aeval S.v812463).toRingHom

def order (i : Fin r) : ℕ := w134569 (w546473 S i) (w011551 S i)

def w465280 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  hasseDeriv (order S i - 1) (S.eqn i)

def w825082 (i : Fin r) : ℕ := (S.eqn i).natDegree - (order S i - 1)

def v838293 (i : Fin r) : ℕ := (S.eqn i).natDegree.choose (order S i - 1)

def w311263 (i : Fin r) : ℕ := ∏ j ∈ Finset.univ.erase i, v838293 S j

def w807964 : ℕ := ∏ j, v838293 S j

def w858437 (i : Fin r) : Polynomial (MvPolynomial (Fin s) ℤ) :=
  v746314 (w465280 S i) (w825082 S i) (v838293 S i) (w311263 S i)

variable (i : Fin r)

theorem w103912 : w546473 S i ≠ 0 :=
  ((S.w211844 i).1.map _).ne_zero

theorem w246882 : (w546473 S i).eval (w011551 S i) = 0 := by
  rw [w546473, eval_map]; exact (S.w211844 i).2.2

theorem w219170 : 1 ≤ order S i := w127968 (w103912 S i)
    (w246882 S i)

theorem w257180 : order S i ≤ (S.eqn i).natDegree :=
  (w025154 _ _).trans ((S.w211844 i).1.natDegree_map _).le

theorem w281721 : 1 ≤ w825082 S i := by
  have := w219170 S i; have := w257180 S i; unfold w825082; omega

theorem w151110 (k : ℕ) : (w465280 S i).coeff k =
    ((k + (order S i - 1)).choose (order S i - 1) : MvPolynomial (Fin s) ℤ) * (S.eqn i).coeff
        (k + (order S i - 1)) :=
  hasseDeriv_coeff _ _ k

theorem w105557 :
    (w465280 S i).coeff (w825082 S i) = (v838293 S i : MvPolynomial (Fin s) ℤ) := by
  have := w219170 S i; have := w257180 S i
  rw [w151110, w825082, show (S.eqn i).natDegree - (order S i - 1) +
    (order S i - 1) = (S.eqn i).natDegree by
      omega, (S.w211844 i).1.coeff_natDegree, mul_one, v838293]

theorem w027438 : (w465280 S i).natDegree ≤ w825082 S i :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    have := w219170 S i
    rw [w151110, coeff_eq_zero_of_natDegree_lt (by unfold w825082 at hk; omega),
        mul_zero]

theorem w456947 :
    (w465280 S i).eval₂ (MvPolynomial.aeval S.v812463).toRingHom (w011551 S i) = 0 := by
  rw [← eval_map, w465280, ← hasseDeriv_map]
  exact w288330 _ _ (w103912 S i) (w246882 S i)

theorem w620021 :
    (derivative (w465280 S i)).eval₂ (MvPolynomial.aeval S.v812463).toRingHom
        (w011551 S i) ≠ 0 := by
  rw [← eval_map, ← derivative_map, w465280, ← hasseDeriv_map]
  exact w986884 _ _ (w103912 S i) (w246882 S i)

theorem w238509 : 0 < v838293 S i := Nat.choose_pos (by have := w257180 S i; omega)

theorem w329167 : w807964 S = v838293 S i * w311263 S i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem w931341 : 0 < w311263 S i := Finset.prod_pos fun j _ => w238509 S j

end State

section Root
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a) (i : Fin r)

theorem w930863 : 0 < w807964 S := Finset.prod_pos fun j _ => w238509 S j

theorem w217585 :
    (w858437 S i).eval₂ (MvPolynomial.aeval S.v812463).toRingHom
        ((w807964 S : ℚ) * w011551 S i) = 0 ∧
    (derivative (w858437 S i)).eval₂ (MvPolynomial.aeval S.v812463).toRingHom
      ((w807964 S : ℚ) * w011551 S i) ≠ 0 := by
  have hc := w158157 (w465280 S i) (c' := w311263 S i) (w281721 S i)
    (w105557 S i) (w027438 S i)
  have hK : ((v838293 S i * w311263 S i : ℕ) : ℚ) = w807964 S := by
    rw [w329167 S i]
  have hN : ((v838293 S i ^ (w825082 S i - 1) * w311263 S i ^ w825082 S i : ℕ) :
      ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (w238509 S i).ne')
        (pow_ne_zero _ (w931341 S i).ne'))
  unfold w858437
  constructor
  · have h := congrArg (eval₂ (MvPolynomial.aeval S.v812463).toRingHom (w011551 S i)) hc
    simp only [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, w456947, mul_zero] at h
    exact h
  · intro h0
    have h := congrArg (fun p => eval₂ (MvPolynomial.aeval S.v812463).toRingHom (w011551 S i)
        (derivative p)) hc
    simp only [derivative_comp, derivative_C_mul] at h
    simp only [eval₂_mul, eval₂_comp, eval₂_C, eval₂_X] at h
    simp only [map_natCast, hK, h0, mul_zero] at h
    exact mul_ne_zero hN (w620021 S i) h.symm

end Root

section Bounds
variable {X b s r d : ℕ} {a : Fin d → ℚ} (S : w759676.v750023 X b s r a) (i : Fin r)

theorem w657603 {X b : ℕ} (hX : 1 ≤ X) :
    X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b ≤ X ^ ((b + 2) ^ 3) := by
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right hX (by nlinarith)

theorem w545085 (hX : 2 ≤ X) : v838293 S i ≤ X ^ b :=
  (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right two_pos (S.w211844 i).2.1.1).trans (Nat.pow_le_pow_left hX b))

theorem w314012 (hX : 2 ≤ X) (hr : r ≤ b) (t : Finset (Fin r)) : ∏ j ∈ t, v838293 S j ≤
    (X ^ b) ^ b :=
  (Finset.prod_le_pow_card t _ _ fun j _ => w545085 S j hX).trans
    (Nat.pow_le_pow_right (pow_pos (by omega) _)
        ((Finset.card_le_univ t).trans (by simpa using hr)))

theorem w251556 (hX : 2 ≤ X) (hr : r ≤ b) (k : ℕ) :
    w759676.v721114 X ((b + 2) ^ 3) ((w858437 S i).coeff k) := by
  have hX1 : 1 ≤ X := by omega
  have w795580 := (S.w211844 i).2.1.1
  have ho := w219170 S i
  have ho' := w257180 S i
  rw [w858437, v837753]
  split_ifs with h1 h2
  · exact w590418 hX1
  · have hk : k < w825082 S i := lt_of_le_of_ne h1 h2
    unfold w825082 at hk h1
    set e := v838293 S i ^ (w825082 S i - 1 - k) * w311263 S i ^ (w825082 S i - k)
    set M := (k + (order S i - 1)).choose (order S i - 1) * e
    have hcoeff : (w465280 S i).coeff k * ((e : ℕ) : MvPolynomial (Fin s) ℤ) =
        MvPolynomial.C (M : ℤ) * (S.eqn i).coeff (k + (order S i - 1)) := by
      rw [w151110]; simp only [M, map_natCast]; push_cast; ring
    rw [hcoeff]
    refine w800896 _ _ ((S.w211844 i).2.1.2 _)
        ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)) ?_
    rw [Int.natAbs_natCast]
    refine le_trans (Nat.mul_le_mul_right _ ?_) (w657603 hX1)
    have w755456 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    have w223204 : w825082 S i ≤ b := (Nat.sub_le _ _).trans w795580
    refine Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_)
    · exact (Nat.choose_le_two_pow _ _).trans
        ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left hX b))
    · exact (Nat.pow_le_pow_left (w545085 S i hX) _).trans (Nat.pow_le_pow_right w755456 (by omega))
    · exact (Nat.pow_le_pow_left (w314012 S hX hr _) _).trans
        (Nat.pow_le_pow_right (Nat.one_le_pow _ _ w755456) (by omega))
  · exact v281080

end Bounds

end w885250

open w885250 in
theorem w453932 : w885250 := by
  intro X b s r d a S hX hr
  have hX1 : 1 ≤ X := by omega
  have hB : b ≤ (b + 2) ^ 3 := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by norm_num) _)
  have hXB : X ^ b ≤ X ^ ((b + 2) ^ 3) := Nat.pow_le_pow_right hX1 hB
  have w755456 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
  have w573381 : ∀ i, (((S.scale * (w807964 S : ℤ) : ℤ) : ℚ) * ∑ l, (S.left (.inr i) l : ℚ) * a l) =
      (w807964 S : ℚ) * w011551 S i := fun i => by
    simp only [w011551]; push_cast; ring
  let S' : w759676.v750023 X ((b + 2) ^ 3) s r a :=
    { left := S.left
      right := S.right
      inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans hXB, fun i j =>
          (S.inv.2.2.2 i j).trans hXB⟩
      scale := S.scale * w807964 S
      w087159 := ⟨mul_ne_zero S.w087159.1 (Nat.cast_ne_zero.2 (w930863 S).ne'), by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        refine (Nat.mul_le_mul S.w087159.2 (w314012 S hX hr _)).trans
            (le_trans ?_ (w657603 hX1))
        calc X ^ b * (X ^ b) ^ b = X ^ b * ((X ^ b) ^ b * 1) * 1 := by ring
          _ ≤ X ^ b * ((X ^ b) ^ b * ((X ^ b) ^ b) ^ b) * X ^ b :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ w755456))))
              w755456⟩
      eqn := w858437 S
      w211844 := fun i => ⟨w622649 _ _ _ _,
        ⟨(w154584 _ _ _ _).trans
            ((Nat.sub_le _ _).trans ((S.w211844 i).2.1.1.trans hB)),
          w251556 S i hX hr⟩, by rw [w573381]; exact (w217585 S i).1⟩ }
  refine ⟨S', rfl, fun i => ?_⟩
  have := (w217585 S i).2
  rwa [← w573381] at this

end w403962.w820376.w552837
