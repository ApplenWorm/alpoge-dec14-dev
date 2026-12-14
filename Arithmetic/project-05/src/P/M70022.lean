module
public import P.M83014

public section

namespace w387988

open MvPolynomial

private noncomputable def w536147 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (w643196 A B i 0)

private noncomputable def w052627 (A B : ℤ) (i : ℕ) : MvPolynomial (Fin 2) ℚ :=
  map (Int.castRingHom ℚ) (w643196 A B i 1)

private noncomputable def w042566 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    MvPolynomial (Fin 2) ℚ :=
  ∏ i : Fin j, w536147 A B i ^ (a i : ℕ) * w052627 A B i ^ (3 - (a i : ℕ))

private lemma w985381 (A B : ℤ) : w536147 A B 0 = X 0 := by
  simp [w536147, w643196]

private lemma w038286 (A B : ℤ) : w052627 A B 0 = X 1 := by
  simp [w052627, w643196]

private lemma w438837 (A B : ℤ) (i : ℕ) :
    w536147 A B (i + 1) =
      ((1 : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 4 * w052627 A B i ^ 0) +
      ((-2 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 2 * w052627 A B i ^ 2) +
      ((-8 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 1 * w052627 A B i ^ 3) +
      ((A ^ 2 : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 0 * w052627 A B i ^ 4) := by
  simp only [w536147, w052627, w643196, w026787]
  simp
  ring

private lemma w107392 (A B : ℤ) (i : ℕ) :
    w052627 A B (i + 1) =
      ((4 : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 3 * w052627 A B i ^ 1) +
      ((4 * A : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 1 * w052627 A B i ^ 3) +
      ((4 * B : ℤ) : MvPolynomial (Fin 2) ℚ) * (w536147 A B i ^ 0 * w052627 A B i ^ 4) := by
  simp only [w536147, w052627, w643196, w026787]
  simp
  ring

private lemma w446957 (n : ℤ) :
    (n : MvPolynomial (Fin 2) ℚ).IsHomogeneous 0 := by
  simpa using isHomogeneous_C (Fin 2) (n : ℚ)

private lemma w197891 {u v : MvPolynomial (Fin 2) ℚ} {d : ℕ} (hu : u.IsHomogeneous d)
    (w573381 : v.IsHomogeneous d) (c : ℤ) {k l : ℕ} (w794563 : k + l = 4) :
    ((c : MvPolynomial (Fin 2) ℚ) * (u ^ k * v ^ l)).IsHomogeneous (4 * d) := by
  have h := (w446957 c).mul ((hu.pow k).mul (w573381.pow l))
  convert h using 1
  rw [← w794563]
  ring

private lemma w357047 (A B : ℤ) (i : ℕ) :
    (w536147 A B i).IsHomogeneous (4 ^ i) ∧ (w052627 A B i).IsHomogeneous (4 ^ i) := by
  induction i with
  | zero =>
    rw [w985381, w038286, pow_zero]
    exact ⟨isHomogeneous_X ℚ 0, isHomogeneous_X ℚ 1⟩
  | succ i ih =>
    obtain ⟨hu, w573381⟩ := ih
    rw [w438837, w107392, pow_succ' (4 : ℕ) i]
    refine ⟨?_, ?_⟩
    · exact (((w197891 hu w573381 _ (k := 4) (l := 0) rfl).add
        (w197891 hu w573381 _ (k := 2) (l := 2) rfl)).add
        (w197891 hu w573381 _ (k := 1) (l := 3) rfl)).add
        (w197891 hu w573381 _ (k := 0) (l := 4) rfl)
    · exact ((w197891 hu w573381 _ (k := 3) (l := 1) rfl).add
        (w197891 hu w573381 _ (k := 1) (l := 3) rfl)).add
        (w197891 hu w573381 _ (k := 0) (l := 4) rfl)

private lemma w589051 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m : ℕ) :
    IsRelPrime (x ^ m) y := by
  induction m with
  | zero => simpa using isRelPrime_one_left
  | succ m ih => rw [pow_succ]; exact ih.mul_left h

private lemma w074925 {x y : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime x y) (m n : ℕ) :
    IsRelPrime (x ^ m) (y ^ n) :=
  w589051 (w589051 h.symm n).symm m

private lemma w486000 {A B : ℤ} (hΔ : w160820 A B ≠ 0) :
    IsUnit ((4 * w160820 A B : ℤ) : MvPolynomial (Fin 2) ℚ) := by
  rw [← map_intCast (C : ℚ →+* MvPolynomial (Fin 2) ℚ)]
  refine (isUnit_iff_ne_zero.mpr ?_).map C
  exact_mod_cast mul_ne_zero four_ne_zero hΔ

private lemma w204999 {A B : ℤ} (hΔ : w160820 A B ≠ 0) (i : ℕ) :
    IsRelPrime (w536147 A B i) (w052627 A B i) := by
  induction i with
  | zero =>
    rw [w985381, w038286]
    exact (X_prime (i := (0 : Fin 2))).irreducible.isRelPrime_iff_not_dvd.mpr
      (by rw [X_dvd_X]; decide)
  | succ i ih =>
    intro d hU hV
    set u := w536147 A B i
    set v := w052627 A B i
    have w121118 : ((4 * w160820 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * v ^ 7 =
        (12 * u ^ 2 * v + 16 * (A : MvPolynomial (Fin 2) ℚ) * v ^ 3) * w536147 A B (i + 1) -
        (3 * u ^ 3 - 5 * (A : MvPolynomial (Fin 2) ℚ) * u * v ^ 2 -
          27 * (B : MvPolynomial (Fin 2) ℚ) * v ^ 3) * w052627 A B (i + 1) := by
      rw [w438837, w107392, w160820]
      push_cast
      ring
    have w978091 : ((4 * w160820 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 7 =
        (4 * ((w160820 A B : ℤ) : MvPolynomial (Fin 2) ℚ) * u ^ 3 -
          4 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 2 * v +
          4 * (A : MvPolynomial (Fin 2) ℚ) * (3 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            22 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 +
          12 * (B : MvPolynomial (Fin 2) ℚ) * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * w536147 A B (i + 1) +
        ((A : MvPolynomial (Fin 2) ℚ) ^ 2 * (B : MvPolynomial (Fin 2) ℚ) * u ^ 3 +
          (A : MvPolynomial (Fin 2) ℚ) * (5 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            32 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u ^ 2 * v +
          2 * (B : MvPolynomial (Fin 2) ℚ) * (13 * (A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            96 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * u * v ^ 2 -
          3 * (A : MvPolynomial (Fin 2) ℚ) ^ 2 * ((A : MvPolynomial (Fin 2) ℚ) ^ 3 +
            8 * (B : MvPolynomial (Fin 2) ℚ) ^ 2) * v ^ 3) * w052627 A B (i + 1) := by
      rw [w438837, w107392, w160820]
      push_cast
      ring
    have w672845 : d ∣ v ^ 7 := (w486000 hΔ).dvd_mul_left.mp
      (w121118 ▸ dvd_sub (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    have hdu : d ∣ u ^ 7 := (w486000 hΔ).dvd_mul_left.mp
      (w978091 ▸ dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _))
    exact w074925 ih 7 7 hdu w672845

private lemma w184905 {A B : ℤ} (hΔ : w160820 A B ≠ 0) (i : ℕ) :
    w052627 A B i ≠ 0 := by
  intro h0
  have hunit : IsUnit (w536147 A B i) :=
    w204999 hΔ i dvd_rfl (h0 ▸ dvd_zero _)
  have hle := totalDegree_le_of_dvd_of_isDomain hunit.dvd one_ne_zero
  rw [totalDegree_one, (w357047 A B i).1.totalDegree hunit.ne_zero] at hle
  have hpos : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  omega

private lemma w003902 {u v a : MvPolynomial (Fin 2) ℚ} {d m k : ℕ} (huv : IsRelPrime u v)
    (w573381 : v.IsHomogeneous d) (w961853 : v ≠ 0) (ha : a.IsHomogeneous m) (hm : m < d)
    (hdvd : v ∣ a * u ^ k) : a = 0 := by
  have hrel : IsRelPrime v (u ^ k) := by simpa using w074925 huv.symm 1 k
  have h1 : v ∣ a := hrel.dvd_of_dvd_mul_right hdvd
  by_contra ha0
  have hle := totalDegree_le_of_dvd_of_isDomain h1 ha0
  rw [w573381.totalDegree w961853, ha.totalDegree ha0] at hle
  omega

private lemma w464950 {u v : MvPolynomial (Fin 2) ℚ} {d m : ℕ}
    (huv : IsRelPrime u v) (w573381 : v.IsHomogeneous d) (w961853 : v ≠ 0) (hm : m < d)
    {a : Fin 4 → MvPolynomial (Fin 2) ℚ} (ha : ∀ e, (a e).IsHomogeneous m)
    (h : ∑ e : Fin 4, a e * (u ^ (e : ℕ) * v ^ (3 - (e : ℕ))) = 0) : ∀ e, a e = 0 := by
  have h' : a 0 * v ^ 3 + a 1 * (u * v ^ 2) + a 2 * (u ^ 2 * v) + a 3 * u ^ 3 = 0 := by
    simp [Fin.sum_univ_four] at h
    linear_combination h
  have h3 : a 3 = 0 := w003902 (k := 3) huv w573381 w961853 (ha 3) hm
    ⟨-(a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2), by linear_combination h'⟩
  have g2 : a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2 = 0 := by
    have : v * (a 0 * v ^ 2 + a 1 * (u * v) + a 2 * u ^ 2) = 0 := by
      linear_combination h' - u ^ 3 * h3
    exact (mul_eq_zero.mp this).resolve_left w961853
  have h2 : a 2 = 0 := w003902 (k := 2) huv w573381 w961853 (ha 2) hm
    ⟨-(a 0 * v + a 1 * u), by linear_combination g2⟩
  have g1 : a 0 * v + a 1 * u = 0 := by
    have : v * (a 0 * v + a 1 * u) = 0 := by linear_combination g2 - u ^ 2 * h2
    exact (mul_eq_zero.mp this).resolve_left w961853
  have h1 : a 1 = 0 := w003902 (k := 1) huv w573381 w961853 (ha 1) hm
    ⟨-a 0, by linear_combination g1⟩
  have h0 : a 0 = 0 := by
    have : v * a 0 = 0 := by linear_combination g1 - u * h1
    exact (mul_eq_zero.mp this).resolve_left w961853
  intro e
  fin_cases e
  exacts [h0, h1, h2, h3]

private lemma w830220 (A B : ℤ) (j : ℕ) (a : Fin (j + 1) → Fin 4) :
    w042566 A B (j + 1) a = w042566 A B j (Fin.init a) *
      (w536147 A B j ^ (a (Fin.last j) : ℕ) * w052627 A B j ^ (3 - (a (Fin.last j) : ℕ))) := by
  rw [w042566, Fin.prod_univ_castSucc]
  simp [w042566, Fin.init]

private lemma w999935 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    (w042566 A B j a).IsHomogeneous (4 ^ j - 1) := by
  induction j with
  | zero => simpa [w042566] using isHomogeneous_one (σ := Fin 2) (R := ℚ)
  | succ j ih =>
    rw [w830220]
    obtain ⟨hu, w573381⟩ := w357047 A B j
    have h := (ih (Fin.init a)).mul ((hu.pow (a (Fin.last j) : ℕ)).mul
      (w573381.pow (3 - (a (Fin.last j) : ℕ))))
    convert h using 1
    have he : (a (Fin.last j) : ℕ) < 4 := (a (Fin.last j)).isLt
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    rw [← mul_add, Nat.add_sub_cancel' (by omega), pow_succ]
    omega

private lemma w657472 {A B : ℤ} (hΔ : w160820 A B ≠ 0) (j : ℕ) :
    LinearIndependent ℚ (w042566 A B j) := by
  induction j with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    rw [Fintype.sum_unique, w042566, Fin.prod_univ_zero, smul_eq_zero] at hg
    convert hg.resolve_right one_ne_zero using 2
  | succ j ih =>
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    have hsum : ∑ e : Fin 4, (∑ b : Fin j → Fin 4, g (Fin.snoc b e) • w042566 A B j b) *
        (w536147 A B j ^ (e : ℕ) * w052627 A B j ^ (3 - (e : ℕ))) = 0 := by
      rw [← hg, ← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Fin.snocEquiv, w830220, Fin.init_snoc, Fin.snoc_last]
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have w579418 := w464950 (w204999 hΔ j) (w357047 A B j).2
      (w184905 hΔ j) (m := 4 ^ j - 1) (by omega)
      (fun e => IsHomogeneous.sum _ _ _ fun b _ => by
        rw [smul_eq_C_mul]
        exact (w999935 A B j b).C_mul _) hsum
    intro a
    rw [← Fin.snoc_init_self a]
    exact ih (fun b => g (Fin.snoc b (a (Fin.last j)))) (w579418 _) (Fin.init a)

private lemma w386531 (A B : ℤ) (j : ℕ) (a : Fin j → Fin 4) :
    map (Int.castRingHom ℚ) (w014271 A B j a) = w042566 A B j a := by
  simp [w014271, w042566, w536147, w052627, map_prod]

theorem w765405 : w654151 := by
  intro A B hΔ j
  have h : (fun a : Fin j → Fin 4 => map (Int.castRingHom ℚ) (w014271 A B j a)) =
      w042566 A B j := funext (w386531 A B j)
  rw [h]
  exact w657472 hΔ j

end w387988
