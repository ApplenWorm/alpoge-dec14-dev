module
public import P.M44687
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial

def w314825 (d : ℕ) : ℕ := 4 * d.factorial ^ 3

section
variable {d : ℕ}

def w468228 (u : Fin 3) (i : Fin d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  ![X (some (i, false)), 1 - X (some (i, false)), X (some (i, true))] u

def w315336 (b : v719381 d) : MvPolynomial (Option (Fin d × Bool)) ℤ :=
  (∑ j ∈ Finset.range d.factorial, X none ^ (j * (b.w236555 : ℕ)) * w468228 b.coord ((b.perm ^ j) b.start)) +
    if b.shift then 1 else 0

theorem w584372 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (u : Fin 3) (i : Fin d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (w468228 u i) =
      w228258 u (x i) := by
  fin_cases u <;> simp [w468228, w228258]

theorem w082926 {K : Type} [Field K] (ζ : K) (x : Fin d → K) (b : v719381 d) :
    aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) (w315336 b) =
      b.v929462 ζ x := by
  cases h : b.shift <;> simp [w315336, v719381.v929462, h, w584372]

theorem w081137 (u : Fin 3) (i : Fin d) : (w468228 u i).totalDegree ≤ 1 := by
  fin_cases u
  · simp [w468228, totalDegree_X]
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · simp [w468228, totalDegree_X]

theorem w642456 (u : Fin 3) (i : Fin d) : w526300 (w468228 u i) ≤ 2 := by
  have hX : ∀ v : Option (Fin d × Bool), w526300 (X v : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := fun v => by
    rw [X, w289370]; rfl
  fin_cases u
  · simp [w468228, hX]
  · show w526300 (1 - X (some (i, false))) ≤ 2
    rw [sub_eq_add_neg]
    refine (w187810 _ _).trans ?_
    rw [w423254, w775602, hX]
  · simp [w468228, hX]

theorem w270971 (b : v719381 d) : (w315336 b).totalDegree ≤ d.factorial ^ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)) ?_)
  · have hj' : j < d.factorial := Finset.mem_range.1 hj
    have hk : (b.w236555 : ℕ) < d.factorial := b.w236555.2
    have hjk : j * (b.w236555 : ℕ) < d.factorial * d.factorial := Nat.mul_lt_mul'' hj' hk
    refine (totalDegree_mul _ _).trans ?_
    have h1 := w081137 b.coord ((b.perm ^ j) b.start)
    have h2 : (X none ^ (j * (b.w236555 : ℕ)) : MvPolynomial (Option (Fin d × Bool)) ℤ).totalDegree ≤ j * (b.w236555 : ℕ) :=
      (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    rw [sq]
    omega
  · split_ifs <;> simp

theorem w901260 (b : v719381 d) : w526300 (w315336 b) ≤ 3 * d.factorial := by
  have hX : w526300 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) = 1 := by rw [X, w289370]; rfl
  have w220495 : ∀ j, w526300 (X none ^ (j * (b.w236555 : ℕ)) * w468228 b.coord ((b.perm ^ j) b.start)) ≤ 2 := fun j =>
    (w748342 _ _).trans (by
      have := (w473754 (X none : MvPolynomial (Option (Fin d × Bool)) ℤ) (j * (b.w236555 : ℕ)))
      rw [hX, one_pow] at this
      nlinarith [w642456 b.coord ((b.perm ^ j) b.start)])
  have hsum : w526300 (∑ j ∈ Finset.range d.factorial,
      X none ^ (j * (b.w236555 : ℕ)) * w468228 b.coord ((b.perm ^ j) b.start)) ≤ 2 * d.factorial :=
    (w856059 _ _).trans ((Finset.sum_le_sum fun j _ => w220495 j).trans (by simp [mul_comm]))
  have hc : w526300 (if b.shift then (1 : MvPolynomial (Option (Fin d × Bool)) ℤ) else 0) ≤ 1 := by
    split_ifs <;> simp [w775602, w802252]
  have hpos := d.factorial_pos
  refine (w187810 _ _).trans ?_
  omega

theorem w018755 (n : ℕ) : 3 * n ≤ 2 ^ (2 * n) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : (n + 1) * (n + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [pow_mul', sq]
  nlinarith [h2, Nat.le_mul_self n]

theorem w172417 (b : v719381 d) : v721114 2 (w314825 d) (w315336 b) := by
  have hpos := d.factorial_pos
  have w570746 : d.factorial ^ 2 ≤ 4 * d.factorial ^ 3 := by
    rw [pow_succ]; nlinarith [Nat.zero_le (d.factorial ^ 2)]
  refine ⟨(w270971 b).trans w570746, (w901260 b).trans
    ((w018755 _).trans (Nat.pow_le_pow_right (by norm_num) ?_))⟩
  unfold w314825
  nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem w236076 (b : v719381 d) : v721114 2 (w314825 d) (w315336 b ^ d.factorial) := by
  have hpos := d.factorial_pos
  refine ⟨(totalDegree_pow _ _).trans ?_, (w473754 _ _).trans ?_⟩
  · have h := Nat.mul_le_mul_left d.factorial (w270971 b)
    unfold w314825
    nlinarith [Nat.zero_le (d.factorial ^ 3)]
  · refine (Nat.pow_le_pow_left ((w901260 b).trans (w018755 _)) _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    unfold w314825
    nlinarith [Nat.pow_le_pow_left hpos 2, Nat.pow_le_pow_left hpos 3]

theorem v721114.w929189 {σ : Type} {P : MvPolynomial σ ℤ} {m n : ℕ} (h : v721114 2 m P) (hmn : m ≤ n) :
    v721114 2 n P :=
  ⟨h.1.trans hmn, h.2.trans (Nat.pow_le_pow_right (by norm_num) hmn)⟩

end

theorem w657649 : w949550 w017585 :=
  ⟨w314825, fun _ _ hG d b => ⟨w315336 b, w315336 b ^ d.factorial, (w172417 b).w929189 (hG d),
    (w236076 b).w929189 (hG d), fun K _ ζ x =>
      ⟨w082926 ζ x b, by rw [map_pow, w082926]; rfl⟩⟩⟩

end w439130.w966260.w930355
