import P.M51030

noncomputable section

open MvPolynomial Matrix

namespace w439130.w705092.w151119.w438592.v647082.w744783

open w424712

private structure w069340 {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  w597376 : ∀ x y, ν (x * y) ≤ ν x * ν y

private def w327652 {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section w597018

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem w029956 (hν : w069340 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem w952114 (hν : w069340 ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.w597376 s f

private theorem w835340 (hν : w069340 ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    w327652 ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold w327652
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem w854063 (hν : w069340 ν) (s : σ →₀ ℕ) (c : R) :
    w327652 ν (monomial s c) = ν c := by
  classical
  rw [w835340 hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem w087639 (hν : w069340 ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ w327652 ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem w855921 :
    w327652 ν (0 : MvPolynomial σ R) = 0 := by
  simp [w327652]

private theorem w221421 [DecidableEq σ] (hν : w069340 ν)
    (p q : MvPolynomial σ R) :
    w327652 ν (p + q) ≤ w327652 ν p + w327652 ν q := by
  rw [w835340 hν support_add,
    w835340 hν (Finset.subset_union_left (s₂ := q.support)),
    w835340 hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem w672727 [DecidableEq σ] (hν : w069340 ν) :
    w069340 (w327652 (σ := σ) ν) where
  map_zero := w855921
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      w854063 hν, hν.map_one]
  map_neg p := by
    simp only [w327652, support_neg, coeff_neg, hν.map_neg]
  map_add_le := w221421 hν
  w597376 p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (w327652 ν) (w855921).le
        (w221421 hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, w327652 ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          w327652 ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [w854063 hν]
          exact hν.w597376 _ _
      _ = w327652 ν p * w327652 ν q := by
        rw [w327652, w327652, Finset.sum_mul_sum]

private theorem w650523 : w069340 Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  w597376 x y := (Int.natAbs_mul x y).le

private theorem w879411 {n : Type*} [Fintype n] [DecidableEq n] (hν : w069340 ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (w029956 hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ w354584 : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (w952114 hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end w597018

private theorem w753404 :
    w069340 (w327652 (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  w672727 w650523

private theorem w978048 :
    w069340 (w327652 (σ := Fin 3) (w327652 (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  w672727 w753404

private theorem w821617 (δ : ℕ) (i : Fin 3) :
    w327652 (w327652 Int.natAbs) (pderiv i (w688034 δ)) ≤ (w560193 δ).card * δ := by
  rw [w688034, map_sum]
  refine (w029956 w978048 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, w854063 w753404, one_mul]
  refine (w753404.w597376 _ _).trans ?_
  have h1 : w327652 Int.natAbs (X μ) = 1 := by
    rw [X, w854063 w650523]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, w854063 w650523, Int.natAbs_natCast]
  exact h3

private theorem w980715 (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    w327652 (w327652 Int.natAbs) (w637940 n α F j) ≤ (w560193 n).card * w327652 (w327652 Int.natAbs) F := by
  unfold w637940
  refine (w029956 w978048 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [w854063 w753404]
    exact w087639 w753404 F μ
  · rw [w978048.map_zero]
    exact Nat.zero_le _

private def w633093 (δ : ℕ) : ℕ :=
  (w560193 δ).card * δ +
    6 * ((w560193 (δ - 1)).card * ((w560193 δ).card * δ)) ^ 3

private theorem w364277 (δ : ℕ) (r : w530066 δ) :
    w327652 (w327652 Int.natAbs) (w678364 δ (w688034 δ) r) ≤ w633093 δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [w678364]
    refine (w978048.w597376 _ _).trans ?_
    rw [w854063 w753404, w753404.map_one,
      one_mul]
    exact (w821617 δ i).trans (Nat.le_add_right _ _)
  · simp only [w678364]
    refine (w879411 w978048 _
      (E := (w560193 (δ - 1)).card * ((w560193 δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (w980715 _ _ _ _).trans
        (Nat.mul_le_mul_left _ (w821617 δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem w305894 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (w376779 δ).support, ((w376779 δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have w557112 : w327652 Int.natAbs (w376779 δ) ≤
      (Fintype.card (w819874 δ)).factorial * w633093 δ ^ Fintype.card (w819874 δ) := by
    refine w879411 w753404 _ fun c γ => ?_
    exact (w087639 w753404 _ γ.1).trans
      (w364277 δ _)
  refine w557112.trans ?_
  have hN : Fintype.card (w819874 δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, w570022, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have w462571 : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (w560193 n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [w570022]
    exact Nat.choose_le_two_pow _ _
  have hA : (w560193 δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (w560193 δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (w560193 (δ - 1)).card * ((w560193 δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (w462571 _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : w633093 δ ≤ 2 ^ (9 * δ + 12) := by
    unfold w633093
    have h3 : ((w560193 (δ - 1)).card * ((w560193 δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := w462571 _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have w376869 : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (w462571 _ _ (by omega))
  have w880662 : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have w986768 : N * w633093 δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have w354342 : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * w633093 δ ^ N ≤ N ^ N * w633093 δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * w633093 δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left w986768 N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := w462571 _ _ ((Nat.mul_le_mul_left _ w880662).trans w354342)

end w439130.w705092.w151119.w438592.v647082.w744783
