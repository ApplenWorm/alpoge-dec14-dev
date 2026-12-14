module
public import P.M70657
public import P.M61785

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial w439130.w966260.w451509

private def w661807 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem w342055 {σ : Type} (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg]

private theorem w823625 {σ : Type} (u : ℤˣ) (P : MvPolynomial σ ℤ) :
    w661807 (u • P) = w661807 P := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, w342055]

private theorem w705428 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (B : ℕ)
    (h : ∀ i ∈ s, w661807 (f i) ≤ B) : w661807 (∏ i ∈ s, f i) ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w661807]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (w634529 σ _ _).trans (Nat.mul_le_mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem w557535 {τ : Type} (P : MvPolynomial τ ℤ) :
    w661807 (rename (Option.some : τ → Option τ) P) = w661807 P := by
  classical
  unfold w661807
  rw [support_rename_of_injective (Option.some_injective τ),
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective (Option.some_injective τ) hab]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ (Option.some_injective τ)]

private theorem w151104 {τ : Type} (P : MvPolynomial τ ℤ) :
    (optionEquivLeft ℤ τ).symm (Polynomial.C P) = rename Option.some P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem w657289 {τ : Type} (P : MvPolynomial (Option τ) ℤ) (k : ℕ) :
    w661807 ((optionEquivLeft ℤ τ P).coeff k) ≤ w661807 P := by
  classical
  unfold w661807
  simp_rw [optionEquivLeft_coeff_coeff]
  have hinj : Set.InjOn (fun d : τ →₀ ℕ => d.optionElim k)
      ((optionEquivLeft ℤ τ P).coeff k).support := fun a _ b _ hab => by
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some hab
  rw [← Finset.sum_image (f := fun a => (P.coeff a).natAbs) hinj]
  refine Finset.sum_le_sum_of_subset fun a ha => ?_
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
  rw [mem_support_iff, optionEquivLeft_coeff_coeff] at hd
  exact mem_support_iff.mpr hd

private theorem w121723 {τ : Type} (s : ℕ) (c : Prop) [Decidable c] (P : MvPolynomial τ ℤ)
    (hP : v992012 s P) :
    ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ).totalDegree ≤ s + 1 ∧
      w661807 ((if c then X none else 0) - rename Option.some P : MvPolynomial (Option τ) ℤ) ≤ 2 ^ (s + 1) := by
  have w313712 : w661807 (if c then X none else 0 : MvPolynomial (Option τ) ℤ) ≤ 1 := by
    split_ifs
    · exact (w143759 (Finsupp.single none 1) 1).le
    · simp [w661807]
  have w795580 : (if c then X none else 0 : MvPolynomial (Option τ) ℤ).totalDegree ≤ 1 := by
    split_ifs <;> simp
  refine ⟨(totalDegree_sub _ _).trans (max_le (w795580.trans (by omega)) ?_), ?_⟩
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (by omega))
  · rw [sub_eq_add_neg]
    refine (w498248 _ _).trans ?_
    change w661807 _ + w661807 _ ≤ _
    rw [w342055, w557535, pow_succ]
    have h2 : w661807 P ≤ 2 ^ s := hP.2
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega

private theorem w561071 {σ ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (MvPolynomial σ ℤ))
    (g B : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ g ∧ w661807 (A i j) ≤ B) :
    A.det.totalDegree ≤ Fintype.card ι * g ∧
      w661807 A.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    calc ∑ i, (A (σ i) i).totalDegree ≤ ∑ _i : ι, g := Finset.sum_le_sum fun i _ => (hA _ _).1
      _ = Fintype.card ι * g := by simp
  · refine (w353815 _ _).trans ?_
    calc ∑ σ : Equiv.Perm ι, w661807 (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => by
          rw [w823625]
          exact w705428 _ _ _ fun i _ => (hA _ _).2
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by simp [Fintype.card_perm]

private theorem w481262 (N s : ℕ) :
    N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ ((N + s + 1) ^ 2) := by
  have h1 : N.factorial ≤ 2 ^ (N * N) := by
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow N
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le N
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  calc N.factorial * (2 ^ (s + 1)) ^ N ≤ 2 ^ (N * N) * 2 ^ ((s + 1) * N) := by
        rw [← pow_mul]; exact Nat.mul_le_mul_right _ h1
    _ = 2 ^ (N * N + (s + 1) * N) := by rw [pow_add]
    _ ≤ 2 ^ ((N + s + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem w627986 : w373506 := by
  intro τ ι _ _ M s hM
  set N := Fintype.card ι
  let A : Matrix ι ι (MvPolynomial (Option τ) ℤ) := fun i j => (optionEquivLeft ℤ τ).symm (Matrix.charmatrix M i j)
  have hA : M.charpoly = optionEquivLeft ℤ τ A.det := by
    have h : ((optionEquivLeft ℤ τ : MvPolynomial (Option τ) ℤ →+* Polynomial (MvPolynomial τ ℤ))).mapMatrix A =
        Matrix.charmatrix M := by
      ext i j : 1
      exact (optionEquivLeft ℤ τ).apply_symm_apply (Matrix.charmatrix M i j)
    rw [Matrix.charpoly, ← h, ← RingHom.map_det]
    rfl
  have hentry : ∀ i j, (A i j).totalDegree ≤ s + 1 ∧ w661807 (A i j) ≤ 2 ^ (s + 1) := by
    intro i j
    have h : A i j = (if i = j then X none else 0) - rename Option.some (M i j) := by
      simp only [A, Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, w151104]
      split_ifs <;> simp
    rw [h]
    exact w121723 s (i = j) (M i j) (hM i j)
  obtain ⟨w795580, hnorm⟩ := w561071 A (s + 1) (2 ^ (s + 1)) hentry
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]
    exact (show N ≤ N + s + 1 by omega).trans (Nat.le_self_pow (by norm_num) _)
  · rw [hA]
    exact (totalDegree_coeff_optionEquivLeft_le ℤ τ _ _).trans (w795580.trans (by nlinarith))
  · rw [hA]
    exact (w657289 _ _).trans (hnorm.trans (w481262 N s))

end w439130.V.w618655.v074912
