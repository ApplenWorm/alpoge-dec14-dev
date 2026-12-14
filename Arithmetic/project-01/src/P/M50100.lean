module
public import P.M61271

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial Matrix Fintype Finset

theorem w890529 {k σ n : Type} [Field k] [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ k)) (d : ℕ) (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
  have hp : (∏ i, M (p i) i).totalDegree ≤ Fintype.card n * d := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => h _ _
      _ = Fintype.card n * d := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hs | hs <;> rw [hs]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

theorem w240644 {R n : Type} [CommRing R] [IsDomain R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) (b c : n → R) (d : R) (hM : M.det ≠ 0)
    (h : (fromBlocks M (of fun i (_ : Unit) => b i) (of fun (_ : Unit) j => c j)
      (of fun _ _ => d)).det = 0) :
    M.det * d = (c ᵥ* adjugate M) ⬝ᵥ b := by
  have w728137 : fromBlocks M (of fun i (_ : Unit) => b i) (of fun (_ : Unit) j => c j) (of fun _ _ => d) *
      fromBlocks (adjugate M) (-(adjugate M * of fun i (_ : Unit) => b i)) 0 (of fun _ _ => M.det) =
      fromBlocks (M.det • 1) 0 ((of fun (_ : Unit) j => c j) * adjugate M)
        (of fun _ _ => M.det * d - (c ᵥ* adjugate M) ⬝ᵥ b) := by
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_adjugate, Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate]
      ext i u
      simp [mul_apply, mul_comm]
    · rw [Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_neg, ← Matrix.mul_assoc]
      ext u v
      simp only [Matrix.add_apply, Matrix.neg_apply, of_apply, mul_apply, Finset.univ_unique,
        Finset.sum_singleton, dotProduct, vecMul]
      ring
  have w557112 := congrArg det w728137
  rw [det_mul, h, zero_mul, det_fromBlocks_zero₁₂, det_smul, det_one, mul_one,
    det_unique (of fun (_ : Unit) (_ : Unit) => M.det * d - (c ᵥ* adjugate M) ⬝ᵥ b), of_apply] at w557112
  exact sub_eq_zero.1 ((mul_eq_zero.1 w557112.symm).resolve_left (pow_ne_zero _ hM))

theorem w455396 : w428604 := by
  intro k σ μ ι _ _ _ _ g A hι hA
  classical
  let P : ℕ → Prop := fun n =>
    ∃ T : Finset ι, T.card = n ∧ ∃ ρ : T → μ, (A.submatrix ρ Subtype.val).det ≠ 0
  have hP : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (ρ : ν → μ) (κ : ν → ι), Function.Injective κ →
      (A.submatrix ρ κ).det ≠ 0 → P (card ν) := by
    intro ν _ _ ρ κ hκ w713276
    let E : ν ≃ (univ.map ⟨κ, hκ⟩ : Finset ι) := Equiv.ofBijective
      (fun v => ⟨κ v, mem_map_of_mem _ (mem_univ v)⟩)
      ⟨fun x y hxy => hκ (congrArg Subtype.val hxy), fun ⟨t, ht⟩ => by
        obtain ⟨v, -, rfl⟩ := mem_map.1 ht
        exact ⟨v, rfl⟩⟩
    refine ⟨univ.map ⟨κ, hκ⟩, by simp, ρ ∘ E.symm, ?_⟩
    rw [← det_submatrix_equiv_self E]
    convert w713276 using 2
    refine Matrix.ext fun i j => ?_
    simp only [submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  have hP0 : P 0 := ⟨∅, rfl, fun i => absurd i.2 (Finset.notMem_empty _), by simp⟩
  have w704251 : ∀ n, P n → n ≤ card ι := fun n ⟨T, hT, _⟩ => hT ▸ T.card_le_univ
  obtain ⟨T, hT, ρ, w557112⟩ : P (Nat.findGreatest P (card ι)) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ n, P n → n ≤ T.card := fun n hn => hT ▸ Nat.le_findGreatest (w704251 n hn) hn
  have w137398 : Fintype.card T ≤ g := by rw [Fintype.card_coe]; exact T.card_le_univ.trans hι
  set M : Matrix T T (MvPolynomial σ k) := A.submatrix ρ Subtype.val
  have w795580 : ∀ N : Matrix T T (MvPolynomial σ k), (∀ i j, (N i j).totalDegree ≤ g) →
      N.det.totalDegree ≤ g ^ 2 := fun N hN =>
    (w890529 N g hN).trans (by rw [sq]; exact Nat.mul_le_mul_right g w137398)
  let B : Matrix T ι (MvPolynomial σ k) := A.submatrix ρ id
  let S : Matrix T μ (MvPolynomial σ k) := of fun i m => if ρ i = m then 1 else 0
  have hSA : S * A = B := by
    ext i j
    simp [S, B, mul_apply]
  have w908846 : ∀ m j, M.det * A m j = ∑ t : T, ((fun l : T => A m l) ᵥ* adjugate M) t * A (ρ t) j := by
    intro m j
    by_cases hj : j ∈ T
    · have hc : ∀ t : T, A (ρ t) j = M t ⟨j, hj⟩ := fun t => rfl
      simp_rw [hc]
      change _ = ((fun l : T => A m l) ᵥ* adjugate M ᵥ* M) ⟨j, hj⟩
      rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
      rfl
    · have w579418 : (fromBlocks M (of fun t (_ : Unit) => A (ρ t) j) (of fun (_ : Unit) (l : T) => A m l)
          (of fun _ _ => A m j)).det = 0 := by
        by_contra w713276
        have hinj : Function.Injective (Sum.elim (Subtype.val : T → ι) fun _ : Unit => j) :=
          Subtype.val_injective.sumElim (fun _ _ _ => rfl) fun t _ h => hj (h ▸ t.2)
        have hsub : fromBlocks M (of fun t (_ : Unit) => A (ρ t) j) (of fun (_ : Unit) (l : T) => A m l)
            (of fun _ _ => A m j) = A.submatrix (Sum.elim ρ fun _ => m) (Sum.elim Subtype.val fun _ => j) := by
          ext (a | a) (b | b) <;> rfl
        have := hmax _ (hP _ _ hinj (hsub ▸ w713276))
        simp [Fintype.card_coe] at this
      rw [w240644 M _ _ _ w557112 w579418, dotProduct]
  refine ⟨T, M.det, adjugate M * S, w557112, w795580 M fun i j => hA _ _, ?_, ?_, ?_, ?_⟩
  ·
    intro i m
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (S t m).totalDegree = 0 := by
      simp only [S, of_apply]; split_ifs <;> simp
    rw [h1, add_zero]
    show (adjugate M i t).totalDegree ≤ g ^ 2
    rw [adjugate_apply]
    refine w795580 _ fun i' j' => ?_
    rw [updateRow_apply]
    split_ifs
    · rcases eq_or_ne j' i with rfl | w713276
      · simp
      · simp [w713276]
    · exact hA _ _
  ·
    intro i j
    have hc : (adjugate M * S * A) i j = cramer M (fun t => B t j) i := by
      rw [Matrix.mul_assoc, hSA, cramer_eq_adjugate_mulVec]; rfl
    rw [hc, cramer_apply]
    refine w795580 _ fun i' j' => ?_
    rw [updateCol_apply]
    split_ifs
    · exact hA _ _
    · exact hA _ _
  · intro i j
    rw [Matrix.mul_assoc, hSA]
    have : (adjugate M * B) i j = (adjugate M * M) i j := rfl
    rw [this, adjugate_mul, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · intro x hx
    rw [Matrix.mul_assoc, hSA] at hx
    have w434634 : B *ᵥ x = 0 := by
      have h2 : M *ᵥ ((adjugate M * B) *ᵥ x) = M.det • (B *ᵥ x) := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul, smul_mulVec]
      rw [hx, mulVec_zero] at h2
      exact (smul_eq_zero.1 h2.symm).resolve_left w557112
    funext m
    have hBt : ∀ t : T, (A *ᵥ x) (ρ t) = 0 := fun t => congrFun w434634 t
    have key : M.det * (A *ᵥ x) m = 0 := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc, w908846]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      have := hBt t
      simp only [mulVec, dotProduct] at this
      rw [this, mul_zero]
    exact (mul_eq_zero.1 key).resolve_left w557112

end w439130.w364882
