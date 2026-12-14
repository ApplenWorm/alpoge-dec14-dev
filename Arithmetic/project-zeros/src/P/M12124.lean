module
public import P.M51897
public import P.M96835

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100.w567863
open w357961 w357961.w904492 w357961.w080701 w903466 w920300.w209100

section Poly
variable {K : Type} [Field K]

private def w894136 (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem w976052 {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem w977336 (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem w090501 (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem w252877 {F G w048086 : K[X]} {N : ℕ} (hinv : X ^ N ∣ w048086 * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * w048086 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * w048086) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * w048086 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * w048086) ^ i =
      X ^ r * G ^ i * w048086 ^ i * ((w048086 * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def w841217 (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem w771835 (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((w841217 e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [w841217, finProdFinEquiv]
  ring

private theorem v901594 (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * w894136 (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := w841217 e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (w894136 (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with w763155
  have w631905 : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := w771835 e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact w976052 (dvd_mul_right _ _) _ _ _ hik'
  have w557112 : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ w631905, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := w771835 e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, w977336]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : w894136 (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [w763155]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ w557112, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w256678 {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ w264436 A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold w264436
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := v747052.Sub.v205885.mp (v747052.Sub.v186788.mp h hy)
    convert this using 1
    funext u
    erw [w830422]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine v747052.Sub.v186788.mpr fun y hy => v747052.Sub.v205885.mpr ?_
    convert h y hy using 1
    funext u
    erw [w830422]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem w303009 {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ w022620 (v r) R) :
    (v747052.Sub.v361912 A).map (w894136 w e R (2 * (e * R))) ≤ w022620 u (e * R) := by
  unfold w022620
  rw [w256678]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := v747052.Sub.v089462.mp hx p.2
    have h2 := (w256678 _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => v089970 M.W (w894136 w e R (2 * (e * R))) x k) =
      ∑ p, w894136 w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [w830422, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : w894136 w e R (2 * (e * R)) k p = 0 := w976052 hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact v747052.Sub.v186788.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section w090445
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w972868 : w004295 ((0 : K) : OnePoint K) = 1 := by
  simp [w004295, Matrix.one_fin_two]

private theorem w593872 (n : ℕ) : w741098 (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [w741098, w881701, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem w672041 (n : ℕ) : w165934 (1 : K[X]) n n = 1 := by
  ext i j
  simp [w165934, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem w999519 (a : w889322 M) (n : ℕ) : a n ≤ a.w002886 n := by
  unfold w889322.w002886
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [w672041]

private def w066885 (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem w319333 (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (w066885 w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, w066885]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (w976052 hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end w090445

section w865957
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w475307 {F G w048086 : K[X]} {N : ℕ} (hinv : X ^ N ∣ w048086 * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * w048086 ^ (n - 1)).natDegree + (w555703 F G * (n - 1) + 1)) *
      (w165934 (X ^ r * w048086 ^ (n - 1)) (w555703 F G * (n - 1) + 1)
        ((X ^ r * w048086 ^ (n - 1)).natDegree + (w555703 F G * (n - 1) + 1)) * w244730 F G (w555703 F G) n)) k i =
      (X ^ r * (G * w048086) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * w048086 ^ (n - 1) with hu
  set d := w555703 F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ w555703 F G := le_max_right _ _
    have hF : F.natDegree ≤ w555703 F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * w555703 F G + (n - 1 - i) * w555703 F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = w555703 F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * w048086) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (w252877 (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← w090501 u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end w865957

section w654561
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w523600 (𝔟 : w657597 M) {F G w048086 : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * w048086)
    (hinv : X ^ (2 * (e * R)) ∣ w048086 * F - 1) (r : Fin e) :
    (𝔟.w324956 (w004295 ((0 : K) : OnePoint K)) (2 * R)).map (w066885 (G * w048086) e R r) ≤
      (w374343 F G (w555703 F G) 𝔟).w324956 (w004295 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [w657597.w324956, w972868, w593872, v747052.Sub.w814341]
  rw [w322504.v818941]
  refine iSup_le fun n => ?_
  rw [v747052.Sub.v708928]
  set u := X ^ (r : ℕ) * w048086 ^ (n - 1) with hu
  set d := w555703 F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (w244730 F G (w555703 F G) n)).map (w165934 u d (u.natDegree + d)) ≤
      (w374343 F G (w555703 F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (w999519 (w939071 F G (w555703 F G) 𝔟.b) _)
    unfold w939071
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (v747052.Sub.v146988 _ h1)
  rw [v747052.Sub.v708928, v747052.Sub.v708928]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => v747052.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [w319333 _ hw]
  exact (w475307 (G := G) hinv (r : ℕ) n k i).symm

end w654561

section Main
variable {K : Type} [Field K] {M : w322504.{0} K}

private theorem w109841 (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (v747052.Sub.v361912 A).map (w894136 w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (w066885 w e R r) := by
  refine v747052.Sub.v186788.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.mp hy
  have hsum : v089970 M.W (w894136 w e R (2 * (e * R))) x =
      ∑ r, v089970 M.W (w066885 w e R r) (fun j => x (j, r)) := by
    funext k
    rw [w830422, Finset.sum_apply]
    simp only [w830422]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (w066885 w e R r) ≤ Finset.univ.sup fun r => (A r).map (w066885 w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (w066885 w e R r)) (Finset.mem_univ r)
  exact v747052.Sub.v186788.mp hle (v747052.Sub.v501117.mpr ⟨_, v747052.Sub.v089462.mp hx r, rfl⟩)

private theorem v075138 {F G : K[X]} {e : ℕ}
    (hψ : w689577 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [w689577, v455516, h] at hψ
  rw [hψ] at he
  simp [w698702, w465446] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem v290977 {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ w048086 : K[X], X ^ N ∣ w048086 * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {F G : K[X]} {𝔟 : w657597 M}

theorem w721477 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (hψ : w689577 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : w698702 ((0 : K) : OnePoint K) (w555703 F G) (w465446 (w689577 F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, w322504.w553964 (M := M) (𝔟.w324956 (w004295 ((0 : K) : OnePoint K)) (2 * R) ⊓ w022620 (v r) R) ≤
      w322504.w553964 (M := M) ((w374343 F G (w555703 F G) 𝔟).w324956 (w004295 ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ w022620 u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', w369139⟩ := v075138 hψ he he0.ne'
  obtain ⟨w048086, hinv⟩ := v290977 hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ w048086 * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have w430483 : w048086.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * w048086 with w693455
  have hw : G * w048086 = X ^ e * w₀ := by rw [hG', w693455]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [w693455, Polynomial.mul_coeff_zero]
    exact mul_ne_zero w369139 w430483
  obtain ⟨Ψ, hΨ⟩ := v901594 w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.w324956 (w004295 ((0 : K) : OnePoint K)) (2 * R) ⊓ w022620 (v r) R
    with hA
  set Φ := w894136 (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have w119982 : (v747052.Sub.v361912 A).map Φ ≤ w022620 u (e * R) :=
    w303009 (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have w560890 : (v747052.Sub.v361912 A).map Φ ≤
      (w374343 F G (w555703 F G) 𝔟).w324956 (w004295 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (w109841 _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (v747052.Sub.v146988 _ inf_le_left).trans ?_
    have := w523600 𝔟 (w048086 := w048086) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, w322504.w553964 (M := M) (A r) = w322504.w553964 (v747052.Sub.v361912 A : M.Sub (Fin (2 * R) × Fin e)) := (w322504.w476142 A).symm
    _ = w322504.w553964 (M := M) (((v747052.Sub.v361912 A).map Φ).map Ψ) := by rw [v747052.Sub.v708928, hΨ, v747052.Sub.v117787]
    _ ≤ w322504.w553964 (M := M) ((v747052.Sub.v361912 A).map Φ) := w322504.w300050 _ _
    _ ≤ _ := w322504.w367611.monotone (le_inf w560890 w119982)

end w920300.w209100.w567863
