module
public import P.M51912
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300 w856059 w192587 w289370 w775602
  w848758)

private theorem w920146 {τ : Type} {a b : ℕ} {P : MvPolynomial τ ℤ} (hP : v721114 2 a P)
    (hab : a ≤ b) : v721114 2 b P :=
  (w848758 τ 2 a b P P le_rfl).1 hP hab

private theorem w721032 {τ : Type} {b : ℕ} {P : MvPolynomial τ ℤ} (hP : v721114 2 b P) :
    v721114 2 b (-P) :=
  (w848758 τ 2 b b P P le_rfl).2.1 hP

private theorem w954553 {τ : Type} (b : ℕ) :
    v721114 2 b (0 : MvPolynomial τ ℤ) ∧ v721114 2 b (1 : MvPolynomial τ ℤ) :=
  ⟨⟨by simp, by simp [w526300]⟩, ⟨by simp, by rw [w775602]; exact Nat.one_le_two_pow⟩⟩

private theorem w397955 {τ n : Type} [Fintype n] [DecidableEq n] {b : ℕ}
    (M : Matrix n n (MvPolynomial τ ℤ)) (hM : ∀ i j, v721114 2 b (M i j)) :
    v721114 2 (Fintype.card n * b + Fintype.card n * Fintype.card n) M.det := by
  have w220495 (π : Equiv.Perm n) :
      v721114 2 (Fintype.card n * b) (Equiv.Perm.sign π • ∏ i, M (π i) i) := by
    have hp : v721114 2 (Fintype.card n * b) (∏ i, M (π i) i) := by
      refine ⟨(totalDegree_finsetProd _ _).trans ?_, (w192587 _ _).trans ?_⟩
      · have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (hM (π i) i).1
        rwa [Finset.card_univ, smul_eq_mul] at h
      · rw [mul_comm, pow_mul]
        have h := Finset.prod_le_pow_card Finset.univ _ _ fun i _ => (hM (π i) i).2
        rwa [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
    · simpa using hp
    · simpa using w721032 hp
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun π _ => (w220495 π).1.trans (Nat.le_add_right _ _)),
    (w856059 _ _).trans ?_⟩
  calc ∑ π, w526300 (Equiv.Perm.sign π • ∏ i, M (π i) i)
      ≤ Fintype.card (Equiv.Perm n) * 2 ^ (Fintype.card n * b) := by
        have h := Finset.sum_le_card_nsmul Finset.univ _ _ fun π _ => (w220495 π).2
        rwa [Finset.card_univ, smul_eq_mul] at h
    _ ≤ 2 ^ (Fintype.card n * Fintype.card n) * 2 ^ (Fintype.card n * b) := by
        rw [Fintype.card_perm]
        gcongr
        calc (Fintype.card n).factorial ≤ Fintype.card n ^ Fintype.card n := Nat.factorial_le_pow _
          _ ≤ (2 ^ Fintype.card n) ^ Fintype.card n :=
            Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = _ := by rw [← pow_mul]
    _ = 2 ^ (Fintype.card n * b + Fintype.card n * Fintype.card n) := by rw [← pow_add, add_comm]

private theorem w218376 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g * (3 * g * g + 1) + g * g ≤ G' g := by
  have w759487 : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ (g + 2) := by
        rcases lt_or_ge g 2 with hg | hg
        · interval_cases g <;> norm_num
        · calc g * (3 * g * g + 1) + g * g ≤ (g + 2) ^ 4 := by
                ring_nf
                linarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
            _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := hG.1.2 g
    _ ≤ G^[99] g := by
        rw [Function.iterate_succ_apply]
        exact Function.id_le_iterate_of_id_le w759487 98 (G g)
    _ ≤ G' g := hG.2 g

private theorem w760376 {τ n F : Type} [Fintype n] [DecidableEq n] [Field F] (x : τ → F)
    (M : Matrix n n (MvPolynomial τ ℤ)) : aeval x M.det = (M.map (aeval x)).det := by
  simpa using AlgHom.map_det (aeval x) M

variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

private def w949416 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) :
    Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ) :=
  Matrix.of fun i j => pderiv (.inr j) (ρ i)

private def w634654 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (s : σ) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) ℤ
  | .inl t => if s = t then (w949416 ρ).det else 0
  | .inr j => ((w949416 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).det

private theorem w961002 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (w573381 : v732650 ρ x v) (s : σ) (l : σ ⊕ ν) :
    aeval x (w949416 ρ).det * v s l = aeval x (w634654 ρ s l) := by
  obtain ⟨-, -, w559697, hsum⟩ := w573381
  cases l with
  | inl t => simp only [w634654, w559697]; split_ifs <;> simp
  | inr j =>
    set J := (w949416 ρ).map (aeval x)
    have hw : J.mulVec (fun j => v s (.inr j)) = fun i => -aeval x (pderiv (.inl s) (ρ i)) := by
      funext i
      have h := hsum s i
      simp only [Fintype.sum_sum_type, w559697, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      simp only [J, Matrix.mulVec, dotProduct, Matrix.map_apply, w949416,
        Matrix.of_apply]
      simp_rw [mul_comm (aeval x _) (v s _)]
      linear_combination h
    have w428092 : ((w949416 ρ).updateCol j fun i => -pderiv (.inl s) (ρ i)).map (aeval x) =
        J.updateCol j (J.mulVec fun j => v s (.inr j)) := by
      rw [hw]
      ext i k
      simp only [Matrix.map_apply, Matrix.updateCol_apply, J]
      split_ifs <;> simp
    rw [w634654, w760376, w760376, w428092, ← Matrix.cramer_apply,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl

private theorem w750663 {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → F}
    {v : σ → σ ⊕ ν → F} (w573381 : v732650 ρ x v) (I : σ → σ ⊕ ν) (hx : ∀ t, x (I t) ≠ 0) :
    aeval x (Matrix.diagonal fun t => (w949416 ρ).det * X (I t)).det * w015344 x v I =
      aeval x (Matrix.of fun s t => w634654 ρ s (I t)).det := by
  rw [w760376, w760376, w015344, mul_comm, ← Matrix.det_mul,
    Matrix.diagonal_map (map_zero _)]
  congr 1
  ext s t
  simp only [Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply, map_mul, aeval_X,
    ← w961002 w573381]
  field_simp [hx t]

theorem w899681 : w448835 := by
  intro G G' hG g σ ν F _ _ _ _ _ ρ x v hcard hρ w573381
  have hsize := w218376 hG g
  rw [Fintype.card_sum] at hcard
  have w197245 (l : σ ⊕ ν) (i : ν) : v721114 2 (2 * g) (pderiv l (ρ i)) :=
    (w848758 _ 2 g g (ρ i) (ρ i) le_rfl).2.2.2.2.1 l (hρ i)
  have w557112 (M : Matrix ν ν (MvPolynomial (σ ⊕ ν) ℤ)) (hM : ∀ i j, v721114 2 (2 * g) (M i j)) :
      v721114 2 (3 * g * g) M.det :=
    w920146 (w397955 M hM) (by nlinarith)
  have hD : v721114 2 (3 * g * g) (w949416 ρ).det := w557112 _ fun i j => w197245 _ _
  have hnum (s : σ) (l : σ ⊕ ν) : v721114 2 (3 * g * g) (w634654 ρ s l) := by
    cases l with
    | inl t => simp only [w634654]; split_ifs; exacts [hD, (w954553 _).1]
    | inr j =>
      refine w557112 _ fun i k => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      exacts [w721032 (w197245 _ i), w197245 _ _]
  have hD0 : aeval x (w949416 ρ).det ≠ 0 := by
    rw [w760376]
    convert w573381.2.1 using 2
    ext i j
    simp [w949416]
  have w619423 (P : MvPolynomial (σ ⊕ ν) ℤ) (b : ℕ) (hP : v721114 2 b P)
      (hb : b ≤ g * (3 * g * g + 1) + g * g) : v992012 (G' g) P :=
    w920146 hP (hb.trans hsize)
  have w324516 : 3 * g * g ≤ g * (3 * g * g + 1) + g * g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hg).trans (Nat.le_add_right _ _))
  refine ⟨fun v' hv' => ?_, fun s l => ?_, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD0 ((w961002 hv' s l).trans (w961002 w573381 s l).symm)
  · exact ⟨_, _, w619423 _ _ (hnum s l) w324516, w619423 _ _ hD w324516, hD0, w961002 w573381 s l⟩
  by_cases hx : ∀ t, x (I t) ≠ 0
  · refine ⟨_, _, w619423 _ _ (w397955 _ fun s t => w920146 (hnum s (I t)) (Nat.le_succ _)) ?_,
      w619423 _ _ (w397955 (b := 3 * g * g + 1) _ fun s t => ?_) ?_, ?_,
      w750663 w573381 I hx⟩
    · nlinarith
    · rw [Matrix.diagonal_apply]
      split_ifs
      · exact (w848758 _ 2 _ _ _ _ le_rfl).2.2.2.1 hD
          ⟨by simp, by rw [X, w289370]; simp⟩
      · exact w920146 (w954553 _).1 (Nat.zero_le _)
    · nlinarith
    · rw [w760376, Matrix.diagonal_map (by simp), Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun t _ => by simpa using mul_ne_zero hD0 (hx t)
  · simp only [not_forall, not_not] at hx
    obtain ⟨t, ht⟩ := hx
    refine ⟨0, 1, (w954553 _).1, (w954553 _).2, by simp, ?_⟩
    rw [w015344, Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]]
    simp

end w439130.V.w618655
